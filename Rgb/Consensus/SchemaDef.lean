import Rgb.Consensus.Validation

/-!
# Schema definitions

What crosses a trust boundary to give a stash the rules of a schema (`SchemaDefinition`): the
schema, the strict type libraries defining the semantic types it commits to, and the AluVM
libraries of its routines. Verification rebuilds the type system from the libraries, checks
that it defines every type of the schema and that each library defines one of them or is a
dependency of one that does, and turns the definition into schema rules.

The model's type libraries list the semantic types they define and the libraries they depend
on; a library's id commits to all three.
-/

namespace Rgb

/-- A strict type library (`TypeLib`): the types it defines and its dependencies by id. -/
structure TypeLib where
  name : String
  defines : List SemId
  dependencies : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- Its id (`TypeLibId`), a commitment to the whole library. -/
def TypeLib.id (l : TypeLib) : String :=
  s!"stl:{Digest.of "urn:ubideco:strict-types:lib:v01"
    [encode l.name, encode (reprStr l.defines), encode l.dependencies]}"

/-- The semantic types a schema commits to (`Schema::types`): metadata, global and structured
owned state, in that order. -/
def Schema.semIds (s : Schema) : List SemId :=
  (s.metaTypes.values.map (·.semId) ++ s.globalTypes.values.map (·.globalStateSchema.semId) ++
    s.ownedTypes.values.filterMap fun d => match d.ownedStateSchema with
      | .structured sem => some sem
      | _ => none).eraseDups

/-- Type libraries a schema definition holds at most (`SCHEMA_MAX_TYPE_LIBS`). -/
def schemaMaxTypeLibs : Nat := Bound.u8

/-- A schema with its type libraries and scripts, each keyed by id (`SchemaDefinition`). -/
structure SchemaDefinition where
  schema : Schema
  libs : OrdMap String TypeLib := {}
  scripts : OrdMap String Lib := {}
  deriving DecidableEq, Repr, Inhabited

namespace SchemaDefinition

/-- A definition with every library under its own id. -/
def of (schema : Schema) (libs : List TypeLib) (scripts : List Lib) : SchemaDefinition :=
  ⟨schema, OrdMap.ofList (libs.map fun l => (l.id, l)),
    OrdMap.ofList (scripts.map fun l => (l.id, l))⟩

def schemaId (d : SchemaDefinition) : SchemaId := d.schema.schemaId

/-- The libraries the schema needs: those defining one of its types, and their dependencies. -/
def neededLibs (d : SchemaDefinition) : List String :=
  let rec go : Nat → List String → List String → List String
    | 0, _, needed => needed
    | _, [], needed => needed
    | fuel + 1, id :: queue, needed =>
      if needed.contains id then go fuel queue needed
      else go fuel (((d.libs.find? id).map (·.dependencies)).getD [] ++ queue) (id :: needed)
  let roots := (d.libs.toList.filter fun (_, l) => l.defines.any d.schema.semIds.contains).map (·.1)
  go (d.libs.size + (d.libs.values.map (·.dependencies.length)).sum + roots.length + 1) roots []

/-- `SchemaDefinition::verify`: libraries keyed by their ids, every dependency imported, every
type of the schema defined, no library it does not need, scripts keyed by their ids, then
`SchemaRules::with`. -/
def verify (d : SchemaDefinition) : Except SchemaRules.SchemaDefError SchemaRules := do
  for (k, l) in d.libs.toList do
    if l.id != k then throw (.typeLibIdMismatch k l.id)
  let absent := (OrdSet.ofList (d.libs.values.flatMap (·.dependencies))).toList.filter
    (!d.libs.contains ·)
  if !absent.isEmpty then
    throw (.incompleteTypeLibs ("; ".intercalate (absent.map fun dep =>
      s!"required dependency `{dep}` was not imported into the builder.")))
  for sem in d.schema.semIds do
    if !(d.libs.values.any (·.defines.contains sem)) then throw (.typeAbsent sem)
  if let some k := d.libs.keys.find? (!d.neededLibs.contains ·) then throw (.typeLibExtraneous k)
  for (k, l) in d.scripts.toList do
    if l.id != k then throw (.scriptIdMismatch k l.id)
  SchemaRules.make d.schema d.scripts.values

end SchemaDefinition

end Rgb
