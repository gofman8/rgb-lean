import Rgb.Consensus.Alu

/-!
# The validation VM

Schema validation routines are AluVM code (`Instr<RgbIsa>`): the AluVM instruction groups of
`Rgb.Consensus.Alu` plus the RGB contract opcodes, run over the schema's libraries (`Vm::exec`):

* the RGB opcodes read the operation and the contract state; one that fails stops the VM at once
  with `st0 = false`;
* `call` and `exec` continue in another library of the schema; a library that is absent fails;
* the routine's result is `st0`, and its error code is whatever `a8[0]` holds at the end
  (`ScriptFailure(opid, a8[0], None)`); a run that panics in AluVM, or never ends there (a
  `nop`), fails the same way.

Code addresses are byte offsets, computed from each instruction's encoded size, so the routines in
`Rgb.Schemas.Standard` keep the entry offsets and jump targets of `rgb-schemas`.
-/

namespace Rgb

/-! ## Claims -/

/-- A statement about an external system that consensus cannot check
(`Claim::Lock`): the bridge holds a lock of exactly `amount` for operation
`opid` in witness `witnessId`, recorded before bridge block `beforeBlock`.
Claims are ordered by these fields in turn, as rgb-consensus derives `Ord`. -/
inductive Claim where
  | lock (opid : OpId) (witnessId : Txid) (amount : UInt64) (beforeBlock : UInt64)
  deriving DecidableEq, Ord, Repr, Inhabited

/-- Tag of lock ids. -/
def lockTag : String := "urn:lnp-bp:rgb:lock#2026-11-04"

/-- Id under which a bridge records a lock: tagged hash of opid and witness txid. -/
structure LockId where
  d : Digest
  deriving DecidableEq, Repr, Inhabited

def LockId.of (opid : OpId) (witness : Txid) : LockId :=
  ⟨Digest.of lockTag [encode opid, encode witness]⟩

namespace Claim

def opid : Claim → OpId
  | .lock opid _ _ _ => opid

def witness : Claim → Txid
  | .lock _ w _ _ => w

def amount : Claim → UInt64
  | .lock _ _ a _ => a

def beforeBlock : Claim → UInt64
  | .lock _ _ _ b => b

def lockId (c : Claim) : LockId := LockId.of c.opid c.witness

end Claim

/-! ## Contract-state order -/

/-- Consensus order of operations for global state (`OpOrd`): genesis first,
then transitions by type, nonce and id. -/
inductive OpOrd where
  | genesis
  | transition (ty : TransitionType) (nonce : UInt64) (opid : OpId)
  deriving DecidableEq, Ord, Repr, Inhabited

/-- Order of a global value: its operation's order, then its index (`GlobalOrd`). -/
structure GlobalOrd where
  opOrd : OpOrd
  idx : UInt16
  deriving DecidableEq, Ord, Repr, Inhabited

/-- A global value with its order and the witness of its operation. -/
structure GlobalEntry where
  ord : GlobalOrd
  value : RevealedData
  witness : Option Txid
  deriving DecidableEq, Repr, Inhabited

def Operation.opOrd : Operation → OpOrd
  | .genesis _ => .genesis
  | .transition t => .transition t.transitionType t.nonce t.id

/-- Global entries an operation adds. -/
def Operation.globalEntries (op : Operation) (witness : Option Txid) :
    List (GlobalStateType × GlobalEntry) :=
  op.globals.toList.flatMap fun (ty, vals) =>
    vals.zipIdx.map fun (v, i) => (ty, ⟨⟨op.opOrd, i.toUInt16⟩, v, witness⟩)

/-! ## What a routine sees -/

/-- The VM context of one operation (`VmContext`, `OpInfo`). -/
structure VmContext where
  contractId : ContractId
  opid : OpId
  op : Operation
  /-- Witness of a transition; none for genesis. -/
  witnessId : Option Txid
  /-- States the operation spends, by type, in input order. -/
  prevState : OrdMap AssignmentType (List RevealedState)
  /-- Contract global state before this operation, latest first, per type;
  none when the schema has no such type. -/
  contractGlobal : GlobalStateType → Option (List RevealedData)


/-! ## RGB opcodes -/

/-- The RGB contract opcodes (`ContractOp`). -/
inductive ContractOp where
  /-- `cnp t,a16[r]`: number of inputs of type `t`. -/
  | cnp (t : AssignmentType) (r : Nat)
  /-- `cns t,a16[r]`: number of outputs of type `t`. -/
  | cns (t : AssignmentType) (r : Nat)
  /-- `cng t,a8[r]`: number of global values of type `t` in this operation; 256 or more panic in
  the `a8` store. -/
  | cng (t : GlobalStateType) (r : Nat)
  /-- `cnc t,a32[r]`: number of contract global values of type `t`. -/
  | cnc (t : GlobalStateType) (r : Nat)
  /-- `ldp t,a16[i],s16[s]`: structured input state. -/
  | ldp (t : AssignmentType) (i s : Nat)
  /-- `lds t,a16[i],s16[s]`: structured output state. -/
  | lds (t : AssignmentType) (i s : Nat)
  /-- `ldf t,a16[i],a64[d]`: fungible output state. -/
  | ldf (t : AssignmentType) (i d : Nat)
  /-- `ldg t,a8[i],s16[s]`: global state of this operation. -/
  | ldg (t : GlobalStateType) (i s : Nat)
  /-- `ldc t,a32[i],s16[s]`: contract global state at a depth. -/
  | ldc (t : GlobalStateType) (i s : Nat)
  /-- `ldm t,s16[s]`: metadata. -/
  | ldm (t : MetaType) (s : Nat)
  /-- `svs t`: inputs and outputs of type `t` sum to the same amount. -/
  | svs (t : AssignmentType)
  /-- `sas t`: outputs of type `t` sum to `a64[0]`. -/
  | sas (t : AssignmentType)
  /-- `sps t`: inputs of type `t` sum to `a64[0]`. -/
  | sps (t : AssignmentType)
  /-- `vts s16[s]`: the transition is signed by the public key in `s16[s]`. -/
  | vts (s : Nat)
  /-- `plc a64[a],a64[b]`: push a lock claim of `a64[a]` before block `a64[b]`. -/
  | plc (a b : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace ContractOp

/-- Encoded size in bytes. -/
def size : ContractOp → Nat
  | .cnp .. | .cns .. | .cng .. | .cnc .. => 4
  | .ldp .. | .lds .. | .ldf .. | .ldg .. | .ldc .. | .ldm .. => 4
  | .svs _ | .sas _ | .sps _ => 3
  | .vts _ | .plc .. => 2

def complexity : ContractOp → Nat
  | .cnp .. | .cns .. | .cng .. | .cnc .. => 2
  | .ldp .. | .lds .. | .ldf .. | .ldg .. | .ldc .. => 8
  | .ldm .. => 6
  | .svs _ | .sas _ | .sps _ | .plc .. => 20
  | .vts _ => 512

end ContractOp

/-! ## Instructions -/

/-- An instruction (`Instr<RgbIsa>`), by group in the decoder's order. -/
inductive Instr where
  | ctrlOp (op : ControlFlowOp)
  | putOp (op : PutOp)
  | moveOp (op : MoveOp)
  | cmpOp (op : CmpOp)
  | arithOp (op : ArithmeticOp)
  | bitOp (op : BitwiseOp)
  | bytesOp (op : BytesOp)
  | digestOp (op : DigestOp)
  | rgbOp (op : ContractOp)
  /-- An opcode that names no instruction: AluVM's reserved codes, and the extension codes RGB
  leaves undefined (`blake3` and the curve codes, built without `secp256k1`, among them). -/
  | reserved (code : UInt8)
  /-- The byte 0xFF, which AluVM decodes without reading it: a run that reaches it stays on it. -/
  | nop
  deriving DecidableEq, Repr, Inhabited

namespace Instr

/-- Encoded size in bytes. -/
def size : Instr → Nat
  | .ctrlOp op => op.size | .putOp op => op.size | .moveOp op => op.size | .cmpOp op => op.size
  | .arithOp op => op.size | .bitOp op => op.size | .bytesOp op => op.size
  | .digestOp op => op.size | .rgbOp op => op.size | .reserved _ | .nop => 1

/-- The instruction AluVM runs from this one's bytes (`Lib::assemble`, then `Bytecode::decode`). -/
def decoded : Instr → Instr
  | .arithOp op => .arithOp op.decoded
  | i => i

/-- Complexity added to `ca0` (`InstructionSet::complexity`). -/
def complexity : Instr → Nat
  | .ctrlOp _ | .putOp _ => 2 | .moveOp _ | .cmpOp _ | .bitOp _ | .nop => 1
  | .arithOp op => op.complexity
  | .bytesOp _ => 5 | .digestOp _ => 100 | .rgbOp op => op.complexity | .reserved _ => Bound.u64

/-! Assembly names of the instructions the scripts use. -/

/-- `put aN[i],v` -/
def put (b : RegA) (i v : Nat) : Instr := .putOp (.putA b i (some v))
/-- `test`: continue if `st0`, else fail. -/
def test : Instr := .ctrlOp .test
/-- `ret`: return, or stop with `st0` when no call is open. -/
def ret : Instr := .ctrlOp .ret
def fail : Instr := .ctrlOp .fail
def jmp (pos : Nat) : Instr := .ctrlOp (.jmp pos)
/-- `jif pos`: jump if `st0`. -/
def jif (pos : Nat) : Instr := .ctrlOp (.jif pos)
def routine (pos : Nat) : Instr := .ctrlOp (.routine pos)
def call (site : LibSite) : Instr := .ctrlOp (.call site)
def exec (site : LibSite) : Instr := .ctrlOp (.exec site)
/-- `ifz aN[i]`: `st0 := aN[i] = 0` (set and zero). -/
def ifz (b : RegA) (i : Nat) : Instr := .cmpOp (.ifzA b i)
/-- `inv st0` -/
def inv : Instr := .cmpOp .stInv
/-- `eq.n aN[i],aN[j]`: `st0 :=` both set and equal. -/
def eqn (b : RegA) (i j : Nat) : Instr := .cmpOp (.eqA false b i j)
/-- `cpy aN[i],aN[j]` -/
def cpy (b : RegA) (i j : Nat) : Instr := .moveOp (.cpyA b i b j)
/-- `add.uc aN[s],aN[d]`: `aN[d] := aN[s] + aN[d]`, checked. -/
def addUc (b : RegA) (s d : Nat) : Instr := .arithOp (.addA {} b s d)
/-- `sub.uc aN[s],aN[d]`: `aN[d] := aN[s] - aN[d]`, checked. -/
def subUc (b : RegA) (s d : Nat) : Instr := .arithOp (.subA {} b s d)
/-- `extr s16[k],aN[d],a16[o]`: a little-endian number at offset `a16[o]`. -/
def extr (k : Nat) (b : RegA) (d o : Nat) : Instr := .bytesOp (.extr k (.a b) d o)
def cnp (t : AssignmentType) (r : Nat) : Instr := .rgbOp (.cnp t r)
def cns (t : AssignmentType) (r : Nat) : Instr := .rgbOp (.cns t r)
def cng (t : GlobalStateType) (r : Nat) : Instr := .rgbOp (.cng t r)
def cnc (t : GlobalStateType) (r : Nat) : Instr := .rgbOp (.cnc t r)
def ldp (t : AssignmentType) (i s : Nat) : Instr := .rgbOp (.ldp t i s)
def lds (t : AssignmentType) (i s : Nat) : Instr := .rgbOp (.lds t i s)
def ldf (t : AssignmentType) (i d : Nat) : Instr := .rgbOp (.ldf t i d)
def ldg (t : GlobalStateType) (i s : Nat) : Instr := .rgbOp (.ldg t i s)
def ldc (t : GlobalStateType) (i s : Nat) : Instr := .rgbOp (.ldc t i s)
def ldm (t : MetaType) (s : Nat) : Instr := .rgbOp (.ldm t s)
def svs (t : AssignmentType) : Instr := .rgbOp (.svs t)
def sas (t : AssignmentType) : Instr := .rgbOp (.sas t)
def sps (t : AssignmentType) : Instr := .rgbOp (.sps t)
def vts (s : Nat) : Instr := .rgbOp (.vts s)
def plc (a b : Nat) : Instr := .rgbOp (.plc a b)

/-- Libraries the instruction continues in. -/
def target? : Instr → Option String
  | .ctrlOp (.call site) | .ctrlOp (.exec site) => some site.lib
  | _ => none

end Instr

/-- An AluVM library: id and code. -/
structure Lib where
  id : String
  code : List Instr
  deriving DecidableEq, Repr, Inhabited

/-- Byte offset of each instruction. -/
def Lib.offsets (l : Lib) : List Nat :=
  (l.code.foldl (fun (acc : List Nat × Nat) i => (acc.1 ++ [acc.2], acc.2 + i.size)) ([], 0)).1

def Lib.byteLen (l : Lib) : Nat := (l.code.map Instr.size).sum

/-- The libraries the code calls or enters (`LibSeg`): ordered by id, each once. -/
def Lib.libs (l : Lib) : List String :=
  (l.code.filterMap Instr.target?).eraseDups.mergeSort fun a b => a < b || a == b

/-! ## Machine state -/

/-- AluVM's registers and the claims the routine pushes. -/
structure VmState extends CoreRegs where
  claims : List Claim := []
  deriving Inhabited

namespace VmState

def get (s : VmState) (b : RegA) (i : Nat) : Option Nat := s.getA b i

def set (s : VmState) (b : RegA) (i : Nat) (v : Option Nat) : VmState :=
  { s with toCoreRegs := s.toCoreRegs.setA b i v }

def setS (s : VmState) (i : Nat) (v : Bytes) : VmState :=
  { s with toCoreRegs := s.toCoreRegs.setS16 i (some v) }

end VmState

/-- Result of one instruction: continue at an offset or in a library, stop with the state, or
the AluVM panic that ends a run. -/
inductive Step where
  | next (s : VmState)
  | jump (s : VmState) (off : Nat)
  | call (s : VmState) (site : LibSite)
  | stop (s : VmState)
  | panic

/-- The state a step continues with. -/
def Step.state : Step → VmState
  | .next s | .jump s _ | .call s _ | .stop s => s
  | .panic => {}

/-- Fail: `st0 := false` and halt. -/
def VmState.halt (s : VmState) : Step := .stop { s with st0 := false }

/-- The step of an AluVM instruction on this state's registers. -/
def VmState.lift (s : VmState) : AluStep → Step
  | .next r => .next { s with toCoreRegs := r }
  | .jump r p => .jump { s with toCoreRegs := r } p
  | .call r site => .call { s with toCoreRegs := r } site
  | .stop r => .stop { s with toCoreRegs := r }
  | .panic => .panic

/-- Checked sum of `u64` values. -/
def sumU64 (l : List Nat) : Option Nat :=
  l.foldl (fun acc x => acc.bind fun a => if a + x ≤ Bound.u64 then some (a + x) else none)
    (some 0)

/-- Fungible amounts of a state list; none if a state is not fungible. -/
def fungibleAmounts (l : List RevealedState) : Option (List Nat) :=
  l.foldr (fun st acc => match st, acc with
    | .fungible v, some xs => some (v.v.toNat :: xs)
    | _, _ => none) (some [])

namespace VmContext

def prev (c : VmContext) (t : AssignmentType) : List RevealedState := (c.prevState.find? t).getD []

def own? (c : VmContext) (t : AssignmentType) : Option (TypedAssigns GraphSeal) :=
  c.op.assignments.find? t

def ownStates (c : VmContext) (t : AssignmentType) : List RevealedState :=
  ((c.own? t).map fun ta => ta.items.map (·.2)).getD []

def glob (c : VmContext) (t : GlobalStateType) : List RevealedData := (c.op.globals.find? t).getD []

/-- Output amounts of `t`, refusing a non-fungible kind or a zero amount. -/
def outAmounts (c : VmContext) (t : AssignmentType) : Option (List Nat) :=
  match c.own? t with
  | none => some []
  | some (.fungible l) => let xs := l.map (·.2.v.toNat); if xs.contains 0 then none else some xs
  | some _ => none

end VmContext

/-- Execute an RGB opcode. -/
def ContractOp.exec (ctx : VmContext) (s : VmState) : ContractOp → Step
  | .cnp t r => .next (s.set .a16 r (some (ctx.prev t).length))
  | .cns t r => .next (s.set .a16 r (some (ctx.ownStates t).length))
  | .cng t r =>
    let n := (ctx.glob t).length
    if n < 256 then .next (s.set .a8 r (some n)) else .panic
  | .cnc t r => .next (s.set .a32 r (some ((ctx.contractGlobal t).map List.length |>.getD 0)))
  | .ldp t i k =>
    match s.a16 i with
    | none => s.halt
    | some idx => match (ctx.prev t)[idx]? with
      | some (.structured d) => .next (s.setS k d.v.toBytes)
      | _ => s.halt
  | .lds t i k =>
    match s.a16 i, ctx.own? t with
    | some idx, some (.structured l) => match l[idx]? with
      | some (_, d) => .next (s.setS k d.v.toBytes)
      | none => s.halt
    | _, _ => s.halt
  | .ldf t i d =>
    match s.a16 i, ctx.own? t with
    | some idx, some (.fungible l) => match l[idx]? with
      | some (_, v) => .next (s.set .a64 d (some v.v.toNat))
      | none => s.halt
    | _, _ => s.halt
  | .ldg t i k =>
    match s.a8 i with
    | none => s.halt
    | some idx => match (ctx.glob t)[idx]? with
      | some d => .next (s.setS k d.v.toBytes)
      | none => s.halt
  | .ldc t i k =>
    match ctx.contractGlobal t, s.a32 i with
    | some vals, some depth =>
      if depth > Bound.u24 then s.halt
      else match vals[depth]? with
        | some d => .next (s.setS k d.v.toBytes)
        | none => s.halt
    | _, _ => s.halt
  | .ldm t k =>
    match ctx.op.metadata.find? t with
    | some d => .next (s.setS k d.v.toBytes)
    | none => s.halt
  | .svs t =>
    match fungibleAmounts (ctx.prev t) |>.bind sumU64, ctx.outAmounts t |>.bind sumU64 with
    | some i, some o => if i == o then .next s else s.halt
    | _, _ => s.halt
  | .sas t =>
    match s.a64 0, ctx.outAmounts t |>.bind sumU64 with
    | some v, some o => if v == o then .next s else s.halt
    | _, _ => s.halt
  | .sps t =>
    match s.a64 0, fungibleAmounts (ctx.prev t) |>.bind sumU64 with
    | some v, some i => if v == i then .next s else s.halt
    | _, _ => s.halt
  | .vts k =>
    match ctx.op, s.s16 k with
    | .transition tr, some pk =>
      if pk.length != 33 && pk.length != 65 then s.halt
      else match tr.signature with
        | some sig => if sig.verify pk ctx.opid.d then .next s else s.halt
        | none => s.halt
    | _, _ => s.halt
  | .plc a b =>
    match s.a64 a, s.a64 b, ctx.witnessId with
    | some amt, some bb, some w =>
      if amt == 0 then s.halt
      else .next { s with claims := s.claims ++ [.lock ctx.opid w amt.toUInt64 bb.toUInt64] }
    | _, _, _ => s.halt

/-- Execute one instruction at `site`. -/
def exec (ctx : VmContext) (site : LibSite) (s : VmState) : Instr → Step
  | .ctrlOp op => s.lift (op.eval s.toCoreRegs site)
  | .putOp op => .next { s with toCoreRegs := op.eval s.toCoreRegs }
  | .moveOp op => s.lift (op.eval s.toCoreRegs)
  | .cmpOp op => s.lift (op.eval s.toCoreRegs)
  | .arithOp op => s.lift (op.eval s.toCoreRegs)
  | .bitOp op => s.lift (op.eval s.toCoreRegs)
  | .bytesOp op => s.lift (op.eval s.toCoreRegs)
  | .digestOp op => s.lift (op.eval s.toCoreRegs)
  | .rgbOp op => op.exec ctx s
  | .reserved _ => s.halt
  | .nop => .next s

/-! ## Running a routine -/

/-- Result of a routine: `st0`, the error code in `a8[0]`, the pushed claims, and whether AluVM
panicked or runs forever (such a run is not `ok`). -/
structure VmResult where
  ok : Bool
  errno : Option UInt8
  claims : List Claim
  panicked : Bool := false
  endless : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A library ready to run: the instruction decoded at each byte offset and its byte length. -/
structure LoadedLib where
  id : String
  at? : Array (Option Instr)
  len : Nat

def Lib.load (l : Lib) : LoadedLib :=
  ⟨l.id, (l.code.zip l.offsets).foldl (fun a (i, o) => a.setIfInBounds o (some i.decoded))
    (.replicate l.byteLen none), l.byteLen⟩

/-- Where the machine continues: a library site to enter, or an offset in a running library. -/
inductive VmPos where
  | site (site : LibSite)
  | at (lib : LoadedLib) (pc : Nat)

/-- Add an instruction's complexity to `ca0` (`acc_complexity`): false, with `st0 := false`, once
it reaches the limit `cl0`. -/
def VmState.accComplexity (s : VmState) (c : Nat) : VmState × Bool :=
  let s := { s with ca0 := min (s.ca0 + c) Bound.u64 }
  match s.cl0 with
  | some l => if s.ca0 ≥ l then ({ s with st0 := false }, false) else (s, true)
  | none => (s, true)

/-- How a run ends: the final state, or the state before the instruction that panicked; a run
that reaches a `nop` with no complexity limit never ends, its `ca0` saturated. -/
structure VmEnd where
  state : VmState
  panicked : Bool := false
  endless : Bool := false

/-- The result of a run: `st0` unless it panicked or runs forever. -/
def VmEnd.result (e : VmEnd) : VmResult :=
  ⟨e.state.st0 && !e.panicked && !e.endless, (e.state.a8 0).map Nat.toUInt8, e.state.claims,
    e.panicked, e.endless⟩

/-- The run loop of `Vm::exec` and `exec_with_id`. -/
def runLoop (libs : List LoadedLib) (ctx : VmContext) : Nat → VmPos → VmState → VmEnd
  | 0, _, s => { state := { s with st0 := false } }
  | fuel + 1, .site site, s => match libs.find? (·.id == site.lib) with
    | some lib => if site.offset < lib.len then runLoop libs ctx fuel (.at lib site.offset) s
      else { state := { s with st0 := false } }
    | none => { state := { s with st0 := false } }
  | fuel + 1, .at lib pc, s =>
    -- running off the end acts as `ret`
    if pc ≥ lib.len then match s.ret? with
      | some (back, r) => runLoop libs ctx fuel (.site back) { s with toCoreRegs := r }
      | none => { state := s }
    else match (lib.at?[pc]?).join with
      | none => { state := { s with st0 := false } }
      -- the cursor stays on a `nop`: it runs until `ca0` reaches the limit, without one forever
      | some .nop => match s.cl0 with
        | some l => { state := { s with ca0 := min (max (s.ca0 + 1) l) Bound.u64, st0 := false } }
        | none => { state := { s with ca0 := Bound.u64 }, endless := true }
      | some instr => match exec ctx ⟨lib.id, pc⟩ s instr with
        | .panic => { state := s, panicked := true }
        | step =>
          match step.state.accComplexity instr.complexity, step with
          | (s, false), _ => { state := s }
          | (s, true), .next _ => runLoop libs ctx fuel (.at lib (pc + instr.size)) s
          | (s, true), .jump _ off =>
            if off < lib.len then runLoop libs ctx fuel (.at lib off) s
            else { state := { s with st0 := false } }
          | (s, true), .call _ site => runLoop libs ctx fuel (.site site) s
          | (s, true), _ => { state := s }

/-- Run from `entry` over the libraries `libs` (`Vm::exec`), with an empty call stack. A site whose
library is absent, or whose offset is at or past the end of the code, fails; so does an entry or a
jump inside an instruction, where AluVM decodes from that byte. -/
def runVmEnd (libs : List Lib) (entry : LibSite) (ctx : VmContext) (init : VmState := {}) :
    VmEnd :=
  -- a run ends after at most `u16::MAX` counted transfers and as many returns, and between two of
  -- them executes each instruction of a library at most once: this fuel never ends a run
  let longest := (libs.map (·.code.length)).foldl max 0
  runLoop (libs.map Lib.load) ctx ((2 * Bound.u16 + 3) * (longest + 2)) (.site entry)
    { init with cs0 := [], cp0 := 0 }

def runVm (libs : List Lib) (entry : LibSite) (ctx : VmContext) (init : VmState := {}) :
    VmResult :=
  (runVmEnd libs entry ctx init).result

/-- Run one library from a byte offset. -/
def Lib.run (lib : Lib) (entry : Nat) (ctx : VmContext) (init : VmState := {}) : VmResult :=
  runVm [lib] ⟨lib.id, entry⟩ ctx init

end Rgb
