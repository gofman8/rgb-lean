/-!
# URLs as the `url` crate parses them

`Url::parse` of a URL without a base (url 2.5.8, the WHATWG URL parser): the scheme it reads,
lowercase, or the error it refuses the URL with. Leading and trailing C0 controls and spaces are
trimmed and tabs and newlines dropped; a special scheme (`http`, `https`, `ws`, `wss`, `ftp`)
needs a host, read by the domain parser (percent-decoding, IDNA's UTS 46 processing with the URL
deny list, IPv4 and IPv6 addresses), as is a `file` URL's; another scheme's host after `//` is
opaque. Ports are decimal, at most 65535. Paths, queries and fragments never fail.

UTS 46 checks code points outside ASCII against the Unicode tables (mapping, normalization,
joiners, combining marks, bidi): a label holding some, as percent-encoded UTF-8 or Punycode that
decodes, is taken as valid when its ASCII characters are.
-/

namespace Rgb.Lib.Url

/-- `url::ParseError`: the errors of a URL without a base. -/
inductive ParseError where
  | emptyHost
  | idnaError
  | invalidPort
  | invalidIpv4Address
  | invalidIpv6Address
  | invalidDomainCharacter
  | relativeUrlWithoutBase
  deriving DecidableEq, Repr

/-- The error's Display text. -/
def ParseError.message : ParseError → String
  | .emptyHost => "empty host"
  | .idnaError => "invalid international domain name"
  | .invalidPort => "invalid port number"
  | .invalidIpv4Address => "invalid IPv4 address"
  | .invalidIpv6Address => "invalid IPv6 address"
  | .invalidDomainCharacter => "invalid domain character"
  | .relativeUrlWithoutBase => "relative URL without a base"

/-- The value of an ASCII hex digit. -/
def hexValue? (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

/-- `percent_decode`: `%` and two hex digits is that byte; any other byte stays. -/
def percentDecode (bs : List UInt8) : List UInt8 := Id.run do
  let a := bs.toArray
  let mut out : Array UInt8 := #[]
  let mut skip := 0
  for i in [0:a.size] do
    if skip > 0 then
      skip := skip - 1
      continue
    let b := a[i]!
    match b == 37, (a[i+1]?).bind hexValue?, (a[i+2]?).bind hexValue? with
    | true, some h, some l =>
      out := out.push (h * 16 + l).toUInt8
      skip := 2
    | _, _, _ => out := out.push b
  return out.toList

/-- IDNA's URL deny list (`AsciiDenyList::URL`): U+0020 and below, U+007F and `%#/:<>?@[\]^|`. -/
def denied (n : Nat) : Bool :=
  n ≤ 0x20 || n == 0x7F || "%#/:<>?@[\\]^|".toList.any (·.toNat == n)

/-- `adapt` of Punycode's bootstring. -/
def adapt (delta numPoints : Nat) (firstTime : Bool) : Nat := Id.run do
  let mut d := delta / (if firstTime then 700 else 2)
  d := d + d / numPoints
  let mut k := 0
  for _ in [0:d + 1] do
    if d ≤ 455 then break
    d := d / 35
    k := k + 36
  return k + (36 * d) / (d + 38)

/-- A Punycode digit: `a`–`z` (either case) 0–25, `0`–`9` 26–35. -/
def punyDigit? (c : Char) : Option Nat :=
  let n := c.toNat
  if 97 ≤ n && n ≤ 122 then some (n - 97)
  else if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 48 ≤ n && n ≤ 57 then some (n - 22)
  else none

/-- Punycode's decoder (`Decoder::decode`) of the text after `xn--`: the basic code points before
the last `-` (all of it a variable-length part when that `-` is first), then the insertions,
each a code point within `u32` and Unicode; none when it fails. Gives the basic code points,
lowercase. -/
def punycodeDecode (input : List Char) : Option (List Char) := Id.run do
  let lastDash := (input.zipIdx.filter (·.1 == '-')).getLast?.map (·.2)
  let (base, rest) := match lastDash with
    | none => ([], input)
    | some p => (input.take p, if p > 0 then input.drop (p + 1) else input)
  let u32Max := 0xFFFFFFFF
  let mut length := base.length
  let mut codePoint := 0x80
  let mut bias := 72
  let mut i := 0
  let mut digits := rest
  for _ in [0:rest.length + 1] do
    let previous := i
    let mut weight := 1
    let mut k := 36
    let some c := digits.head? | break
    digits := digits.tail
    let mut byte := c
    let mut finished := false
    for _ in [0:rest.length + 1] do
      let some digit := punyDigit? byte | return none
      if digit * weight > u32Max then return none
      i := i + digit * weight
      if i > u32Max then return none
      let t := if k ≤ bias then 1 else if k ≥ bias + 26 then 26 else k - bias
      if digit < t then
        finished := true
        break
      weight := weight * (36 - t)
      if weight > u32Max then return none
      k := k + 36
      let some b := digits.head? | return none
      digits := digits.tail
      byte := b
    if !finished then return none
    bias := adapt (i - previous) (length + 1) (previous == 0)
    codePoint := codePoint + i / (length + 1)
    if codePoint > u32Max then return none
    i := i % (length + 1)
    if codePoint > 0x10FFFF || (0xD800 ≤ codePoint && codePoint ≤ 0xDFFF) then return none
    length := length + 1
    i := i + 1
  return some (base.map Char.toLower)

/-- One label of a domain as IDNA's `to_ascii` checks it (`process_innermost`, failing fast), and
its ASCII form when it is ASCII: an ASCII label is lowercased and refused with a denied
character; a `xn--` label must end otherwise than with `-`, hold at most 2000 characters after
the prefix, decode as Punycode and decode to no denied ASCII character; a label with bytes
outside ASCII must be UTF-8 and hold no denied ASCII character, nor start with `xn--`. -/
def idnaLabel (label : List UInt8) : Except ParseError String := do
  let chars := label.map fun b => Char.ofNat b.toNat
  if label.all (·.toNat < 0x80) then
    let lower := chars.map Char.toLower
    if lower.take 4 == ['x', 'n', '-', '-'] then
      if chars.getLast? == some '-' || chars.length - 4 > 2000 then throw .idnaError
      let some basic := punycodeDecode (chars.drop 4) | throw .idnaError
      if basic.any (fun c => denied c.toNat || c == '.') then throw .idnaError
      return String.ofList lower
    if label.any fun b => denied b.toNat then throw .idnaError
    return String.ofList lower
  let some s := String.fromUTF8? ⟨label.toArray⟩ | throw .idnaError
  if s.toList.any (fun c => c.toNat < 0x80 && denied c.toNat) then throw .idnaError
  if (s.toList.map Char.toLower).take 4 == ['x', 'n', '-', '-'] then throw .idnaError
  -- its ASCII form is Punycode after `xn--`, never a number
  return "xn--"

/-- The labels of a domain's bytes, between dots. -/
def labelsOf (bs : List UInt8) : List (List UInt8) :=
  let (done, last) := bs.foldl (fun (done, cur) b =>
    if b == 46 then (done ++ [cur], []) else (done, cur ++ [b])) ([], [])
  done ++ [last]

/-- `domain_to_ascii` with the URL deny list: each label between dots. -/
def domainToAscii (bs : List UInt8) : Except ParseError String := do
  return ".".intercalate (← (labelsOf bs).mapM idnaLabel)

/-- `parse_ipv4number`: none for no number, `some none` for one past `u32`. -/
def ipv4Number? (s : String) : Option (Option Nat) :=
  if s.isEmpty then none else
  let (body, radix) :=
    if s.startsWith "0x" || s.startsWith "0X" then ((s.drop 2).toString, 16)
    else if s.length ≥ 2 && s.startsWith "0" then ((s.drop 1).toString, 8)
    else (s, 10)
  if body.isEmpty then some (some 0) else
  let digit (c : Char) : Option Nat := match radix with
    | 8 => if '0' ≤ c && c ≤ '7' then some (c.toNat - 48) else none
    | 10 => if c.isDigit then some (c.toNat - 48) else none
    | _ => (hexValue? c.toNat.toUInt8).filter fun _ => c.toNat < 128
  match body.toList.mapM digit with
  | none => none
  | some ds =>
    let n := ds.foldl (fun a d => a * radix + d) 0
    some (if n > 0xFFFFFFFF then none else some n)

/-- `ends_in_a_number`: the last label, or the one before an empty last one, is digits or an IPv4
number. -/
def endsInANumber (d : String) : Bool :=
  let parts := d.splitOn "."
  let last := parts.getLast!
  let last := if last.isEmpty then
      (if parts.length ≥ 2 then some parts[parts.length - 2]! else none) else some last
  match last with
  | none => false
  | some l => (!l.isEmpty && l.all Char.isDigit) || (ipv4Number? l).isSome

/-- `parse_ipv4addr`: at most four numbers (a last empty part dropped), all within `u32`, the
first ones at most 255, the last within what the others leave. -/
def parseIpv4 (d : String) : Except ParseError Unit := do
  let parts := d.splitOn "."
  let parts := if parts.getLast? == some "" then parts.dropLast else parts
  if parts.length > 4 then throw .invalidIpv4Address
  let some numbers := parts.mapM (fun p => (ipv4Number? p).join) | throw .invalidIpv4Address
  let some last := numbers.getLast? | throw .invalidIpv4Address
  if last > 0xFFFFFFFF / 256 ^ (numbers.length - 1) then throw .invalidIpv4Address
  if numbers.dropLast.any (· > 255) then throw .invalidIpv4Address

/-- `parse_ipv6addr` of the text between the brackets: eight pieces of at most four hex digits,
one `::` standing for zero pieces or more, the last two pieces possibly an IPv4 address of
four decimal numbers without leading zeros. -/
def parseIpv6 (s : String) : Except ParseError Unit := do
  let inp := s.toUTF8.data
  let len := inp.size
  let at_ (i : Nat) : Nat := (inp[i]?.map UInt8.toNat).getD 0
  let isHex (n : Nat) : Bool := (hexValue? n.toUInt8).isSome && n < 128
  let err : ParseError := .invalidIpv6Address
  if len < 2 then throw err
  let mut i := 0
  let mut piece := 0
  let mut compress : Option Nat := none
  if at_ 0 == 58 then
    if at_ 1 != 58 then throw err
    i := 2
    piece := 1
    compress := some 1
  let mut isIpv4 := false
  for _ in [0:len + 1] do
    if i ≥ len then break
    if piece == 8 then throw err
    if at_ i == 58 then
      if compress.isSome then throw err
      i := i + 1
      piece := piece + 1
      compress := some piece
      continue
    let start := i
    let stop := min len (start + 4)
    for _ in [0:4] do
      if i < stop && isHex (at_ i) then i := i + 1
    if i < len then
      if at_ i == 46 then
        if i == start then throw err
        i := start
        if piece > 6 then throw err
        isIpv4 := true
      else if at_ i == 58 then
        i := i + 1
        if i == len then throw err
      else throw err
    if isIpv4 then break
    piece := piece + 1
  if isIpv4 then
    if piece > 6 then throw err
    let mut seen := 0
    for _ in [0:len + 1] do
      if i ≥ len then break
      if seen > 0 then
        if seen < 4 && at_ i == 46 then i := i + 1 else throw err
      let mut value : Option Nat := none
      for _ in [0:len + 1] do
        if i ≥ len || at_ i < 48 || at_ i > 57 then break
        let d := at_ i - 48
        match value with
        | none => value := some d
        | some 0 => throw err
        | some v =>
          if v * 10 + d > 255 then throw err
          value := some (v * 10 + d)
        i := i + 1
      if value.isNone then throw err
      seen := seen + 1
      if seen == 2 || seen == 4 then piece := piece + 1
    if seen != 4 then throw err
  if i < len then throw err
  if compress.isNone && piece != 8 then throw err

/-- The IPv6 address in brackets of a host starting with `[`. -/
def bracketed (h : String) : Except ParseError Unit :=
  if !h.endsWith "]" then .error .invalidIpv6Address
  else parseIpv6 (String.ofList (h.toList.drop 1).dropLast)

/-- `Host::parse` of a special URL's host: IPv6 in brackets, else the percent-decoded domain
through IDNA, not empty, an IPv4 address when it ends in a number. -/
def parseSpecialHost (h : String) : Except ParseError Unit := do
  if h.startsWith "[" then return ← bracketed h
  let d ← domainToAscii (percentDecode h.toUTF8.data.toList)
  if d.isEmpty then throw .emptyHost
  if endsInANumber d then parseIpv4 d

/-- `Host::parse_opaque`: IPv6 in brackets, else no forbidden host code point; whether empty. -/
def parseOpaqueHost (h : String) : Except ParseError Bool := do
  if h.startsWith "[" then
    bracketed h
    return false
  if h.any fun c => "\x00\t\n\r #/:<>?@[\\]^|".toList.contains c then
    throw .invalidDomainCharacter
  return h.isEmpty

/-- `parse_host` and `parse_host_and_port`: the host up to `:` outside brackets, `/`, `?`, `#`
(or `\` when special); then a port of digits up to `/`, `\`, `?` or `#`. Whether the host is
empty, and what follows. -/
def parseHostAndPort (input : List Char) (special : Bool) :
    Except ParseError (Bool × List Char) := do
  let mut inside := false
  let mut n := 0
  for c in input do
    if (c == ':' && !inside) || (c == '\\' && special) || c == '/' || c == '?' || c == '#' then
      break
    if c == '[' then inside := true
    if c == ']' then inside := false
    n := n + 1
  let host := String.ofList (input.take n)
  let rest := input.drop n
  let empty ← if special then do
      if host.isEmpty then throw .emptyHost
      parseSpecialHost host
      pure false
    else parseOpaqueHost host
  if empty && rest.head? == some ':' then throw .emptyHost
  match rest with
  | ':' :: r =>
    let mut port := 0
    let mut left := r
    for c in r do
      if c.isDigit then
        port := port * 10 + (c.toNat - 48)
        if port > 65535 then throw .invalidPort
        left := left.tail
      else if ['/', '\\', '?', '#'].contains c then break
      else throw .invalidPort
    return (empty, left)
  | _ => return (empty, rest)

/-- `parse_userinfo`: the text before the last `@` up to the first `/`, `?`, `#` (or `\` when
special); an `@` first with one of those after it is an empty host. Whether the user info
names a user or a password (anything but `:`), and what follows. -/
def parseUserinfo (input : List Char) (special : Bool) : Except ParseError (Bool × List Char) := do
  let mut lastAt : Option Nat := none
  for (c, i) in input.zipIdx do
    if c == '@' then lastAt := some i
    else if c == '/' || c == '?' || c == '#' || (c == '\\' && special) then break
  match lastAt with
  | none => return (false, input)
  | some 0 =>
    let rest := input.drop 1
    match rest.head? with
    | some c =>
      if c == '/' || c == '?' || c == '#' || (special && c == '\\') then throw .emptyHost
      return (false, rest)
    | none => return (false, rest)
  | some n => return (input.take n != [':'], input.drop (n + 1))

/-- The authority after `//`: an empty host with a user or a password is refused. -/
def afterDoubleSlash (input : List Char) (special : Bool) : Except ParseError Unit := do
  let (authority, rest) ← parseUserinfo input special
  let (empty, _) ← parseHostAndPort rest special
  if empty && authority then throw .emptyHost

/-- A `file` URL: after two slashes (`/` or `\`), a host up to `/`, `\`, `?` or `#`, unless empty or
a drive letter (`C:`, `C|`), read as a special host. -/
def parseFile (input : List Char) : Except ParseError Unit :=
  let slash (c : Char) : Bool := c == '/' || c == '\\'
  match input with
  | a :: b :: rest =>
    if slash a && slash b then
      let host := rest.takeWhile fun c => !(slash c || c == '?' || c == '#')
      let drive := match host with
        | [l, s] => l.isAlpha && (s == ':' || s == '|')
        | _ => false
      if host.isEmpty || drive then .ok () else parseSpecialHost (String.ofList host)
    else .ok ()
  | _ => .ok ()

/-- `Url::parse` without a base: the scheme, lowercase, once the rest parses. -/
def parse (url : String) : Except ParseError String := do
  let trim (l : List Char) : List Char := l.dropWhile (·.toNat ≤ 0x20)
  let cs := (trim (trim url.toList).reverse).reverse.filter fun c =>
    c != '\t' && c != '\n' && c != '\r'
  let schemeChar (c : Char) : Bool := c.isAlphanum || c == '+' || c == '-' || c == '.'
  let some first := cs.head? | throw .relativeUrlWithoutBase
  if !first.isAlpha then throw .relativeUrlWithoutBase
  let name := cs.takeWhile schemeChar
  let rest := cs.drop name.length
  if rest.head? != some ':' then throw .relativeUrlWithoutBase
  let scheme := String.ofList (name.map Char.toLower)
  let rest := rest.tail
  if scheme == "file" then parseFile rest
  else if ["http", "https", "ws", "wss", "ftp"].contains scheme then
    afterDoubleSlash (rest.dropWhile fun c => c == '/' || c == '\\') true
  else match rest with
    | '/' :: '/' :: r => afterDoubleSlash r false
    | _ => pure ()
  return scheme

end Rgb.Lib.Url
