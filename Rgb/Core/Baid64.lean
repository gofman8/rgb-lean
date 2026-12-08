/-!
# SHA-256 and Baid64 ids

Baid64 is the text of RGB's 32-byte ids (the `baid64` crate): an optional human-readable
identifier (`rgb:sch` for a schema) and `:`, the Base64 text of the bytes (alphabet `A`–`Z`,
`a`–`z`, `0`–`9`, `_`, `~`, no padding, dashes ignored) and optionally `#` and a mnemonic of a
4-byte checksum, a SHA-256 of the identifier's hash and the bytes. The model computes it for ids
it reads from text and does not know; SHA-256 here is the real function (FIPS 180-4).
-/

namespace Rgb.Baid64

/-- SHA-256's round constants. -/
def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
  0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
  0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
  0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
  0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
  0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- SHA-256's initial hash value. -/
def initialHash : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Rotate right by `n` bits. -/
def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- One block of 64 bytes at `off` into the hash value `h`. -/
def compress (h : Array UInt32) (m : Array UInt8) (off : Nat) : Array UInt32 := Id.run do
  let byte (i : Nat) : UInt32 := (m[off + i]?.getD 0).toUInt32
  let mut w : Array UInt32 := #[]
  for t in [0:16] do
    w := w.push ((byte (4*t) <<< 24) ||| (byte (4*t+1) <<< 16) ||| (byte (4*t+2) <<< 8) |||
      byte (4*t+3))
  for t in [16:64] do
    let x := w[t-15]!
    let y := w[t-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut k := h[7]!
  for t in [0:64] do
    let t1 := k + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ ((~~~e) &&& g)) +
      roundConstants[t]! + w[t]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    k := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g,
    h[7]! + k]

/-- SHA-256 of `msg`: padded with `0x80`, zeros and the bit length, hashed by 64-byte blocks. -/
def sha256 (msg : List UInt8) : List UInt8 := Id.run do
  let n := msg.length
  let zeros := (55 + 64 - n % 64) % 64
  let lenBytes := (List.range 8).reverse.map fun i => ((n * 8) >>> (8 * i)).toUInt8
  let m := (msg ++ [0x80] ++ List.replicate zeros 0 ++ lenBytes).toArray
  let mut h := initialHash
  for i in [0:m.size / 64] do
    h := compress h m (64 * i)
  return h.toList.flatMap fun (x : UInt32) =>
    [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- `BAID64_ALPHABET`. -/
def alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_~".toList

/-- Base64 of `bs` without padding (the `NO_PAD` engine). -/
def encode (bs : List UInt8) : String := Id.run do
  let a := bs.toArray
  let mut out : List Char := []
  for i in [0:(a.size + 2) / 3] do
    let b0 := (a[3*i]?.getD 0).toNat
    let b1 := (a[3*i+1]?.getD 0).toNat
    let b2 := (a[3*i+2]?.getD 0).toNat
    let x := b0 * 65536 + b1 * 256 + b2
    let left := a.size - 3*i
    let chars := if left ≥ 3 then 4 else left + 1
    out := out ++ ((List.range chars).map fun j => alphabet[(x >>> (18 - 6*j)) % 64]!)
  return String.ofList out

/-- Base64 decoding as the `NO_PAD` engine decodes: every character in the alphabet, no length
of one more than a multiple of four, the bits past the last byte zero. -/
def decode? (s : String) : Option (List UInt8) := do
  let vals ← s.toList.mapM fun c => alphabet.findIdx? (· == c)
  if vals.length % 4 == 1 then none
  let bits := vals.foldl (fun acc v => acc * 64 + v) 0
  let extra := (vals.length * 6) % 8
  if bits % 2 ^ extra != 0 then none
  let n := vals.length * 6 / 8
  let x := bits / 2 ^ extra
  return (List.range n).reverse.map fun i => ((x >>> (8 * i)) % 256).toUInt8

/-- The pieces of `s` between characters `sep` holds, empty ones dropped. -/
def splitBy (sep : Char → Bool) (s : String) : List String :=
  let (done, cur) := s.toList.foldl (fun (done, cur) c =>
    if sep c then (done ++ [cur], []) else (done, cur ++ [c])) ([], [])
  ((done ++ [cur]).filter (!·.isEmpty)).map String.ofList

/-- The text of the mnemonic words (`MN_WORDS`, without the seven words of a 24-bit remainder). -/
def wordText : String :=
  "academy acrobat active actor adam admiral adrian africa agenda agent airline airport aladdin
  alarm alaska albert albino album alcohol alex algebra alibi alice alien alpha alpine amadeus
  amanda amazon amber america amigo analog anatomy angel animal antenna antonio apollo april
  archive arctic arizona arnold aroma arthur artist asia aspect aspirin athena athlete atlas
  audio august austria axiom aztec balance ballad banana bandit banjo barcode baron basic
  battery belgium berlin bermuda bernard bikini binary bingo biology block blonde bonus boris
  boston boxer brandy bravo brazil bronze brown bruce bruno burger burma cabinet cactus cafe
  cairo cake calypso camel camera campus canada canal cannon canoe cantina canvas canyon capital
  caramel caravan carbon cargo carlo carol carpet cartel casino castle castro catalog caviar
  cecilia cement center century ceramic chamber chance change chaos charlie charm charter chef
  chemist cherry chess chicago chicken chief china cigar cinema circus citizen city clara
  classic claudia clean client climax clinic clock club cobra coconut cola collect colombo
  colony color combat comedy comet command compact company complex concept concert connect
  consul contact context contour control convert copy corner corona correct cosmos couple
  courage cowboy craft crash credit cricket critic crown crystal cuba culture dallas dance
  daniel david decade decimal deliver delta deluxe demand demo denmark derby design detect
  develop diagram dialog diamond diana diego diesel diet digital dilemma diploma direct disco
  disney distant doctor dollar dominic domino donald dragon drama dublin duet dynamic east
  ecology economy edgar egypt elastic elegant element elite elvis email energy engine english
  episode equator escort ethnic europe everest evident exact example exit exotic export express
  extra fabric factor falcon family fantasy fashion fiber fiction fidel fiesta figure film
  filter final finance finish finland flash florida flower fluid flute focus ford forest formal
  format formula fortune forum fragile france frank friend frozen future gabriel galaxy gallery
  gamma garage garden garlic gemini general genetic genius germany global gloria golf gondola
  gong good gordon gorilla grand granite graph green group guide guitar guru hand happy harbor
  harmony harvard havana hawaii helena hello henry hilton history horizon hotel human humor icon
  idea igloo igor image impact import index india indigo input insect instant iris italian
  jacket jacob jaguar janet japan jargon jazz jeep john joker jordan jumbo june jungle junior
  jupiter karate karma kayak kermit kilo king koala korea labor lady lagoon laptop laser latin
  lava lecture left legal lemon level lexicon liberal libra limbo limit linda linear lion liquid
  liter little llama lobby lobster local logic logo lola london lotus lucas lunar machine macro
  madam madonna madrid maestro magic magnet magnum major mama mambo manager mango manila marco
  marina market mars martin marvin master matrix maximum media medical mega melody melon memo
  mental mentor menu mercury message metal meteor meter method metro mexico miami micro million
  mineral minimum minus minute miracle mirage miranda mister mixer mobile model modem modern
  modular moment monaco monica monitor mono monster montana morgan motel motif motor mozart
  multi museum music mustang natural neon nepal neptune nerve neutral nevada news ninja nirvana
  normal nova novel nuclear numeric nylon oasis object observe ocean octopus olivia olympic
  omega opera optic optimal orange orbit organic orient origin orlando oscar oxford oxygen ozone
  pablo pacific pagoda palace pamela panama panda panel panic paradox pardon paris parker
  parking parody partner passage passive pasta pastel patent patriot patrol patron pegasus
  pelican penguin pepper percent perfect perfume period permit person peru phone photo piano
  picasso picnic picture pigment pilgrim pilot pirate pixel pizza planet plasma plaster plastic
  plaza pocket poem poetic poker polaris police politic polo polygon pony popcorn popular
  postage postal precise prefix premium present price prince printer prism private product
  profile program project protect proton public pulse puma pyramid queen radar radio random
  rapid rebel record recycle reflex reform regard regular relax report reptile reverse ricardo
  ringo ritual robert robot rocket rodeo romeo royal russian safari salad salami salmon salon
  salute samba sandra santana sardine school screen script second secret section segment select
  seminar senator senior sensor serial service sheriff shock sierra signal silicon silver
  similar simon single siren slogan social soda solar solid solo sonic soviet special speed
  spiral spirit sport static station status stereo stone stop street strong student studio style
  subject sultan super susan sushi suzuki switch symbol system tactic tahiti talent tango tarzan
  taxi telex tempo tennis texas textile theory thermos tiger titanic tokyo tomato topic tornado
  toronto torpedo total totem tourist tractor traffic transit trapeze travel tribal trick
  trident trilogy tripod tropic trumpet tulip tuna turbo twist ultra uniform union uranium
  vacuum valid vampire vanilla vatican velvet ventura venus vertigo veteran victor video vienna
  viking village vincent violet violin virtual virus visa vision visitor visual vitamin viva
  vocal vodka volcano voltage volume voyage water weekend welcome western window winter wizard
  wolf world xray yankee yoga yogurt yoyo zebra zero zigzag zipper zodiac zoom abraham action
  address alabama alfred almond ammonia analyze annual answer apple arena armada arsenal atlanta
  atomic avenue average bagel baker ballet bambino bamboo barbara basket bazaar benefit bicycle
  bishop blitz bonjour bottle bridge british brother brush budget cabaret cadet candle capitan
  capsule career cartoon channel chapter cheese circle cobalt cockpit college compass comrade
  condor crimson cyclone darwin declare degree delete delphi denver desert divide dolby domain
  domingo double drink driver eagle earth echo eclipse editor educate edward effect electra
  emerald emotion empire empty escape eternal evening exhibit expand explore extreme ferrari
  first flag folio forget forward freedom fresh friday fuji galileo garcia genesis gold gravity
  habitat hamlet harlem helium holiday house hunter ibiza iceberg imagine infant isotope jackson
  jamaica jasmine java jessica judo kitchen lazarus letter license lithium loyal lucky magenta
  mailbox manual marble mary maxwell mayor milk monarch monday money morning mother mystery
  native nectar nelson network next nikita nobel nobody nominal norway nothing number october
  office oliver opinion option order outside package pancake pandora panther papa patient
  pattern pedro pencil people phantom philips pioneer pluto podium portal potato prize process
  protein proxy pump pupil python quality quarter quiet rabbit radical radius rainbow ralph
  ramirez ravioli raymond respect respond result resume retro richard right risk river roger
  roman rondo sabrina salary salsa sample samuel saturn savage scarlet scoop scorpio scratch
  scroll sector serpent shadow shampoo sharon sharp short shrink silence silk simple slang smart
  smoke snake society sonar sonata soprano source sparta sphere spider sponsor spring acid adios
  agatha alamo alert almanac aloha andrea anita arcade aurora avalon baby baggage balloon bank
  basil begin biscuit blue bombay brain brenda brigade cable carmen cello celtic chariot chrome
  citrus civil cloud common compare cool copper coral crater cubic cupid cycle depend door dream
  dynasty edison edition enigma equal eric event evita exodus extend famous farmer food fossil
  frog fruit geneva gentle george giant gilbert gossip gram greek grille hammer harvest hazard
  heaven herbert heroic hexagon husband immune inca inch initial isabel ivory jason jerome joel
  joshua journal judge juliet jump justice kimono kinetic leonid lima maze medusa member memphis
  michael miguel milan mile miller mimic mimosa mission monkey moral moses mouse nancy natasha
  nebula nickel nina noise orchid oregano origami orinoco orion othello paper paprika prelude
  prepare pretend profit promise provide puzzle remote repair reply rival riviera robin rose
  rover rudolf saga sahara scholar shelter ship shoe sigma sister sleep smile spain spark split
  spray square stadium star storm story strange stretch stuart subway sugar sulfur summer
  survive sweet swim table taboo target teacher telecom temple tibet ticket tina today toga
  tommy tower trivial tunnel turtle twin uncle unicorn unique update valery vega version voodoo
  warning william wonder year yellow young absent absorb accent alfonso alias ambient andy anvil
  appear apropos archer ariel armor arrow austin avatar axis baboon bahama bali balsa bazooka
  beach beast beatles beauty before benny betty between beyond billy bison blast bless bogart
  bonanza book border brave bread break broken bucket buenos buffalo bundle button buzzer byte
  caesar camilla canary candid carrot cave chant child choice chris cipher clarion clark clever
  cliff clone conan conduct congo content costume cotton cover crack current danube data decide
  desire detail dexter dinner dispute donor druid drum easy eddie enjoy enrico epoxy erosion
  except exile explain fame fast father felix field fiona fire fish flame flex flipper float
  flood floor forbid forever fractal frame freddie front fuel gallop game garbo gate gibson
  ginger giraffe gizmo glass goblin gopher grace gray gregory grid griffin ground guest gustav
  gyro hair halt harris heart heavy herman hippie hobby honey hope horse hostel hydro imitate
  info ingrid inside invent invest invite iron ivan james jester jimmy join joseph juice julius
  july justin kansas karl kevin kiwi ladder lake laura learn legacy legend lesson life light
  list locate lopez lorenzo love lunch malta mammal margo marion mask match mayday meaning mercy
  middle mike mirror modest morph morris nadia nato navy needle neuron never newton nice night
  nissan nitro nixon north oberon octavia ohio olga open opus orca oval owner page paint palma
  parade parent parole paul peace pearl perform phoenix phrase pierre pinball place plate plato
  plume pogo point polite polka poncho powder prague press presto pretty prime promo quasi quest
  quick quiz quota race rachel raja ranger region remark rent reward rhino ribbon rider road
  rodent round rubber ruby rufus sabine saddle sailor saint salt satire scale scuba season
  secure shake shallow shannon shave shelf sherman shine shirt side sinatra sincere size slalom
  slow small snow sofia song sound south speech spell spend spoon stage stamp stand state stella
  stick sting stock store sunday sunset support sweden swing tape think thomas tictac time toast
  tobacco tonight torch torso touch toyota trade tribune trinity triton truck trust type under
  unit urban urgent user value vendor venice verona vibrate virgo visible vista vital voice
  vortex waiter watch wave weather wedding wheel whiskey wisdom deal null nurse quebec reserve
  reunion roof singer verbal amen"

/-- The mnemonic words, in order. -/
def words : Array String := (splitBy (fun c => c == ' ' || c == '\n') wordText).toArray

/-- `mnemonic::to_string` of four bytes: three words of their little-endian number in base 1626,
joined by `-`. -/
def mnemonic (b : List UInt8) : String :=
  let x := b.foldr (fun v acc => acc * 256 + v.toNat) 0
  "-".intercalate [words[x % 1626]!, words[x / 1626 % 1626]!, words[x / 1626 / 1626 % 1626]!]

/-- `mnemonic::decode` giving four bytes: exactly three words of the list between characters
that are not letters, the last one within what four bytes hold. -/
def mnemonicBytes? (s : String) : Option (List UInt8) := do
  let ws := splitBy (!·.isAlpha) s
  let [i0, i1, i2] ← ws.mapM fun w => words.findIdx? (· == w) | none
  let x := i0 + i1 * 1626
  if i2 ≥ 1625 || (i2 == 1624 && x > 1312671) then none
  let v := x + i2 * 1626 * 1626
  return (List.range 4).map fun i => ((v >>> (8 * i)) % 256).toUInt8

/-- The checksum of `payload` under the identifier `hri` (`check`): bytes 0, 1, 1 and 2 of the
SHA-256 of the SHA-256 of `hri` followed by `payload`. -/
def checksum (hri : String) (payload : List UInt8) : List UInt8 :=
  let h := sha256 (sha256 hri.toUTF8.data.toList ++ payload)
  [h[0]!, h[1]!, h[1]!, h[2]!]

/-- `from_baid64_str` of a 32-byte id: a prefix before the last `:` must be `hri`; a mnemonic
after `#` must decode to four bytes; dashes dropped, the text decodes to 32 bytes, or 36 with
the checksum embedded; a checksum given (the embedded one taking precedence) must be the
payload's. -/
def parse? (hri : String) (s : String) : Option (List UInt8) := do
  let parts := s.splitOn ":"
  let s ← if parts.length > 1 then
      if ":".intercalate parts.dropLast == hri then some parts.getLast! else none
    else some s
  let (body, given) ← match s.splitOn "#" with
    | [b] => some (b, none)
    | b :: rest => (mnemonicBytes? ("#".intercalate rest)).map fun m => (b, some m)
    | [] => none
  let data ← decode? (String.ofList (body.toList.filter (· != '-')))
  if data.length != 32 && data.length != 36 then none
  let payload := data.take 32
  let given := if data.length == 36 then some (data.drop 32) else given
  if given.any (· != checksum hri payload) then none
  return payload

/-- The display of a 32-byte id with a prefix and a mnemonic: `hri`, `:`, the Base64 text,
`#` and the mnemonic of its checksum. -/
def display (hri : String) (payload : List UInt8) : String :=
  hri ++ ":" ++ encode payload ++ "#" ++ mnemonic (checksum hri payload)

end Rgb.Baid64
