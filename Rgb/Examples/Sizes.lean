import Rgb.Lib.RustOnly

/-!
# Byte sizes

The strict-encoded sizes of values, transitions and fascias and the serialized size of a PSBT's
global map, as the Rust encoders count them, on small cases; a PSBT whose global map passes
`MAX_VEC_SIZE` refused. The 16 MiB and 4 GiB bounds are pinned by theorems
(`Rgb/Properties/Sizes.lean`).
-/

namespace Rgb.Examples.Sizes

open Rgb Rgb.Lib Rgb.Schemas

def d (s : String) : Digest := Digest.of "size" [s]

/-! ## Values -/

-- a `u64`; an asset spec: ticker, name, no details, precision
#guard (StrictValue.amount 5).strictLen == 8
#guard (StrictValue.assetSpec ⟨⟨"USDT"⟩, ⟨"Tether"⟩, none, .centiMicro⟩).strictLen == 14
#guard (StrictValue.assetSpec ⟨⟨"USDT"⟩, ⟨"Tether"⟩, some ⟨"d"⟩, .centiMicro⟩).strictLen == 16
-- a reject list URL after a 2-byte length; an EVM bridge location after its tag
#guard (StrictValue.rejectListUrl ⟨"https://x"⟩).strictLen == 11
#guard (StrictValue.bridgeLocation (.evm ⟨1, ⟨List.replicate 20 0⟩⟩)).strictLen == 29
-- a unicode ticker counts its UTF-8 bytes
#guard (StrictValue.unicodeTicker ⟨"₿TC"⟩).strictLen == 6

/-! ## Transitions -/

/-- One input, a revealed and a concealed fungible assignment. -/
def sizedT : Transition :=
  { contractId := ⟨d "c"⟩, transitionType := tsTransfer
    inputs := OrdSet.ofList [⟨⟨d "op"⟩, osAsset, 0⟩]
    assignments := OrdMap.ofList [(osAsset, .fungible
      [(.revealed ⟨.witnessTx, 1, 0⟩, ⟨600⟩), (.concealed ⟨d "s"⟩, ⟨400⟩)])] }

-- 44 fixed bytes, empty metadata and globals, 38 of inputs, 72 of assignments, no signature
#guard sizedT.strictLen == 157
-- a global amount; a signature; a seal on another transaction
#guard { sizedT with globals := OrdMap.ofList [(gsIssuedSupply, [⟨.amount 1⟩])] }.strictLen
  == 157 + 14
#guard { sizedT with signature := some (.sign "k" (d "m")) }.strictLen == 157 + 64
#guard (GraphSeal.strictLen ⟨.txid ⟨d "t"⟩, 1, 0⟩, GraphSeal.strictLen ⟨.witnessTx, 1, 0⟩)
  == (45, 13)
-- a transition within the bound serializes
#guard RgbPsbt.serializeTransition sizedT.id sizedT == .ok ()

/-! ## PSBTs -/

-- `VarInt` widths
#guard [0xFC, 0xFD, 0xFFFF, 0x10000, 0x100000000].map varIntLen == [1, 3, 3, 5, 9]
-- script bytes: P2WPKH, P2TR, a committed and an empty `OP_RETURN`, P2PKH, P2SH
def h20 : String := Hex.ofBytes (List.replicate 20 1)
#guard [Script.p2wpkh "a", .p2tr (d "k"), .opReturn (some (d "c")), .opReturn none,
    .other s!"pkh:{h20}", .other s!"sh:{h20}"].map (·.byteLen) == [22, 34, 34, 2, 25, 23]

/-- A committed witness: one input, a taproot output and the opret commitment. -/
def wtx : Tx := mkTx [⟨⟨d "prev"⟩, 0⟩] [⟨500, .p2tr (d "k")⟩, ⟨0, .opReturn (some (d "c"))⟩]
#guard wtx.baseLen == 137
-- the unsigned transaction's pair and separator; `set_as_unmodifiable`'s flag adds 4 bytes
#guard ((({ tx := wtx, inputs := [{}] } : Psbt).globalMapLen false),
    ({ tx := wtx, inputs := [{}] } : Psbt).globalMapLen true) == (141, 145)
#guard checkPsbtParsable { tx := wtx, inputs := [{}] } true == .ok ()

/-- A transaction of 100 000 taproot outputs: its global map passes `MAX_VEC_SIZE`. -/
def hugeTx : Tx := mkTx [] (List.replicate 100000 ⟨330, .p2tr (d "k")⟩)
#guard ({ tx := hugeTx, inputs := [] } : Psbt).globalMapLen false == 4300022
#guard checkPsbtParsable { tx := hugeTx, inputs := [] } false
  == .error (.internal "PSBT can't be parsed back: bitcoin consensus encoding error")
-- 93 000 outputs fit
#guard checkPsbtParsable { tx := mkTx [] (List.replicate 93000 ⟨330, .p2tr (d "k")⟩), inputs := [] }
  false == .ok ()

/-! ## Fascias -/

/-- One input spent by `sizedT`. -/
def sizedBundle : TransitionBundle :=
  { inputMap := OrdMap.ofList [(⟨⟨d "op"⟩, osAsset, 0⟩, sizedT.id)]
    knownTransitions := [⟨sizedT.id, sizedT⟩] }

def sizedFascia : Fascia :=
  { sealWitness :=
      { tx := mkTx [⟨⟨d "prev"⟩, 0⟩] [⟨0, .opReturn (some (d "c"))⟩]
        mpcBlock :=
          { depth := 0, cofactor := 0, crossSection := [.leaf ⟨d "c"⟩ ⟨d "b"⟩], entropy := some 7 }
        dbcProof := .opret }
    bundles := OrdMap.ofList [(⟨d "c"⟩, sizedBundle)] }

-- transaction 110, MPC block 81, opret proof 1, no SPV proof 1, the bundle map 296
#guard NoWallet.txStrictLen sizedFascia.sealWitness.tx == 110
#guard NoWallet.merkleBlockStrictLen sizedFascia.sealWitness.mpcBlock == 81
#guard NoWallet.fasciaStrictLen sizedFascia == 489
-- a tapret proof with a right branch partner; an SPV proof of two hashes
#guard NoWallet.dbcProofStrictLen (.tapret { internalKey := "k", partner := some (.rightBranch
    (d "l") (d "r")) }) == 100
#guard NoWallet.spvProofStrictLen ⟨5, 1, [d "a", d "b"]⟩ == 73
-- a fascia file within the bound loads
#guard RustOnly.loadFascia "/f" (.file 489 (some sizedFascia) false) == .ok sizedFascia

end Rgb.Examples.Sizes
