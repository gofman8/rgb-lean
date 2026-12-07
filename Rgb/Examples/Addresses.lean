import Rgb.Examples.ProxyTransfer

/-!
# Scenario: address strings

Address text as `Address::new` and `parse_address_str` read it (an address, then one of the
wallet's network), network names as `BitcoinNetwork::from_str` reads them, the text of
`get_address` and of a witness receive's address, the addresses `send_btc`, `drain_to` and a
witness receive reusing an address refuse, and the vanilla keychain behind vanilla addresses.
-/

namespace Rgb.Examples.AddressesScenario

open Rgb Rgb.Lib Rgb.Examples.WalletScenario Rgb.Examples.TransferScenario
open Rgb.Examples.ProxyTransferScenario

/-- Alice's first vanilla address on regtest. -/
def aliceAddr : String := (alice0.getAddress 1700000000).1
/-- The same script on another network. -/
def onNetwork (n : BitcoinNetwork) : String := (alice0.vanillaScript 0).address? n |>.getD ""

/-! ## Parsing -/

-- the text of `get_address` reads back as the wallet's script, on its network only
#guard parseAddressStr aliceAddr .regtest == .ok (alice0.vanillaScript 0)
#guard Address.new aliceAddr .regtest == .ok ⟨aliceAddr, .regtest⟩
#guard [BitcoinNetwork.mainnet, .testnet, .testnet4, .signet, .signetCustom].all fun n =>
  Address.new aliceAddr n == .error (.invalidAddress "belongs to another network")
-- testnets and signets share their addresses
#guard [BitcoinNetwork.testnet, .testnet4, .signet, .signetCustom].all fun n =>
  parseAddressStr (onNetwork .testnet) n == .ok (alice0.vanillaScript 0)
#guard parseAddressStr (onNetwork .mainnet) .mainnet == .ok (alice0.vanillaScript 0)
-- a segwit v0 key's address
#guard parseAddressStr payee .regtest == .ok (.p2wpkh "payee")
-- what is not an address: base58 text, too long for one, an unknown prefix, a bad payload
#guard Address.new "invalid" .regtest == .error (.invalidAddress "base58 error")
#guard Address.new ("".pushn 'a' 51) .regtest
  == .error (.invalidAddress "legacy address base58 string")
#guard Address.new "xy:wpkh:payee" .regtest
  == .error (.invalidAddress "tried to parse an unknown hrp")
#guard [ "bcrt:tr:zz", "bcrt:wpkh:", "bcrt:sh:aa"].all fun a =>
  Address.new a .regtest == .error (.invalidAddress "bech32 segwit decoding error")
-- network names, in any case, as the wallet manifest writes them too
#guard [("mainnet", BitcoinNetwork.mainnet), ("bitcoin", .mainnet), ("testnet", .testnet),
    ("testnet3", .testnet), ("testnet4", .testnet4), ("regtest", .regtest), ("signet", .signet),
    ("signetcustom", .signetCustom), ("REGTEST", .regtest)].all fun (t, n) =>
  BitcoinNetwork.ofStr t == .ok n
#guard [BitcoinNetwork.mainnet, .testnet, .testnet4, .signet, .regtest, .signetCustom].all fun n =>
  BitcoinNetwork.ofStr (Backup.networkName n) == .ok n
#guard BitcoinNetwork.ofStr "bitcoin-mainnet" == .error (.invalidBitcoinNetwork "bitcoin-mainnet")

/-! ## Calls taking an address -/

-- send_btc: the fee rate, then the address: not one, then one of another network
#guard (alice2.sendBtc world0 onl "invalid" 1000 0).map (·.2.2) matches .error (.invalidFeeRate _)
#guard (alice2.sendBtc world0 onl "invalid" 1000 1).map (·.2.2)
  == .error (.invalidAddress "base58 error")
#guard (alice2.sendBtcBegin world0 onl (onNetwork .testnet) 1000 1).map (·.2.txid)
  == .error (.invalidAddress "belongs to another network")
#guard (alice2.sendBtc world0 onl aliceAddr 1000 1).isOk
-- drain_to
#guard (alice2.drainTo world0 onl "invalid address" 1).map (·.2.2)
  == .error (.invalidAddress "base58 error")
#guard (alice2.drainToBegin world0 onl (onNetwork .mainnet) 1).map (·.2.txid)
  == .error (.invalidAddress "belongs to another network")
-- a witness receive reusing an address: an invalid one, one of another network
#guard (bob1.witnessReceive wp none (.fungible 10) exp [endpoint] (online := some bobO)
    (address := some "invalid")).map (·.2.2.recipientId)
  == .error (.cannotReuseAddress "invalid address: base58 error")
#guard (rw.1.witnessReceive rw.2.1 none (.fungible 20) exp [endpoint] (online := some bobO)
    (address := (addrW.address? .mainnet))).map (·.2.2.recipientId)
  == .error (.cannotReuseAddress "invalid address: belongs to another network")
-- the address a witness receive gives is its script's; a blind receive gives none
#guard rw.2.2.address == some (rw.1.addressOf addrW) &&
  (rw.2.2.address.map (parseAddressStr · .regtest)) == some (.ok addrW)
#guard inv1.address == none

/-! ## The vanilla keychain -/

/-- Alice's keys with vanilla keychain `k`. -/
def aliceK (k : Nat) : Wallet :=
  (Wallet.create dataOf { keysOf "alice" with vanillaKeychain := k }).toOption.get!
-- another vanilla keychain gives other vanilla addresses, the same colored ones
#guard ((aliceK 5).getAddress 1700000000).1 != aliceAddr &&
  (aliceK 5).coloredScript 0 == alice0.coloredScript 0 &&
  ((aliceK keychainBtc).getAddress 1700000000).1 == aliceAddr
-- its addresses are the wallet's vanilla ones
#guard (aliceK 5).isVanilla (scriptOf ((aliceK 5).getAddress 1700000000).1) &&
  !(aliceK 5).isVanilla (scriptOf aliceAddr)

end Rgb.Examples.AddressesScenario
