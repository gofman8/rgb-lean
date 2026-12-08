# rgb-lean

A Lean 4 model of the RGB protocol and of the [rgb-lib] wallet library: what
RGB can do, the rules it enforces, the bounds of every value and the expected
behaviour of each operation, written as executable Lean.

The model follows rgb-lib master `d0c3a56` (version `0.3.0-beta.7`) and the RGB
crates it uses, all `0.11.2-rc.2`: `rgb-ops`, `rgb-schemas`, `rgb-invoicing`,
`rgb-psbt-utils`, and `rgb-consensus` as rgb-lib patches it, at
rgb-protocol/rgb-consensus rev `09c49d2`.

It does not prove that RGB is secure. It assumes the cryptography works and
states what the protocol and the library do:

- **data**: every type that RGB commits to or rgb-lib stores, with its bounds;
- **rules**: every check, as a function that returns the error rgb-lib returns;
- **behaviour**: operations as state machines over wallets, stashes and a
  simulated Bitcoin chain;
- **scenarios**: `#guard` checks that run at build time, from a single seal to
  two wallets issuing, sending, refreshing and settling;
- **theorems**: statements that hold for every input, proven in Lean.

## Build

```sh
./scripts/check.sh   # refuses sorry/axioms, then lake build (runs every scenario)
```

Lean `4.36.0` (see `lean-toolchain`), core library only. CI runs the same script.

## How the model treats cryptography

RGB names objects by tagged hashes. The model keeps the tag and a canonical
encoding of the committed data in place of the hash (`Rgb.Core.Digest`): two
ids are equal exactly when the committed data is equal, which models a
collision-resistant hash without an axiom. A value that holds an id commits to
the whole id. A transition signature records its signing key and message and
verifies for that key's public key; its secret keys are names of at most 31 bytes,
which the public key holds whole. A Bitcoin key is named by the single-key script it
controls; a Bitcoin signature records its key, its sighash type and a digest of what its
BIP 143 (segwit v0) or BIP 341 (taproot) message commits to, which a node recomputes
from the outputs the transaction spends (`Bitcoin.Tx`). Hiding (a concealed seal does not
reveal its outpoint) is assumed, not modelled. Where RGB reads a hash as a number (MPC leaf
positions, the order of tap nodes), the model reads a 64-bit hash of the digest
(built on `Digest.fingerprint`). The text of an id shows 32 bits of that hash; the
wallet layer keys assets by these texts. Invoices and recipient ids write ids in a
text the wallets read back (`Lib.InvoiceCodec`). A block merkle node and a 64-byte
transaction hash the same 64 bytes when the node's children are the transaction's
halves, so that node has the transaction's id (`Bitcoin.Merkle`); the model does not
size transactions and takes any it splits as 64 bytes long.

A schema id read from an invoice is its 32 bytes, and its Baid64 checksum is the real SHA-256
of them (`Core.Baid64`), so that an id rgb-lib does not know shows as rgb-lib shows it.

AluVM's digest instructions write stand-in bytes built on the model's digest of the
string (`Consensus.Alu`), which the model assumes free of collisions. The proxy layer
uses a 32-byte stand-in for SHA-256 that the model assumes free of collisions
(`Lib.ProxyCrypto`): a key is a seed, its public key the hash of it, a
signature its public key and the hash of the message. BIP32 keys are 64-bit
fingerprints of their seed and path (`Lib.Keys`), and hub file ids 32 bits of a
digest of the file (`Lib.Multisig`), where the hub takes the whole SHA-256. An
encrypted payload keeps its plaintext and opens only with the key and nonce it was
sealed with (`Lib.ProxyCrypto`, `Lib.Backup`); secrecy is assumed, not modelled.

## What is modelled

| Area | Modules | Content |
|---|---|---|
| Core | `Core.Digest`, `Core.Collections`, `Core.Hex`, `Core.Baid64` | tagged commitments, ordered maps and sets, confinement bounds, hex text, Baid64 text of 32-byte ids (Base64 with its alphabet, the mnemonic of a SHA-256 checksum) |
| Bitcoin | `Bitcoin.Tx`, `Bitcoin.Chain`, `Bitcoin.Merkle`, `Bitcoin.Psbt` | transactions, outpoints, chain networks; transactions with a witness per input; signatures over the message of BIP 143 (segwit v0) or BIP 341 (taproot, key path or a script path's leaf) under their sighash type (ALL, NONE, SINGLE, ANYONECANPAY, taproot's DEFAULT), which commits to the input's spent amount (segwit v0) or to every input's spent amount and script (taproot, unless ANYONECANPAY); PSBTs as BIP 174 and BIP 371 have them (the unsigned transaction; each input's spent output and transaction, sighash type, keys with their origins (BIP 32 derivations, the taproot internal key, taproot keys with their leaves), signatures and final witness; each output's keys) and their combination and extraction, with its fee-rate limit; a chain with mempool, blocks, confirmations, coinbases, reorgs and the rules it relays by (double spends, duplicate inputs, fee rates, coinbase maturity, each input signed by the key of the script it spends over its message, each signature of a multisig leaf under its own sighash type); witness positions on a layer 1 (Bitcoin or Liquid) and their consensus order; block merkle trees, with the node a 64-byte transaction's halves make |
| Seals | `Consensus.Seal` | genesis and graph seals, witness-output seals, concealment |
| Operations | `Consensus.Ids`, `Consensus.Operation`, `Consensus.Bundle` | genesis, transitions, assignments, global state, metadata, operation ids, transition bundles; disclosures of operations and bundles (`OpDisclose`, `BundleDisclosure`) and their disclose hashes |
| Schemas | `Consensus.Schema`, `Consensus.Occurrences`, `Schemas.Numbers`, `Schemas.Standard`, `Schemas.Wrappers` | schema structure, occurrences; NIA, CFA, UDA, IFA, BFA and PFA with their AluVM scripts written out instruction by instruction; the rgb-schemas wrappers reading a contract's data (spec, terms, supplies, burns and their reasons, maximum supply, allocations, inflation allowances, mint rights, token data, links; the panics of a wrapper of another schema, a missing value and a burn type without a burned global, with their messages) |
| VM | `Consensus.Alu`, `Consensus.Vm`, `Consensus.Float` | AluVM as rgb-consensus builds it: integer, byte, string and float registers, the soft floats of the float registers (amplify_apfloat's IEEE and x87 formats with their rounding modes, status, NaN, infinities, signed zeros and subnormals; half's bf16 through `f32`; the decimal text of conversions), `Number` layouts and their stores, amplify's `i1024` rules behind signed results (its division's panics, `MIN`, its shift right), the control flow, put, move, compare, arithmetic, bitwise, byte string and digest instructions with their sizes, complexity, `st0` and panics, and the integer flags a library's bytecode keeps (one bit, decoded as both `signed` and `wrap`); the RGB opcodes (`svs`, `sas`, `sps`, `ldg`, `ldc`, `ldm`, `vts` with a key in each encoding secp256k1 parses, `plc`, ...); routines and calls between a schema's libraries; error codes from `a8[0]`; the jump counter and call stack that bound a run; bridge lock claims |
| Commitments | `Commit.Mpc`, `Commit.Dbc` | multi-protocol commitment trees, proofs and the merkle blocks witnesses keep (cross-sections of concealed subtrees and revealed leaves: concealment down to chosen contracts, merges, proofs and known messages); opret and tapret commitments, each in the first `OP_RETURN` or taproot output when that output is of its kind; anchors; SPV proofs, refused through a node that is a transaction |
| Container files | `Consensus.SchemaDef`, `Ops.Container` | files with the `RGB` prefix and the magic bytes of schema definitions, contracts, transfers and validated consignments, the universal loader; the ASCII armor with its headers, checksum and base85 data, and every parse error; schema definitions with their type libraries, verified, imported into the stash and exported; legacy V0 consignments and their conversion; the files of the legacy V0 store (`stash.dat`, `state.dat`, `index.dat`) read by strict deserialization |
| Builders | `Ops.Builder` | contract and transition builders: state named by its schema field, the strict-types check of global and metadata values, the state kind of each owned type, full inputs, values and types refused, assignments sorted by seal, the genesis validated on issue, the panics of a name or type the schema lacks |
| Validation | `Consensus.Validation`, `Consensus.Resolver` | both validation phases with every failure and warning (those that never arise are marked); phase 1 bundle by bundle (`Validator` start, next bundle, finish) and phase 2 witness by witness (tasks, a resolver checked once, resolutions recorded as safe or unsafe); witness resolvers |
| Standard types | `Stl.Types`, `Stl.Value` | ticker, name, details, precision, terms, token data, EVM and bridge types, with their bounds, strict-encoded sizes and the errors of building them from text; what the strict-types check of consensus accepts and what rgb-lib's StrictDecode reads (ASCII control characters too) |
| Containers and stash | `Ops.State`, `Ops.Consignment`, `Ops.Psbt`, `Ops.Witness`, `Ops.Stock`, `Ops.ContractData` | consignments, pending consignments, the constraint check of unchecked ones (`intoChecked`), fascia; RGB data in a PSBT (transitions, consumer maps, close method, batches; per output MPC entropy, messages and minimum depth, opret and tapret hosts; bytes another tool wrote) and its opret or tapret commit, with what a failed commit leaves; the strict-encoded size of a pushed transition (`TransitionTooBig`); terminal derivations; the stash: import, acceptance with merge-revealed copies, composition with retrieved SPV proofs, under a named witness and with the DAG of its operations, visibility, reorg (in)validation, witness statuses set by hand and resolved again (forced ones too), the unsafe history of an outpoint, single SPV proofs, the schemata listing; contract data (`ContractData`): a snapshot of a contract's visible state, globals and allocations by schema name, type and filter, and its history from a wallet's point of view; a read rgb-ops refuses fails with `ContractError` and a read it panics on with the panic's message |
| Invoices | `Invoice.Amount`, `Invoice.Invoice`, `Lib.InvoiceCodec` | amounts in fast32 text, coin amounts, allocations; the `rgb:` invoice URI with its parser (every error, in the library's order), printer and builder; rgb-lib's invoice layer: invoice data, the assignment each schema accepts, recipient ids, transport endpoints; the wallets' codec, the invoice a receive builds, the recipient a payer makes from an invoice |
| Wallet | `Lib.*` | rgb-lib: constants, enums, all 170 errors, objects, database, wallet state, balances, UTXO slots, BDK's view of the chain and the sync (`Lib.Bdk`, `Lib.Sync`: a full scan with its stop gap, a full sync of the revealed scripts, a fast sync of the pending witness scripts, the wallet's unconfirmed colored spends and a vanilla lookback, the unconfirmed incoming transactions evicted when no longer reported, the scripts of dropped transactions watched; a Bitcoin Core session's sync whatever the options: the node's blocks above the point where BDK's local chain agrees with it, a reorganisation's blocks replacing the ones they displace, matched by block filters when the node has them and again after a pass reveals scripts, then its mempool, evicting at its tip the wallet's unconfirmed transactions it lacks; `skip_sync`; the scripts of failed witness receives watched for a grace time; going online with the same or another indexer), vanilla operations (create UTXOs, send bitcoin, drain: begin, end, all in one) with BDK's coin selection and the inputs they reserve, the reservation index refusing an outpoint any operation reserved, the wallet's bitcoin transactions (`list_transactions`, which panics on the fee of a transaction spending outputs BDK lacks), failures of the wallet's own database and HTTP clients, address strings (`Address`, `parse_address_str` of segwit and base58 addresses, network names, the text of `get_address` and of a witness receive's address, the vanilla keychain behind vanilla addresses), transfers as `list_transfers` shows them (asset filters, scopes, proxies, invoices, consignment and PSBT paths), PSBT signing and finalizing as BDK runs them for the wallet's descriptors (`Lib.Signing`: the keys of its scripts on a begin's inputs and outputs, written again by signing; the non-witness UTXO, sighash and per-input checks; the colored and vanilla signers, each signing with the first key named at its origin once the key it derives there is that one (`InvalidKey`): the taproot key path when the key is the internal one, a signature per leaf of a script path as the leaf options allow, or the ECDSA signature, under the input's sighash type; a watch-only wallet signing nothing; the finalizer, which clears the outputs' key origins once every input is final; BDK's error texts), the signed PSBT every end takes (online first, then the PSBT read; the signed transaction extracted, refused above rust-bitcoin's fee-rate limit, which an RGB begin's PSBT meets too; broadcast, embedded in the consignment of a donation, a burn or a link, and posted to a send's sender proxy; the all-in-one calls signing between begin and end), a donation told by its signed paying witness, PSBT inspection (`inspect_psbt`), a wallet's fascia inspection (`inspect_fascia`: its inputs from the stash, the outputs it owns), issuance of the five schemas (each genesis made by rgb-ops' contract builder in rgb-lib's call order, its assignments sorted by seal), the asset object of each schema, `list_assets` by schema and `get_asset_metadata` with a UDA's token and the media its rows name, media files in the wallet's media directory (read and copied by issuance, taken from the media directory or the files given by an import and an out-of-band receive, posted with a consignment to the proxies that accept as many and fetched, decrypted and checked against the contract by a receiver, checked by going online) (`Lib.Assets`), receive (its invoice built as rgb-lib builds it; the type and amount a receiver accepts, by its receive amount policy), send (begin, end, all in one; every transition made by the transition builders), what each begin and end returns (the PSBT, the batch transfer, the fascia file, the MPC entropy and each operation's details), refresh (each transfer's new status or the error its refresh failed with), out-of-band exchange (consignments from files), contracts imported from and exported to files, fail and delete, inflate, burn, link (begin, end, all in one), BFA mints (begin, end, received mints waiting for their bridge locks), reject lists (checked by a receive, and by every operation on the inputs it spends, selected again without the rejected ones), the transfer status machine as a table, every status change the database makes logged (`Db.statusLog`); keys and mnemonics, account keys (`get_account_data`), the descriptors (`get_descriptors`), backups and restore, multisig wallets: their group keys and descriptors (`Lib.MultisigKeys`), the wallet `MultisigWallet::new` opens, the hub server (`Lib.Hub`), what a hub changes in the operations every wallet shares (`Lib.HubClient`: colored addresses handed out by the hub, one per transaction a begin tries, syncs revealing the indices it handed out, the transfer decisions registered there, no out-of-band exchange, received data left on the proxies), coordinated through the hub (`Lib.Keys`, `Lib.Backup`, `Lib.Multisig`); the data a `_begin` prepares for its `_end` (`Lib.TransferData`); batch transfers numbered by their own table; the wallet lifecycle in the directories of a file system: the lock an open wallet holds, `new` on an existing directory, `load` and the manifest, closing, backups of a wallet restored and opened (`Lib.Lifecycle`); a wallet made by an older rgb-lib opened: the database migrations in order with their record and data changes (outgoing operations from before the proxy protocol failed, old outgoing transfers given their transition), a database of a newer rgb-lib refused, legacy consignment file names given the `.rgb` extension, the legacy BDK file stores imported once, the legacy filesystem stash migrated into the database once (a failed run retried, a retired copy removed) and its V0 consignment files converted (`Lib.Upgrade`) |
| Invariants | `Lib.Invariants`, `Examples.States` | the rules rgb-lib's database and code rely on, as one check of a wallet (`Wallet.broken`): unique row indices and `UNIQUE` columns, indices below the counter that numbers their table, foreign keys, the status log a path of the status machine for each batch, ending at its status (at `failed` for a deleted batch), an incoming batch with one asset transfer holding one transfer, a reservation for one vanilla or one pending outgoing colored operation, an unspent UTXO's slots (allocations of transfers not failed and unpaid blind receives within `max_allocations_per_utxo`; per asset at most `u16::MAX` allocations, `u64::MAX` in amount and one mint right), balance sums (pending outgoing within settled and pending incoming), settled allocations backed by the stash; of a world, every consignment its wallets sent validating as a receive checks it (phase 1 for the schema of its genesis, phase 2 against the world's chain with the operation's own witness from the consignment); `scenario_wallets%` and `scenario_worlds%` gather every wallet state and world a scenario file names |
| Indexers | `Lib.Indexer` | indexer configs (Electrum, Esplora, Bitcoin Core with its credentials), the servers of the world, `check_indexer_url`, connecting (a server answering its protocol, a node's credentials and indexes, the network), sessions per indexer; syncs per protocol (requests of scripts to Electrum and Esplora, blocks and the mempool from a Bitcoin Core node, with or without block filters, and their errors); fee estimates and broadcasts per protocol through the session's indexer, as are a refresh's confirmations, tip and witness resolver and the SPV proofs of an operation's consignments; the no-wallet validation and SPV proof filling through the indexer config they are given |
| Proxies | `Lib.ProxyCrypto`, `Lib.Proxy`, `Lib.ProxyClient` | proxy protocol 1.0, a proxy server, the wallet through proxies |
| EVM | `Lib.Evm` | the JSON-RPC reads rgb-lib makes (bridge lock records, circulating supply, reject-list contracts in pages), retries, ABI decoding, mint lock statuses, the lock check of a sent mint, claim resolvers, the EVM chain checks of `go_online` |
| No-wallet API | `Lib.NoWallet`, `Lib.Url` | `validate_consignment` and `validate_consignment_with_resolver` in rgb-lib's check order (expected asset, offchain witness, phase 1, claims confirmed on the pending consignment by the claim resolvers of `Lib.Evm`, phase 2, reject lists, their URLs parsed as the `url` crate parses them: scheme, user info, host (IDNA with the URL deny list, IPv4, IPv6, opaque hosts), port), consignment and fascia inspection, `fill_spv_proofs` |
| Rust-only API | `Lib.RustOnly` | the methods RGB Lightning nodes use (`rust_only.rs`), each in rgb-lib's check order: `color_psbt` (one `transfer` transition per contract of the coloring info spending its visible allocations on the inputs, the output map's amounts on vouts shifted by one whenever an output is taproot (an `OP_RETURN` the coloring adds goes first then), static blindings, the nonce, every `InvalidColoringInfo` and panic; the opret commitment, the PSBT made again from its transaction when it had no `OP_RETURN`, what a failed coloring leaves of the caller's PSBT), `color_psbt_and_consume`, `consume_fascia` with a witness status, stash errors with `StockError`'s Display text (amplify's inner one: a unit variant's name, an unresolved witness's txid) (`ignored` for off-chain transactions), `upsert_witness`, `update_witnesses` with forced witnesses (each failure with rgb-ops' text of the resolver's error), `get_tx_height` (an indexer that does not answer reported with the resolver's text), `accept_transfer_consignment` (an off-chain transfer validated as a received consignment, checked against the reject list, into the stash without an asset row), `save_new_asset` (a contract whose schema the stash lacks refused with `StockError`'s text), `create_consignments` and `send_end_db_update_only` for a begun donation, `list_unspents_vanilla`, `is_asset_known`, `list_asset_media`, `get_send_consignment_path`, `check_proxy_url`, `load_fascia` (a fascia's strict encoding read within `FASCIA_MAX_LEN`); the stripped PSBT of `color_psbt` read back (`check_psbt_parsable`) |

## Bounds at a glance

The size-class maxima live in `Bound` (`Core.Collections`); this table points to
the modules that state each bound. How the model treats those marked *checked on ingestion* is
under Model simplifications.

| Bound | Value | Where |
|---|---|---|
| inputs of a transition, assignments of a type, bundle input map, known transitions | 1 to 65 535 | `Consensus.Operation`, `Consensus.Bundle` (checked on ingestion); the builders refuse more (`Ops.Builder`) |
| global state types / metadata types of an operation | at most 255 | `Consensus.Operation` (checked on ingestion); the builders refuse more (`Ops.Builder`) |
| values of a global type in one operation | 1 to 65 535 (checked on ingestion); the schema's occurrences and maximum may allow fewer | `Consensus.Operation`, `Consensus.Validation` |
| a structured value, a metadata value | at most 65 535 bytes, strict-encoded | `Consensus.Operation`, `Stl.Value`, `Ops.Builder` |
| issuer identity | 1 to 4 096 printable ASCII chars | `Consensus.Operation` (checked on ingestion) |
| MPC proof of an anchor / SPV proof of a witness | path at most 32 hashes, `u16` cofactor, `u32` position / path at most 32 hashes, height 1 to `u32`, `u32` position | `Ops.Consignment` (checked on ingestion) |
| bundles of a consignment | at most `u32` | `Ops.Consignment` (checked on ingestion), `Ops.Stock` (composition) |
| fungible amounts | `u64`, every output at least 1 | `Consensus.Vm` |
| jumps, calls and `exec`s of a validation routine / open calls | at most 65 535 / at most 65 535 | `Consensus.Alu` |
| a string register / integer, byte and float registers | at most 65 535 bytes / 32 per width | `Consensus.Alu` |
| MPC tree depth / cofactor attempts per depth | 0 to 31, built from 3 by default / 500 | `Commit.Mpc` |
| ticker / unicode ticker (BFA) / name / details | 1–8 / 1–8 chars / 1–40 / 1–255 bytes | `Stl.Types` |
| precision / attachments of a token / reject list URL | 0–18 / at most 20 / 1–8 000 | `Stl.Types` |
| allocations per UTXO | `min(max_allocations_per_utxo, 65 535)` | `Lib.Objects` |
| transport endpoints of an invoice or recipient | at most 1 (rgb-lib's tests raise it, a field of the wallet) | `Lib.Constants`, `Lib.Wallet` |
| invoice and operation expiration | at most 10 years ahead; an operation at least 300 s ahead and 600 s before the earliest invoice it pays | `Lib.Constants`, `Lib.Send` |
| fee rate | at least 1 sat/vB, `rate × 250` fits `u64` | `Lib.Vanilla` |
| outputs of a transaction | at most 21 million bitcoin together | `Bitcoin.Chain` |
| fee rate of a relayed transaction | at least the mempool's minimum (none by default); through `sendrawtransaction` at most `maxfeerate` (10 000 sat/vB by default) | `Bitcoin.Chain` |
| coinbase maturity | 100 confirmations before a spend; until then out of the settled and spendable balances and of BDK's coin selection (`create_utxos` spends it and the mempool refuses the transaction) | `Bitcoin.Chain`, `Lib.Wallet`, `Lib.Vanilla` |
| fee estimation target | 1 to 1 008 blocks | `Lib.Contracts` |
| a colored PSBT's output map / the allocations its inputs hold | amounts at most `u64` in total, vouts at most `u32` once shifted / at most `u64` in total | `Lib.RustOnly` |
| full scan stop gap | 20 unused scripts in a row from index 0; Esplora checks the count after each batch of 5 scripts | `Lib.Constants`, `Lib.Bdk` |
| scripts BDK indexes past the last revealed one | 25 | `Lib.Bdk` |
| dropped transactions a fast sync watches | 14 days after last seen or evicted | `Lib.Constants` |
| vanilla sync lookback, failed witness receive grace | `u32` (stated) | `Lib.Sync` |
| imported contract | at most 16 MiB | `Lib.Constants` |
| a transition pushed to a PSBT (`TransitionTooBig`) | strict encoding at most 16 777 215 bytes (theorem) | `Consensus.Operation`, `Ops.Psbt`, `Lib.Signing` |
| a stripped PSBT read back (`check_psbt_parsable`, after an RGB begin's commit and `color_psbt`) | global map at most `MAX_VEC_SIZE` (4 000 000) bytes | `Bitcoin.Psbt`, `Lib.Signing` |
| a fascia file read (`load_fascia`, `fascia_from_file`) | strict encoding at most `u32::MAX` bytes (theorem) | `Lib.NoWallet`, `Lib.RustOnly` |
| type libraries of a schema definition | at most 255 | `Consensus.SchemaDef` (stated) |
| reject list at a URL | at most 7 900 000 bytes, lines not counted | `Lib.RejectList` |
| reject list URL: port / Punycode label / IPv4 address | at most 65 535 / at most 2 000 characters after `xn--` / numbers within `u32`, at most four | `Lib.Url` |
| sender proxy retention grace a receiver accepts | at least one day | `Lib.Constants` |
| EVM reject list read | pages of 1 000 entries, at most 100 000 entries | `Lib.Evm`, `Lib.RejectList` |
| block a mint's lock is included before | after the block after the latest, `min_mint_lock_blocks` to `max_mint_lock_blocks` after the latest | `Lib.Evm` |
| EVM request retries | 2, after HTTP 502/503/504 or a send failure other than a timeout or a request that cannot be built | `Lib.Evm` |

## Scenarios (`Rgb/Examples`)

Each scenario file that names wallet states ends with a check of the wallet invariants on all of
them, and of the consignments its worlds hold as sent. Two states that break one are named in their
file's check: a database edited by hand (`ReceiveInvoice`), and a drain over the inputs of a begun
burn, after which rgb-lib's balance of the asset panics (`Vanilla`).

- `Chain`: broadcast, double spend, duplicate inputs, output and fee limits, input signatures
  (missing, by another key, over another transaction, on an `OP_RETURN` output, after the fee
  rules; over another amount or under another sighash type; every sighash type, a SINGLE with
  ANYONECANPAY signature kept in a larger transaction, a taproot signature over a wrong amount of
  another input), the messages' SINGLE output, spent outputs and leaf, copies merged into the
  signed one, mining,
  rollback; coinbases, their maturity and a reorg dropping one; merkle branches; witness
  positions on Bitcoin and Liquid, their order, and a resolver answering Bitcoin positions on
  any chain net, refusing a block before Bitcoin's first.
- `Operations`: operation ids, concealment, disclosures and disclose hashes, bundles,
  ordering inside a bundle, type numbers as text, signatures.
- `Commitments`: MPC trees for five contracts and their merkle blocks, concealed down to
  chosen contracts and merged with proofs again; opret and tapret (partners on either side),
  the output a proof's method must find first, SPV proofs, one through a 64-byte transaction.
- `Validation`: an NIA contract and transfer; refusals by its script, schema, contract,
  operation id, inputs, seals and commitments (the seals before the output rule),
  consignment type, chain network and resolver; a witness-output seal closed by a later witness; a transition without
  inputs given twice, which the constraint check of unchecked consignments refuses, with the
  other structural bounds; unknown claims; safe height and SPV proofs; phase 1 bundle by bundle and
  witnesses resolved one by one (safe, unsafe, archived, unknown, another txid), all at once
  stopping at a failure with the answers before it kept; a pending
  consignment finalized; strict values the strict-types check refuses or StrictDecode reads.
- `Schemas`: IFA inflation, burn and link; UDA fractions; BFA mints and their
  bridge claims, confirmed in `Claim` order; PFA signatures; script offsets as in
  rgb-schemas; schema ids; the VM's entries, jumps, jump counter and `extr`.
- `AluVm`: every AluVM instruction group on its registers and `st0` (AluVM's own
  `bitwise.rs`, `bytes_con_test` and `vm.rs` cases among them), the stores that drop the
  top bytes of negative values, the panics, amplify's signed division, `i1024::MIN` and
  shift right, a library's integer flags as decoding reads them, routines and calls between
  libraries, the call depth and complexity limits, a `nop` the run never leaves, `cng`'s panic
  from 256 values, `vts` on the uncompressed and hybrid keys; a hash-locked custom schema whose
  routine checks a SHA-256 preimage and calls a helper library, refused without it.
- `AluFloat`: the soft floats (amplify_apfloat's own `to_string` and `from_decimal_string`
  cases, rgb-aluvm's own float and bf16 arithmetic cases): ties to even, overflow by rounding
  mode, exact and inexact underflow, NaN results, signed zeros, x87 values without their
  integer bit and their panics, orders, and conversions between widths through decimal text;
  the float instructions in runs (sizes, complexity, `st0`, panics) and a custom schema whose
  routine bounds a transfer's outputs with float division and conversion.
- `Stock`: stashes through a transfer and a reorganisation; seal witnesses that
  do not merge; the SPV proofs a stash stores, keeps or drops; stored and
  composed bundle order; ancestors spending several outputs of one parent;
  merge-revealed copies and copies that do not merge; stale consignments and their
  alternative witnesses; invalidation reaching later descendants; SPV proofs a
  composition retrieves; bundles of one height and the order a composition reveals
  the transitions of one bundle in; revalidation from an accepted consignment's
  operations and from a witness valid again; transfers under a named witness (an archived
  one refused) and the DAG of their history; unsafe history of an outpoint; SPV proofs stored
  one by one; schemata; fascia bundles out of order; contract state.
- `Builder`: the crate's tests (65 535 inputs, repeated seals); the NIA genesis and transfer of
  `Validation` built by name; every refusal in the builders' order, the panics, the stock
  entry points, the Display texts of builder errors and the internal error rgb-lib makes of
  them.
- `ContractData`: a contract's data read from the stashes of a transfer (allocations with their
  witnesses, globals and allocations by name, type and filter) and its history from the
  receiver's and the issuer's point of view; each panic of the readers (a name or type the schema
  lacks, a type the snapshot lacks, a value that does not decode, a witness filter taking genesis
  state, an unranked witness, mixed types in one fungible entry); the IFA, NIA and BFA wrappers
  and their panics, link globals, totals saturating; a bundle under two witnesses, its seal on
  the witness listed per valid witness, best first.
- `Container`: the NIA schema definition verified, each verification error, imported and
  exported, a later import adding its libraries; files of each container and the loaders'
  errors, the data's first bytes completing a short head; armor read back and every parse
  error, the crate's malformed texts; V0 consignments converted with and without a resolver.
- `Assets`: the asset objects of issuance and listings, filters, the metadata of every schema
  issued, imported, received, inflated, linked and minted; a UDA token with embedded media,
  attachments and a proof of reserves, read from the stash only when its row flags them; media
  rows shared by digest; an import refused without the media its contract defines, leaving none
  behind; a received contract in the stash from its acceptance; the contract file of a CFA and a
  UDA issuance at the path `list_transfers` gives.
- `Media`: media types read from files (signatures, markers, text in UTF-8 within its line and
  byte limits); UDA and CFA issuance with media files and every file
  error in rgb-lib's order; a UDA with media sent through a proxy (the media posted, a proxy
  accepting too few media refused, one not telling skipped, an HTTP client that cannot be built
  failing a donation before any proxy is asked) and received (fetched and saved;
  missing, undecryptable or forged media refused or failing the refresh); an out-of-band
  consignment with and without its media files; going online with a media file missing.
- `Wallet`, `Transfer`, `Operations2`: two rgb-lib wallets: setup, issuance,
  blind and witness receives, sends, donations, out-of-band exchange, refresh,
  settlement, balances, inflate, burn, link (parent and child holding each other's contract
  id, a linked id read without its prefix and dashes and named by its text, text that is not
  an id refused), their begin and end and their
  listing, failing and deleting transfers; input selection shared by the assets
  of a send, the state it moves along, change slots, UTXOs reserved by another
  operation; a transition's and a genesis's assignments sorted by seal; a receive and a refresh
  without the session's indexer, the
  out-of-band copy kept after the receive fails; a donation whose sender's broadcast fails, the
  consignment its end kept handed over out of band and its transaction broadcast by the
  receiver; unspents (with their derivation indexes), transfers and assets as the listings show them; vanilla
  transactions ended twice; fee rates a node refuses; drains BDK refuses; an immature
  coinbase output in the balances and out of the coin selection, spent by `create_utxos`, whose
  transaction the mempool refuses; the change address `create_utxos` takes; a donated
  witness output that a Bitcoin Core sync finds and `send_btc` does not spend before its
  receive is refreshed; the
  operations that make a backup required; the sync of going online; the invariant checks, each
  rule broken by hand and each per-asset limit of a UTXO's slots alone. Here and in
  `SafeHeight`, `ProxyTransfer`, `Mint` and `Multisig`, the statuses a transfer
  takes in the successive wallets are checked to be a path of the status machine.
- `Vanilla`: sending bitcoin and draining, begun and ended: the order of a send's checks,
  reservations, dry runs, concurrent begins with disjoint inputs, BDK's branch and bound and its
  cost of change, dust limits by script kind, unconfirmed outputs of version 3 transactions left
  out of a send and a drain, a send paying the wallet's own witness receive,
  drains spending reserved inputs (a begun burn's: the asset's balance then panics) and the
  reservation index, which also refuses an RGB begin and a dry-run send's end
  selecting colored UTXOs a drain reserved, ends refusing another operation's PSBT, ends twice, a
  drained witness receive; `list_transactions` newest first (confirmed ones by height), by type,
  with amounts, fees and
  confirmation times; `inspect_psbt` of a create-UTXOs and an RGB send PSBT, its unsigned
  size, its refusals, the signatures of every input and their bound, totals past `u64` (rgb-lib's
  panic).
- `Signing`: a create-UTXOs PSBT's UTXOs and the keys of its inputs and outputs; extraction and
  each refusal, the fee-rate limit and the panic; `sign_psbt` with and without options,
  finalizing or not (the outputs' key origins cleared or kept), the keys of the outputs written
  again, the internal key, a watch-only wallet, a PSBT that does not parse, missing and invalid
  non-witness UTXOs (the signer's own checks too), trusted witness UTXOs, sighash types and the
  message each signs, SINGLE without its output, a missing witness UTXO, combined PSBTs; the key
  a signer derives (`InvalidKey`, a key after its own); script paths (a signature per leaf, the
  key path with the internal key, the leaf options, leaves signed already); a segwit v0 wallet's
  keys, ECDSA signature, sighash types, a missing or taproot spent output and `InvalidKey`;
  `finalize_psbt` of signed and unsigned PSBTs, by the signer, a watch-only copy and another
  wallet, and by the keys an input names; ends: a watch-only wallet ending what its signer
  signed, unsigned and unfinalized PSBTs refused by the node, finalized ones ended (one signed
  with ANYONECANPAY), one signed over a wrong amount refused by the node, every end online before
  reading the PSBT, a burn end extracting before it looks the burn up, the signed transaction in a
  donation's and a burn's consignment and not in a transfer's, an unsigned donation and mint,
  another wallet's PSBT, the all-in-one send of a watch-only wallet; the fee-rate limit of an
  RGB begin and a vanilla end; a multisig input's witness from its cosigners' signatures, one or
  both over another amount refused by the node, taken in reverse `multi_a` order up to the
  threshold (another cosigner's bad signature left out), each under its own sighash type, a
  signature in another leaf not counted, a key-path signature taken first, the descriptor named
  by a cosigner key whose derived key it is.
- `SafeHeight`: a payment settled with zero confirmations and forwarded at once;
  the next receiver waits for the history to be mined, its heights read through the session's
  indexer; listings; the
  consistency check of `go_online`.
- `Proxy`: the proxy protocol: keys, identifiers, encrypted blobs, proof of
  work, error codes, a proxy server through transfers, NACKs and revocations.
- `Indexer`: rgb-lib's test servers: `check_indexer_url` for each protocol and its refusals
  (credentials, a missing cookie, no transaction index, another network, no verbose
  transactions); going online again with the same indexer, another one, one that does not
  answer; fee estimates and fee refusals per protocol; a server gone failing a sync, a broadcast
  and a fee estimate; syncs through a server whose node relays blocks only.
- `Sync`: payments a wallet sees only after a sync or its own broadcast; the `sync` call and
  its errors, `skip_sync` of the balance, the listing, `create_utxos` and `send_btc`, `drain_to`
  syncing always; a full scan's stop gap, which Esplora checks at the end of each batch of
  scripts, a full sync of the revealed scripts, a fast sync's vanilla lookback; a confirmed conflict replacing the wallet's payment; through a Bitcoin Core
  node with and without block filters: a payment seen from the mempool, then from its block,
  its listing panicking on the fee where an Electrum sync shows it (the output it spends comes
  along), the panic naming only the outputs BDK lacks, a node gone, every payment whatever the options, the lookahead instead of a stop gap, block
  filters matched again after a reveal, a reorganisation, evictions at the node's tip only, a
  replacement entering as a conflict, a vanilla sync seeing a colored output; failed witness receives
  whose scripts are watched for a grace time, paid after or before their fail; a TXO waiting
  while a receive on its shared script is pending; a witness receive settled without its sync.
- `ProxyTransfer`: the two wallets through a proxy: a reserved blind invoice, a
  send, the ACK releasing the transaction, settlement, a donation, a batch
  released on its last ACK, a witness receive and the destinations of a payment,
  address reuse, NACKs, the sender proxy retention grace, the checks of a send,
  unreachable, draining and authenticated proxies, a reusable invoice,
  expiration, revocation with `ack.clean`, a fee rate the node refuses, forged
  downloads, spam and copies sent to a reusable invoice, a sender proxy that
  cannot be trusted, a released send near its invoice expiration, refused posts,
  a download kept after a failed refresh, a receiver without encryption, unsafe
  history through the proxy, legacy transfers, an expired reusable invoice.
- `Mint`: a BFA issuance with several mint rights; the checks of a mint begin
  (last mint right, the bounds on the block the lock is included before, no
  EVM RPC URL); a mint whose lock is not recorded yet; the receiver checking the
  mint and waiting for its lock; the lock finalized, the mint ended and accepted,
  both settling with the bridge's circulating supply; an expired lock failing the
  mint at its end, by `fail_transfers` and at the receiver; mints a receiver
  refuses; mints to invoices asking for no amount; a checked mint whose inputs
  are spent elsewhere; mint rights moved by a send; a blind receive and a
  received payment refusing a second mint right on a UTXO; the media of a BFA's terms (built by
  hand: rgb-lib issues none) fetched at a received mint's first check, the mint refused
  without it; the record of a checked mint kept when the media fetch after it fails; a mint end
  without the consignment file its begin wrote; a mint begin failing on a media file gone after
  its consignment is posted, the file and the proxy's copy kept, the receiver refusing the mint.
- `Lifecycle`: wallets created, closed and opened again: the directory lock against a second
  instance, a load or a restore; the manifest `load` reads back and the settings `new` refuses
  to change; manifests (one without its database type too) and directories `load` refuses;
  directories from before the manifest;
  backups restored and loaded, the descriptors the same after a load and a restore; restores into empty, locked, interrupted or occupied directories,
  failed extractions and archives refused before extraction; a wallet's assets, transfers and
  UTXOs across a close and a backup, an operation begun before closing ended after opening
  again and unknown to a wallet restored from an earlier backup; a wallet recovered from its
  keys alone, with its bitcoins and its transactions, all listed as incoming, and without its
  RGB state; a multisig wallet: its directory
  and lock, its creation checks in rgb-lib's order, the scripts every cosigner derives alike,
  its database opened again and upgraded.
- `ListTransfers`: transfers as `list_transfers` shows them: filters and scopes, the proxies
  used, sender proxies and invoices, consignment and PSBT paths through begins, ends, downloads,
  a failed refresh and an out-of-band handover.
- `OperationResults`: what the send and operation calls return: begins with and without a dry
  run, the fascia inspected with the entropy a begin reports, ends, the all-in-one send and the
  burn reason and mint operation in the details.
- `Upgrade`: wallets whose database lacks migrations, opened again: the migration record, a
  database of a newer rgb-lib refused, the incoming flag moved to the batch, reservations kept
  for their wallet transaction, sends begun or waiting for their counterparty failed and their
  `_end` refused, every transfer legacy and receives waiting for their counterparty failed by a
  refresh, old burns and inflations given their transition, consignment files renamed only
  while the extension migration is pending, a directory in the way of a rename; the legacy BDK
  stores of the signing and the watch-only wallet imported with the highest revealed indices
  and removed, a torn store's entries before the tear imported and the store kept but not read
  again, stores refused (short, other magic bytes, torn before any entry, a directory), BDK's
  checks of the imported network and descriptors, nothing committed on a refusal; a legacy
  stash migrated into the database (the assets, balances and transfers of the wallet whose
  stash stayed there), the store removed, a retired copy swept at the next open and left out of
  a backup, store files missing, of another type or followed by more bytes, a witness holding
  only its txid, a global value or a secret seal the index places in no bundle, nothing
  committed and the store migrated at the next open; V0 contracts, validated contracts and
  transfers saved as plain V1 files, validated transfers removed, other files kept, a bare txid
  or undecodable data refused, the walk of a tree capped.
- `Addresses`: segwit and base58 (P2PKH, P2SH) address text read back as scripts, of the
  wallet's network only (base58 ones of its network kind); text that is not an address (the
  empty text too), unknown
  prefixes, base58 data of another length or version byte and unknown network names refused;
  the addresses `send_btc`, `drain_to` and a witness receive reusing an address refuse, a base58
  address paid at its output type's dust limit; another vanilla keychain giving other vanilla
  addresses.
- `OwnFailures`: a wallet database refusing statements failing a wallet's opening and a backup,
  writing nothing; an HTTP client that cannot be built failing a send's end and going online with
  an EVM chain, leaving a send and a receive without a usable proxy, and a refresh without a
  listing.
- `ReceiveInvoice`: the wallets' codec (SHA-256 vectors, the Baid64 text and mnemonic of
  rgb-lib's schema ids, a schema id rgb-lib does not know read with its mnemonic or embedded
  checksum and an invoice naming it); the invoice of every schema and requested
  assignment read back; endpoint order, encryption, rights, Liquid; payers making
  recipients from invoices, open invoices, mints, an expiry read as `i64`;
  recipient ids and scripts.
- `Multisig`: key derivation and mnemonics, account keys of each side; backup encryption, `backup_info` and
  restore; a 2-of-3 multisig group of wallets with a watch-only user through the hub: their
  descriptors, going online (the URL, the hub client built, the hub, the version, the token,
  the online options passed on) and the calls of a wallet never online,
  vanilla addresses the hub hands out, UTXOs created with two ACKs signed by the cosigners'
  signers and executed by every wallet, an NIA issuance every wallet imports in order, a send to a
  proxy recipient that needs two ACKs (its review, the ACK checks, the execution by each wallet,
  the hub's accept decision, the settlement), operations discarded by NACKs, the order rules, a
  legacy operation, a witness receive every wallet imports and its cosigner fails, a blind receive
  whose receive amount policy every wallet keeps, the receive data cosigners import, a send failed before a cosigner processes it, an approved operation the
  descriptors cannot finalize, an IFA inflation and burn, a restored wallet resuming at its
  backup's sync point, a hub threshold the descriptors do not share, a CFA issuance whose media
  every wallet saves (and the contract and media checks of the import), bitcoins sent with two
  ACKs, `inspect_psbt`, `inspect_fascia`, `finalize_psbt`, `export_contract`, `sync`,
  `delete_transfers` and the media directory of a multisig wallet; the files each wallet keeps
  apart, a recipient's NACK of a send the hub holds as accepted, a hub that stops answering in the
  middle of an init (`Hub.unanswered`) and a legacy transfer while the hub does not answer.
- `Contracts`: contract import and export through files (the import's path, size and
  loading checks in rgb-lib's order, an export never overwriting its file), out-of-band
  consignment files (one out of the bounds of its types does not load), fee estimation through the session's indexer, from Esplora, Electrum or
  Bitcoin Core (exact, online); a wallet's fascia inspection (inputs from its stash, the
  outputs it owns by its scripts, its DB's UTXOs and the concealed seals its stash knows, a
  concealed seal's recipient id on the contract's network, PSBT inputs that are not its own or
  not segwit, a contract its stash lacks, unknown inputs, a spent allocation the bundle does not
  spend, a P2TR output before the OP_RETURN one, its asset's schema refusing a link right on a NIA
  transition that an inspection without a wallet shows); the schema rule of an inspection's outputs
  (a schema's own types, a type it does not define, one it defines with state rgb-lib does not show,
  any type rgb-lib shows without a schema); the validation failure of an import; an IFA asset
  imported or received and its known circulating supply.
- `Sizes`: strict-encoded sizes of values, transitions, seals, MPC blocks, DBC and SPV proofs and
  fascias, and the serialized size of a PSBT's global map, on small cases; `VarInt` widths and
  script bytes; a PSBT of 100 000 taproot outputs refused by the parse-back check, one of 93 000
  read back.
- `Psbt`: double spends and copies that do not merge inside a PSBT, consumers set one
  by one, batches and their priority, data another tool wrote (close methods, consumers,
  transitions, a cycle among stored transitions); entropy and messages that cannot change,
  a minimum MPC depth; opret host, commit rules in rgb-psbt-utils' order, the first
  `OP_RETURN` output as the only host that takes the commitment, a host that is final, what a
  refused commit leaves; tapret commits (their witness valid, each refusal, an `OP_RETURN`
  output before the taproot one failing validation); terminal derivations as text and from
  derivation paths (their first two steps), with the texts of their parse errors; a message
  another tool wrote as bytes; the empty text of an embed error.
- `RejectList`: reject-list decisions; lines trimmed of Unicode white space.
- `ReceiveChecks`: the requested assignment type and the receive amount policy a
  receiver checks, out of band and through a proxy; donations accepted whatever
  they pay; each transfer to a reusable invoice checked; a policy needing an amount;
  a repeat payer to a reusable blind invoice, whose history carries its earlier
  payment; a copy of a received transfer refused on discovery; receives replaced
  before confirming: the outputs a sync drops or marks as not existing, a blinded
  UTXO gone refusing its payments, going online again, an output reported again,
  the wallet's own transaction kept; a refresh rolled back, whose proxy releases wait
  for its changes to be saved, discovering its transfer again.
- `RejectListWallet`: a burn, an inflation, a link, a send and a mint leaving out
  rejected inputs and selecting again (a new change address each time), or failing
  when the rest does not cover them; lists that cannot be read; the consignments of
  a full and a partial burn refused by the standalone validation once the list
  rejects their history, not the change of the split; a receiver refusing
  a transfer whose history the list rejects unless an allowed opout shields it, out
  of band and through a proxy, where the sender reads the NACK; a list the receiver
  cannot read (a URL not served, a chain without an RPC URL, no contract at its
  address) failing the refresh of the transfer, which waits; an RPC URL on another
  chain refused going online; sends from a received allocation with its history
  rejected, allowed or beside a rejected one; a BFA mint refused when checked,
  accepted once checked, once its lock is recorded or first seen finalized; on a
  list contract, an allow after a reject counting once finalized.
- `Invoice`: amounts and allocations as text, the test invoices of
  rgb-invoicing read back unchanged, every parse error and which one wins,
  the builder, the assignment each schema accepts.
- `NoWallet`: an offchain witness and an expected asset id in rgb-lib's check order,
  mint lock statuses, claims on the wrong chain, claims a custom resolver leaves unconfirmed, a pending consignment's claim confirmed, unconfirmed, unknown or failing, safe heights, reject-listed outputs from URL and
  EVM lists, BFA mints with a confirmed, pending or expired lock, inspection (a
  PSBT that does not parse or carries witnesses, a fascia without its entropy, type numbers, linked
  contracts, media digests, control characters in names and reject list URLs, a
  commitment behind a P2TR output, which consensus ignores), SPV proof filling; a consignment
  out of the bounds of its types, which no loader reads; an indexer given that does not answer
  or serves another network; EVM and reject list clients that cannot be built, after the checks
  before them; reject list URLs parsed whole before their scheme is read (an empty host, ports,
  IPv6 and IPv4 addresses, a domain IDNA refuses, an opaque host's forbidden character, no
  scheme), C0 controls and spaces around them trimmed.
- `RustOnly`: a PSBT Alice built colored (its taproot output puts the `OP_RETURN` first and shifts
  the vouts; a UDA on P2WPKH outputs with a nonce; an `OP_RETURN` already there; two contracts in
  one commitment; RGB data the PSBT carries: dropped with a PSBT made again, its MPC entropy and
  transitions kept, merged or conflicting, another contract's transition committed too), every
  refusal in rgb-lib's order, the RGB PSBT and commitment errors with rgb-psbt-utils' texts, what
  a failed coloring leaves of the caller's PSBT (made again with its `OP_RETURN`, its opret host
  flagged, its transition pushed and MPC commitment made); consumed, and its consignment accepted off-chain by Bob (a vout paying
  nothing, the offline, txid, file, schema and validation refusals, the reject list on what he
  receives) and saved as an asset (a known one breaking the unique index); the fascia of a
  commitment kept as ignored, archived and restored by hand, forced through `update_witnesses`,
  mined, and reported with the resolver's text when the indexer does not answer; transaction
  heights, and the resolver's text of an indexer that does not answer; a donation whose consignments `create_consignments` writes, ended in
  the database only; vanilla unspents, media, proxies and fascia files.

## Theorems (`Rgb/Properties`, `Rgb/Lib/StateMachine`, `Rgb/Lib/ProxyCrypto`)

- occurrences accept exactly the counts between their bounds;
- revealing or concealing seals never changes a transition or genesis id;
  revealing one in a bundle keeps the opids and ids of its known transitions;
- validation accepts the closing of a transition's input seals only when the
  witness spends each seal's outpoint, its first `OP_RETURN` or taproot output is
  of the anchor's method, and the anchor's proofs put the bundle's commitment in it;
- rules that `SchemaRules.make` builds hold the library of every routine of their
  schema, so validation never fails with `missingScript`;
- a passing `svs` means inputs and outputs sum to the same amount; `sas`/`sps`
  fix the output/input sums; outputs are never zero;
- the transfer status machine, a table of the status changes rgb-lib makes: final
  statuses have no exit, `initiated` is never refreshed, a transfer that exists
  settles only by refresh from waiting for the broadcast or for confirmations,
  `fail_transfers` acts on exactly the fallible statuses, the calls create transfers with
  statuses that start a path;
- the database logs each status change as it makes it (`Db.addBatch`, `Db.setBatchStatus`), an
  edge of the status machine when the change is one: failing a batch from a fallible status of
  its side, an end moving the batch its begin saved; `delete_transfers` changes no status, deletes
  failed batches only and, like failing a batch, keeps every reservation for one pending
  operation; every wallet's unspendable allocations are settled ones. The calls that drive
  statuses through these functions (refresh, `fail_transfers`, the out-of-band exchange, the
  begins and ends, multisig processing, the Rust-only end) are not proved: each scenario checks
  every status change of every wallet state it names against the table instead;
- the bundle id depends on the input map only; a passing DBC verification means the
  first `OP_RETURN` or taproot output is of the proof's method; a passing opret one puts
  the commitment in the first `OP_RETURN` output, a passing tapret one in the first
  taproot output;
- the two parties of a proxy transfer derive the same shared secret and keys,
  whichever side computes them;
- fee-rate bounds, wallet creation rules, allocation predicates; the invoice of a
  receive reads back the assignment the receive detected; a dry-run vanilla begin reserves
  nothing; a vanilla end refuses an RGB operation's PSBT and needs the wallet online; a
  reservation repeating an outpoint is refused; a witness never changes a transaction's id;
  finalizing a PSBT without inputs succeeds;
- mint lock statuses, and the blocks a mint begin accepts for its lock;
- a skipped sync checks nothing, one not skipped needs the wallet's session; a vanilla sync never
  changes the database; with nothing pending, reconciling the pending witness scripts changes
  nothing;
- a new session's handle is never the current one's, and going online with the same indexer
  keeps the handle; a server of another chain serves another network; `check_indexer_url` with
  credentials finds a Bitcoin Core node or fails;
- `list_assets` depends on its filter only through the schemas asked for, an empty filter asking
  for all; the metadata of an unknown asset is refused; a known media digest keeps its row; saving
  an asset takes one database-wide row index;
- a scope cuts the full transfer listing; the listing fails only for an unknown asset or batch;
  an issuance or a receive shows no PSBT and no change, an inflation no consignment;
- a singlesig wallet answers the hub hooks without a hub: it accepts a transfer and finds and
  registers no failure; the scripts `get_new_addresses` reveals include the index the hub handed
  out;
- a transition serializes exactly when its strict encoding fits 16 777 215 bytes, and pushing one
  the PSBT does not hold past that fails with `TransitionTooBig`; `check_psbt_parsable` passes
  exactly when the global map fits `MAX_VEC_SIZE`; `load_fascia` of a file that is exactly one
  fascia, and `fascia_from_file` of one within its size limit, fail exactly when its encoding
  passes `u32::MAX` bytes; a transition the PSBT holds is sized as merged with the pushed one.

## Model simplifications

- Ids, keys and signatures are symbolic (see above): a witness is one signature per input; an
  ECDSA signer signs the output of any non-taproot script with BIP 143's message, as a P2WPKH
  one; a multisig input's final witness names the spent script and carries the signatures
  miniscript takes, each with its message and type, and a multisig script's PSBT keys are its
  cosigners' keys with their leaf, without the NUMS internal key, merkle root and leaf script.
- Ids in invoices and recipient ids use the wallets' symbolic text: a contract id
  as its asset id text (a linked contract id, read as `ContractId::from_str` reads the text of
  a model id, is the contract of that text the wallet knows, else an id holding the text), a
  concealed seal or witness output as hex of its symbolic
  data with an optional `utxob:`/`wvout:` prefix (as Baid64); a schema id is its Baid64 text,
  read and shown as `baid64` reads and shows it (`Core.Baid64`). An external
  script has an address payload only when its text is the kind and hex a witness output's
  script is written with; for any other its recipient id is an `internal` error.
- Fee estimates are exact rationals, where rgb-lib computes an `f64`.
- Addresses are symbolic text: a segwit address is its network's prefix (`bc`, `tb`, `bcrt`), its
  kind and a payload (a key's name, or the hex of a taproot key digest's text); a base58 address
  (P2PKH, P2SH) is its data in hex (the version byte, then the hash) with no checksum, so a text
  that is not hex stands for base58 that does not decode. Error texts are rust-bitcoin's.
- Strict types are represented by the standard types themselves; a value
  conforms to a semantic type when it is of that type and within its bounds, where strict types
  decode its bytes, so a value of another type with the same encoding (a block number as an
  amount) passes the builders' check in rgb-ops.
- Fees use a fixed size formula; dust limits are those of the output type, and an
  external script not named by its kind gets the P2WPKH limit. BDK's coin selection runs on these sizes: branch
  and bound by effective value (ties in the order of the blocks confirming the UTXOs, the
  unconfirmed last, where BDK's unstable sort takes any), then the single random draw in that
  order; outputs keep the recipient first and the change last, where BDK
  shuffles them; a payment's change takes a new vanilla address, where BDK takes its first
  revealed unused one.
- `list_transactions` lists one block's transactions in BDK's canonical order, where BDK's
  sort leaves them in no set order; a funding transaction without inputs pays no fee.
- `inspect_psbt` gives symbolic address and script texts (an external script other than P2PKH
  and P2SH is its own text); the unsigned transaction's size counts another external script as
  P2WPKH.
- The bounds marked checked on ingestion in "Bounds at a glance" hold as RGB decodes or
  builds no value outside them; validation does not check them, so a witness bundle with no
  transition validates, and so does a transition without inputs, without which validation
  never fails with `cyclicGraph`. `UncheckedConsignment.intoChecked` refuses both and names
  the bound, where rgb-ops reports the decoder's error at that point; the wallet's receive
  paths do not call it. Value blobs above 65 535 bytes are left to validation's strict-types
  check. An anchor's MPC proof of 32 hashes passes the bounds; its validation fails as an
  invalid MPC proof, where rgb-consensus panics taking its depth as a `u5`.
- An entry or a jump into the middle of an instruction fails, where AluVM decodes from that
  byte; code holds whole instructions, where AluVM also runs code that ends inside one (a
  register `put` cut there reads no value, any other fails). An x87 division by a value whose
  fraction is zero follows a release build, where `sig::div` wraps a `usize` that a debug build
  checks and panics on. A routine that makes AluVM panic fails with its error code, where
  rgb-lib's process aborts; so does one that reaches a `nop` (the byte 0xFF, which AluVM's
  decoder does not read), where rgb-consensus, which sets no complexity limit, runs it forever.
  Library ids are symbolic: call targets are ordered by their text, where AluVM orders them by
  hash.
- An issuance whose name or reject list URL holds an ASCII control character returns an
  `internal` error where rgb-lib's contract builder panics. A reject list URL is parsed as the
  `url` crate parses it (`Lib.Url`) but for UTS 46's Unicode tables: a host label holding code
  points outside ASCII (percent-encoded UTF-8, or Punycode that decodes) is taken as valid when
  its ASCII characters are, where UTS 46 also checks those code points.
- PSBT keys are typed, so `InvalidContractId` never arises; bytes another tool wrote never
  decode as a transition, and stored transition data past 16 MiB is not pinned by a scenario. A commit draws no entropy: the
  caller passes the one it takes (`fresh`). A minimum MPC depth over 31, on which
  rgb-psbt-utils panics, returns `CommitError.panic`.
- Files and armor hold the data they decode to (`StrictData`) or bytes that decode as no
  container, and decoding errors carry no detail; armor ids are the model's id texts and the
  checksum its 64-bit hash of the data in 64 hex digits. Type libraries list the semantic types
  they define and their dependencies: references between types are not modelled, and the schema
  check knows the standard types only. A missing dependency is named by its id text, where
  strict types show its name and id mnemonic, and of the schema's types a definition lacks the
  first in the schema's order is reported, where strict types report the smallest id.
- A builder call that panics (a name, or a type number of metadata or state, the schema lacks,
  a transition completed without inputs) returns `BuilderFailure.panic` with the panic message.
- A consignment is composed from the requested operations in the order given, where
  rgb-ops takes them from a hash set.
- Sizes: a PSBT's global map holds its unsigned transaction (and the modifiable flag after
  `color_psbt`), other global keys not being kept; an external script not named by its kind counts
  as P2WPKH; a witness signature counts as the stack items it stands for (an ECDSA signature 72
  bytes with its key, a script-path spend a one-key leaf and a depth-0 control block); the
  transitions an RGB begin pushes are sized in the order of its bundles, where rgb-lib pushes side,
  main, then extra transitions. Guards cannot build a 16 MiB transition or a 4 GiB fascia: theorems
  pin those bounds.
- A contract data reader decodes every value of a global at once, where rgb-ops' iterator panics
  only when it reaches a value that does not decode, and a value decodes when it is of the
  type's semantic type, where strict types decode its bytes; that panic's message lacks the
  decoder's error after it. A history goes through allocations by opout and seal, where rgb-ops
  iterates hash sets, so the assertion on mixed types names the first type and the first other
  type in that order.
- Every indexer reports the world's one chain (without its mempool when its node relays blocks
  only); its updates always connect, so a sync gives no `failedBdkSync` error, and an Electrum or
  Esplora sync makes the local chain the chain's blocks. A server answers every call or none, so
  a failing sync fails at its first call. The texts of the indexer client libraries are rendered
  as on Linux, and URLs are matched as given. `fill_spv_proofs` reports a server that does not
  answer with that text, where rgb-lib's resolver client words it. A block filter matches the
  scripts its block's outputs pay and its inputs spend, without BIP158's false positives; a node
  always shares the wallet's genesis block, so `FilterIter` never fails with "maximum reorg depth
  exceeded". An
  output belongs to the wallet by the current window of revealed scripts and lookahead, where BDK
  indexes it when its transaction enters the graph. Funding transactions (without inputs) are
  coinbases for BDK's canonical view only: their outputs are mature at once. A step that fails
  drops what its sync or broadcast brought into BDK's view, which rgb-lib keeps in memory, except
  a failed consistency check and `fail_transfers`, which keep it.
- A proxy answers every call at once; a call to a URL where no proxy answers
  fails with the transport error. The model's size of an exported contract file is its
  genesis' encoding and the container's head.
- A file's media type is read from its bytes (a char below 256 standing for a byte, any other for
  its UTF-8) as `file-format` reads the formats the model knows: APNG, PNG, JPEG-LS, JPEG, GIF,
  PDF and Adobe Illustrator by their signatures and markers, then plain text in the first 16
  lines and 64 KiB; a file of any of the many more formats `file-format` knows reads as text or
  binary, unless it starts with one of these signatures. rgb-lib saves a token's attachments in
  no fixed order; the model saves them in id order, which only matters when two attachments share
  a digest with different media types.
- The database logs every status change of a batch transfer (`Db.statusLog`), a record rgb-lib
  does not keep, for the wallet invariants to check it against the status machine.
- Where pending outgoing amounts exceed the settled and pending incoming ones, rgb-lib's balance
  panics: `get_asset_balance` returns an `internal` error and `list_assets` shows the future
  balance as zero.
- Whether a wallet accepts received mints (a multisig wallet does not) is a field of the wallet.
- The hub URL check approximates the URL parser. A multisig signature names the cosigner key that
  made it, and BDK's finalizer counts the distinct cosigner keys of an input's index against the
  keychain's threshold. The hub's rules are the hub server's, but for the operation seed, which
  the hub takes for a send or a receive as rgb-lib's client posts it, where the hub server source
  takes no `seed` field. The operation data a multisig send, inflation or burn posts is the
  initiator's `PendingOp`; the `hub_ops` cache is the list of the file ids a wallet downloaded. An
  issued contract allocation on an output a sync does not find gives `internal` where rgb-lib
  panics.
- A multisig witness receive whose invoice pays a concealed seal returns an `internal` error
  where rgb-lib panics.
- A wallet database file holds the index of a snapshot of the wallet the world keeps
  (`World.databases`), standing for its bytes; an open wallet's snapshot is written when it makes
  a backup and when it is closed, where rgb-lib commits each change. The manifest is text of
  `key=value` lines in place of JSON, with serde's errors as model texts. Paths are canonical once
  a trailing `/` is dropped (no symbolic links), a restore stages in `.tmp` where rgb-lib draws a
  random name, and concurrent opens are shown one after the other. The files of `World.files`,
  by wallet directory, stay apart from the file system: a backup keeps a copy of the wallet's
  (`World.backupFiles`), which its restore gives the restored wallet directory.
  A migration changes the snapshot as its SQL changes the tables: a table it creates is empty and
  a column it adds takes its default; the record lists the migrations in the order they were
  applied. A legacy BDK store is text: the magic bytes, then one changeset entry per line with
  the network (standing for its genesis), the descriptors and the last revealed indices; its
  transactions and local chain are left out, a sync finds them again. The model knows only the
  zip signature of a backup file at a store's path. BDK's crash-recovery file of changes not
  committed (`bdk_pending.json`) is not modelled: rgb-lib writes it after a broadcast, deletes
  it when the call's changes commit and reads it when the wallet opens, so it outlives only a
  crash or a call failing after its broadcast (`send_end_db_update_only` missing a consignment
  file), whose BDK changes the model drops with the step (see BDK's view above). A legacy store file holds the data it decodes
  to, with a model text for data that do not; the stash's schemata, AluVM libraries, type system,
  children index and public opouts, which the migration does not read, are left out. Fascia files
  saved as JSON are not modelled: the model keeps an operation's fascia outside the file system.
  A converted consignment file keeps the size of its V0 file, and the walk of a tree counts its
  entries in path order where rgb-lib walks a stack of directory listings.
- A database refusing statements (`World.brokenDatabases`) fails where the model reads or writes
  the database file (opening a wallet, a backup), where rgb-lib fails at any statement of any
  call.
- The Rust-only API takes a txid as text of 8 hex digits, found by its text in the consignment or
  the indexer's chain; its coloring maps are iterated in key order, where rgb-lib iterates hash
  maps in no set order, and its random draws (the MPC entropy and the seal blindings without a
  static blinding) come from an `entropy` argument. The RGB data of a PSBT it colors (its
  proprietary keys, which the model's `Psbt` does not keep) is the state of `colorPsbtStep` and
  `colorPsbtAndConsumeStep` along with the PSBT, an argument of `colorPsbt` and
  `colorPsbtAndConsume`.
- An issuance's genesis seal blindings, random in rgb-lib, come from the time, the seal's place
  and the count of the wallet's assets. A NIA, IFA or BFA issuance writes no contract file
  (rgb-lib's `assets/<asset id>.rgb`, the path `list_transfers` gives), as its issuer has no file
  system; a CFA and a UDA issuance, on a file system, write it.
- Transfer files are outside the file system: an operation's directory is its `PendingOp`, but
  for the consignments it writes, which are in `World.files` with a receive's and the record of a
  mint the wallet checked (`rcv_mint.json`); `list_transfers`
  gives their paths in the wallet directory. A call that fails gives no world: the consignments an
  `_end` writes, the copy `provide_out_of_band_consignment` makes and the consignment `mint_begin`
  writes and posts before a later step fails are in the world its step leaves (`sendEndStep`,
  `operationEndStep`, `provideOutOfBandConsignmentStep`, `mintBeginStep`). A begin the
  reservation index refuses, its last step, leaves in rgb-lib the operation's directory, named by
  a txid the call never returns, with the fascia, the transfer data and the unsigned PSBT; no call
  reads it, and the model drops that `PendingOp` with the call's wallet.

[rgb-lib]: https://github.com/RGB-Tools/rgb-lib
