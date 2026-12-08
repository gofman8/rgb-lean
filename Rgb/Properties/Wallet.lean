import Rgb.Lib.Receive
import Rgb.Lib.Vanilla
import Rgb.Lib.Sync

/-!
# Wallet: expected behaviour

Rules of the wallet library that hold for every input.
-/

namespace Rgb.Lib

/-- A fee rate is accepted exactly between 1 sat/vB and the `u64` bound of `rate * 250`. -/
theorem checkFeeRate_ok_iff (r : Nat) : checkFeeRate r = .ok () ↔ 1 ≤ r ∧ r * 250 ≤ Bound.u64 := by
  unfold checkFeeRate minFeeRate
  by_cases h1 : r < 1
  · simp [h1]; omega
  · by_cases h2 : r * 250 > Bound.u64
    · simp [h1, h2]; try omega
    · simp [h1, h2]; try omega

/-- The key checks come first: keys they refuse fail the wallet with their error. -/
theorem create_keysFirst (data : WalletData) (keys : SinglesigKeys) (e : Error)
    (hk : keys.buildDescriptors data.bitcoinNetwork = .error e) :
    Wallet.create data keys = .error e := by
  simp [Wallet.create, hk]; rfl

/-- A wallet with valid keys needs a positive allocation cap. -/
theorem create_noMaxAllocations (data : WalletData) (keys : SinglesigKeys)
    (d : WalletDescriptors × Bool) (hk : keys.buildDescriptors data.bitcoinNetwork = .ok d)
    (h : data.maxAllocationsPerUtxo = 0) :
    Wallet.create data keys = .error .noMaxAllocationsPerUtxo := by
  simp [Wallet.create, hk, h]; rfl

/-- A wallet with valid keys needs at least one schema. -/
theorem create_noSupportedSchemas (data : WalletData) (keys : SinglesigKeys)
    (d : WalletDescriptors × Bool) (hk : keys.buildDescriptors data.bitcoinNetwork = .ok d)
    (h0 : data.maxAllocationsPerUtxo ≠ 0) (h : data.supportedSchemas = []) :
    Wallet.create data keys = .error .noSupportedSchemas := by
  simp [Wallet.create, hk, h, h0]; rfl

/-- An allocation is never both settled and future. -/
theorem settled_not_future (a : LocalRgbAllocation) : a.settled = true → a.future = false := by
  intro h
  simp [LocalRgbAllocation.future, h]

/-- A failed allocation counts nowhere: not settled, not future, not held. -/
theorem failed_counts_nowhere (a : LocalRgbAllocation) (h : a.status = .failed) :
    a.settled = false ∧ a.future = false ∧ a.held = false := by
  simp [LocalRgbAllocation.settled, LocalRgbAllocation.future, LocalRgbAllocation.held, h]

/-- Final statuses are not waiting, and only pending statuses are refreshed. -/
theorem final_not_waiting (s : TransferStatus) : s.isFinal = true → s.isWaiting = false := by
  cases s <;> decide

/-- Waiting confirmations is pending but not fallible: such a transfer settles or
fails by its deadline, never by `fail_transfers`. -/
theorem waitingConfirmations_not_fallible :
    TransferStatus.waitingConfirmations.isPending = true ∧
      TransferStatus.waitingConfirmations.isFallible = false := by decide

/-- A receive without an asset keeps a fungible request and refuses rights. -/
theorem narrow_without_asset (n : UInt64) :
    Wallet.narrowAssignment none (.fungible n) = .ok (.fungible n) ∧
      Wallet.narrowAssignment none .linkRight = .error .invalidAssignment ∧
      Wallet.narrowAssignment none .any = .ok .any := by
  simp [Wallet.narrowAssignment]

/-- For every schema, `Any` narrows to an assignment the schema supports, or stays
`Any` where several kinds are possible (IFA, BFA). -/
theorem narrow_any (s : AssetSchema) :
    Wallet.narrowAssignment (some s) .any = .ok s.anyAssignment := by
  simp [Wallet.narrowAssignment]

/-- A UDA never takes a fungible amount, and only BFA takes mint rights. -/
theorem schema_capabilities :
    AssetSchema.uda.supportsAssignment (.fungible 1) = false ∧
      (AssetSchema.all.filter (·.supportsAssignment .mintRight)) = [.bfa] ∧
      (AssetSchema.all.filter (!·.allowedOnMainnet)) = [.ifa, .bfa] := by decide

/-- The invoice of a receive reads back the assignment the receive detected: the state comes
from the requested assignment, the name from the detected one. -/
theorem invoiceAssignment_of_receive (s : Option AssetSchema) (a d : Assignment)
    (h : Wallet.narrowAssignment s a = .ok d) :
    invoiceAssignment s (Wallet.requestedState a) d.stateName? = .ok d := by
  rcases s with _ | s
  · cases a <;> simp [Wallet.narrowAssignment] at h <;> subst h <;> rfl
  · cases s <;> cases a <;>
      simp [Wallet.narrowAssignment, AssetSchema.supportsAssignment,
        AssetSchema.anyAssignment] at h <;>
      subst h <;> rfl

/-! ## Syncs -/

/-- Skipping the sync checks nothing, not even the online handle. -/
theorem syncIfRequested_skip (w : Wallet) (world : World) (o : Option Online) (kc : KeychainKind) :
    w.syncIfRequested world o true kc = .ok w := rfl

/-- A sync not skipped needs an online handle. -/
theorem syncIfRequested_noOnline (w : Wallet) (world : World) (kc : KeychainKind) :
    w.syncIfRequested world none false kc = .error .onlineNeeded := rfl

/-- An offline wallet cannot sync. -/
theorem sync_offline (w : Wallet) (world : World) (o : Online) (opts : SyncOptions)
    (h : w.onlineId = none) : w.sync world o opts = .error .offline := by
  simp [Wallet.sync, Wallet.checkOnline, h]; rfl

/-- Folding steps that keep the database keeps it. -/
theorem foldl_keeps_db {α : Type} (f : Wallet → α → Wallet) (hf : ∀ w a, (f w a).db = w.db) :
    ∀ (l : List α) (w : Wallet), (l.foldl f w).db = w.db
  | [], _ => rfl
  | a :: l, w => by simp only [List.foldl]; rw [foldl_keeps_db f hf l (f w a), hf]

/-- Revealing scripts keeps the database. -/
theorem revealTo_db (w : Wallet) (kc : KeychainKind) (i : Nat) : (w.revealTo kc i).db = w.db := by
  cases kc <;> rfl

/-- Indexing a transaction only reveals scripts. -/
theorem indexTx_db (w : Wallet) (tx : Tx) : (w.indexTx tx).db = w.db := by
  unfold Wallet.indexTx
  apply foldl_keeps_db
  intro w o
  cases w.ownerOf o.script with
  | none => rfl
  | some p => exact revealTo_db w p.1 p.2

/-- A vanilla sync changes BDK's view and the revealed scripts, never the database. -/
theorem syncBdkAndDbTxos_vanilla_db (w w' : Wallet) (world : World) (l : Nat) (s : SyncStrategy)
    (i : Bool) (h : w.syncBdkAndDbTxos world ⟨.vanilla l, s⟩ i = .ok w') : w'.db = w.db := by
  have hu : ∀ (v : Wallet) c now txs ev la, (v.applyUpdate c now txs ev la).db = v.db := by
    intro v c now txs ev la
    unfold Wallet.applyUpdate
    rw [foldl_keeps_db _ (fun w tx => indexTx_db w tx)]
    cases la with
    | none => rfl
    | some p => exact revealTo_db v p.1 p.2
  simp only [Wallet.syncBdkAndDbTxos] at h
  unfold Wallet.syncSession at h
  split at h
  · rename_i sess _
    unfold Wallet.syncNode at h
    cases hr : world.indexerNet.reach sess with
    | error e => simp [hr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | ok ix =>
      simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl
  · cases hv : w.indexerView world with
    | error e => simp [hv, bind, Except.bind] at h
    | ok ix =>
      simp only [hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      cases s <;> simp only [Wallet.syncBdk, Wallet.requestSpks, hu]

/-- With no pending witness script and no TXO flagged, reconciling changes nothing and watches
nothing. -/
theorem reconcilePendingWitness_noop (w : Wallet) (now : Nat) (hs : w.db.pendingWitnessScripts = [])
    (ht : w.db.txos.filter (·.pendingWitness) = []) : w.reconcilePendingWitness now = (w, []) := by
  simp [Wallet.reconcilePendingWitness, hs, ht]

/-- Revealing the indices a hub handed out keeps the database. -/
theorem revealHubIndices_db (w w' : Wallet) (world : World)
    (h : w.revealHubIndices world = .ok w') : w'.db = w.db := by
  unfold Wallet.revealHubIndices at h
  split at h
  · injection h with h; subst h; rfl
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · injection h with h; subst h; rfl

/-- A vanilla fast sync keeps the database. -/
theorem fastSyncVanilla_db (w w' : Wallet) (world : World) (h : w.fastSyncVanilla world = .ok w') :
    w'.db = w.db := by
  simp only [Wallet.fastSyncVanilla, Wallet.syncWallet, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    rw [syncBdkAndDbTxos_vanilla_db _ _ world _ _ _ h, revealHubIndices_db _ _ _ hv]

/-- With no vanilla script revealed, a vanilla fast sync queries no script of its own. -/
theorem fastSyncVanillaSpks_unrevealed (w : Wallet) (l : Nat) (h : w.vanillaNext = 0) :
    w.fastSyncVanillaSpks l = [] := by
  simp [Wallet.fastSyncVanillaSpks, h]

/-! ## Vanilla operations -/

/-- A vanilla end needs the wallet online, whatever PSBT it is given. -/
theorem sendBtcEnd_offline (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt)
    (h : w.onlineId = none) : w.sendBtcEnd world o psbt = .error .offline := by
  simp [Wallet.sendBtcEnd, Wallet.checkOnline, h]; rfl

theorem drainToEnd_offline (w : Wallet) (world : World) (o : Online) (psbt : Except String Psbt)
    (h : w.onlineId = none) : w.drainToEnd world o psbt = .error .offline := by
  simp [Wallet.drainToEnd, Wallet.checkOnline, h]; rfl

theorem createUtxosEnd_offline (w : Wallet) (world : World) (o : Online)
    (psbt : Except String Psbt) (h : w.onlineId = none) :
    w.createUtxosEnd world o psbt = .error .offline := by
  simp [Wallet.createUtxosEnd, Wallet.vanillaEnd, Wallet.checkOnline, h]; rfl

/-- A vanilla end refuses the transaction of a begun RGB operation. -/
theorem checkVanillaEnd_rgb (w : Wallet) (t : Txid) (ty : WalletTransactionType)
    (h : w.pending.any (·.txid == t) = true) :
    w.checkVanillaEnd t ty = .error (.wrongOperation (toString t)) := by
  simp [Wallet.checkVanillaEnd, h]; rfl

/-- A reservation repeating an outpoint is refused, for a vanilla or an RGB operation. -/
theorem Db.checkReservable_taken (db : Db) (tx : Tx)
    (h : tx.inputs.any (fun i => db.reserved.any (·.outpoint == i.prevout)) = true) :
    db.checkReservable tx = .error (.database reservedTxoTaken) := by
  simp only [Db.checkReservable, h]; rfl

theorem Db.reserveVanilla_taken (db : Db) (tx : Tx) (ty : WalletTransactionType)
    (h : tx.inputs.any (fun i => db.reserved.any (·.outpoint == i.prevout)) = true) :
    db.reserveVanilla tx ty = .error (.database reservedTxoTaken) := by
  simp only [Db.reserveVanilla, Db.checkReservable_taken db tx h]; rfl

/-- A drain's dry run leaves the wallet as its colored and vanilla fast syncs left it: it reserves
nothing. -/
theorem drainToBeginImpl_dryRun (w w' : Wallet) (world : World) (a : String) (r : Nat) (tx : Tx)
    (h : w.drainToBeginImpl world a r true = .ok (w', tx)) :
    (w.fastSyncColored world).bind (·.fastSyncVanilla world) = .ok w' := by
  unfold Wallet.drainToBeginImpl at h
  cases hc : checkFeeRate r with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
    cases hs : w.fastSyncColored world with
    | error e => simp [hc, hs, bind, Except.bind] at h
    | ok c =>
      cases hv : c.fastSyncVanilla world with
      | error e => simp [hc, hs, hv, bind, Except.bind] at h
      | ok v =>
        cases hp : parseAddressStr a v.data.bitcoinNetwork with
        | error e => simp [hc, hs, hv, hp, bind, Except.bind] at h
        | ok sc =>
          simp only [hc, hs, hv, hp, bind, Except.bind, pure, Except.pure] at h
          simp only [Except.bind, hv]
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp at h
              rw [h.1]

theorem vanillaAddress_db (w : Wallet) : w.vanillaAddress.2.db = w.db := by
  unfold Wallet.vanillaAddress; split <;> rfl

/-- A payment's dry run reserves nothing and adds no row: the database stays as it was, its
vanilla fast sync changing BDK's view only. -/
theorem sendBtcBeginImpl_dryRun_db (w w' : Wallet) (world : World) (ad : String) (a r : Nat)
    (tx : Tx) (h : w.sendBtcBeginImpl world ad a r true = .ok (w', tx)) : w'.db = w.db := by
  unfold Wallet.sendBtcBeginImpl at h
  cases hc : checkFeeRate r with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
    cases hv : w.fastSyncVanilla world with
    | error e => simp [hc, hv, bind, Except.bind] at h
    | ok v =>
      cases hp : parseAddressStr ad v.data.bitcoinNetwork with
      | error e => simp [hc, hv, hp, bind, Except.bind] at h
      | ok sc =>
        rw [← fastSyncVanilla_db w v world hv]
        simp only [hc, hv, hp, bind, Except.bind, pure, Except.pure, Bool.false_eq_true,
          ↓reduceIte] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · split at h
          · simp at h
          · simp at h
            rw [← h.1]
            split <;> simp [vanillaAddress_db]
/-! ## Indexers -/

/-- A new session's handle is never the current one's. -/
theorem freshOnlineId_ne (id now : Nat) : Wallet.freshOnlineId (some id) now ≠ id := by
  simp [Wallet.freshOnlineId]; omega

/-- A server of another chain's genesis serves another network. -/
theorem checkChainNet_wrong (s : IndexerServer) (c : ChainNet)
    (h : s.network.chainHashName ≠ c.chainHashName) :
    s.checkChainNet c = .error wrongChainNetText := by
  simp [IndexerServer.checkChainNet, h]; rfl

/-- With credentials the URL is a Bitcoin Core node's, or no indexer at all. -/
theorem checkIndexerUrl_auth (net : IndexerNet) (url : String) (a : BitcoindAuth)
    (n : BitcoinNetwork) (p : IndexerProtocol) (h : net.checkIndexerUrl url (some a) n = .ok p) :
    p = .bitcoind := by
  simp only [IndexerNet.checkIndexerUrl] at h
  cases hc : net.connect (.bitcoind url a) n.chainNet with
  | ok _ => simp [hc, IndexerConfig.protocol, pure, Except.pure] at h; exact h.symm
  | error e =>
    simp only [hc] at h
    split at h <;> simp_all [throw, throwThe, MonadExceptOf.throw, Option.isNone,
      IndexerConfig.protocol, pure, Except.pure]

/-- Online with the same indexer, going online keeps the handle, whatever else happens. -/
theorem goOnline_same_indexer (w : Wallet) (world : World) (skip : Bool)
    (evm : List (Nat × Evm.EvmChain)) (keys : List (String × String)) (l g : Nat)
    (cfg : IndexerConfig) (i : Nat) (s : IndexerSession) (hi : w.onlineId = some i)
    (hs : w.indexer = some s) (hc : s.config = cfg) :
    (w.goOnline world skip evm keys l g cfg).2.1 = ⟨i⟩ := by
  unfold Wallet.goOnline
  simp only [hi, hs, hc, Option.map, Option.isSome, Option.getD, beq_self_eq_true, Bool.and_self,
    ↓reduceIte]
  repeat' split
  all_goals rfl

/-! ## Asset listings, metadata and media rows -/

/-- `list_assets` depends on its filter only through the schemas it asks for. -/
theorem listAssets_eq_of_wants (w : Wallet) (f₁ f₂ : List AssetSchema) (now : Option Nat)
    (h : ∀ s, Wallet.wantsSchema f₁ s = Wallet.wantsSchema f₂ s) :
    w.listAssets f₁ now = w.listAssets f₂ now := by
  simp only [Wallet.listAssets, h]

/-- An empty filter lists every schema. -/
theorem listAssets_nil (w : Wallet) (now : Option Nat) :
    w.listAssets [] now = w.listAssets AssetSchema.all now :=
  listAssets_eq_of_wants w [] AssetSchema.all now fun s => by cases s <;> rfl

/-- The metadata of an asset the database does not know is refused as not found. -/
theorem getAssetMetadata_unknown (w : Wallet) (id : String) (h : w.db.asset? id = none) :
    w.getAssetMetadata id = .error (.assetNotFound id) := by
  simp [Wallet.getAssetMetadata, Wallet.asset?, h, bind, Except.bind]

/-- A known digest keeps its `media` row, and the database is unchanged. -/
theorem getOrInsertMedia_known (d : Db) (x mime : String) (m : DbMedia)
    (h : d.mediaByDigest? x = some m) : d.getOrInsertMedia x mime = (m.idx, d) := by
  simp [Db.getOrInsertMedia, h]

/-- `get_or_insert_media` takes no database-wide row index. -/
theorem getOrInsertMedia_next (d : Db) (x mime : String) :
    (d.getOrInsertMedia x mime).2.next = d.next := by
  unfold Db.getOrInsertMedia; split <;> rfl

/-- Nor does a token's media row. -/
theorem saveTokenMedia_next (d : Db) (t : Nat) (m : Media) (k : Option Nat) :
    (d.saveTokenMedia t m k).next = d.next := by
  have h := getOrInsertMedia_next d m.digest m.mime
  unfold Db.saveTokenMedia
  generalize d.getOrInsertMedia m.digest m.mime = p at h ⊢
  obtain ⟨i, d'⟩ := p
  exact h

/-- Nor does a token with its media rows. -/
theorem saveToken_next (d : Db) (ai : Nat) (t : Token) : (d.saveToken ai t).next = d.next := by
  have hl : ∀ (l : List (Nat × Media)) (d : Db) (ti : Nat),
      (l.foldl (fun d (k, m) => d.saveTokenMedia ti m (some k)) d).next = d.next := by
    intro l; induction l with
    | nil => intro d ti; rfl
    | cons x l ih => intro d ti; simp only [List.foldl]; rw [ih, saveTokenMedia_next]
  unfold Db.saveToken
  rw [hl]
  cases t.media <;> simp [saveTokenMedia_next]

/-- Saving an asset takes one database-wide row index: media and token rows number their own. -/
theorem addAsset_next (d : Db) (a : AssetData) : (d.addAsset a).2.next = d.next + 1 := by
  have hm : (d.saveTermsMedia a.media).2.next = d.next := by
    cases a.media <;> simp [Db.saveTermsMedia, getOrInsertMedia_next]
  unfold Db.addAsset
  generalize d.saveTermsMedia a.media = p at hm ⊢
  obtain ⟨mi, d'⟩ := p
  cases a.token <;> simp_all [Db.fresh, saveToken_next]

/-! ## Transfer listings -/

/-- `list_transfers` fails only for an unknown asset of the filter or an unknown batch. -/
theorem listTransfers_error (w : Wallet) (world : World) (f : AssetFilter) (s : TransferScope)
    (e : Error) (h : w.listTransfers world f s = .error e) :
    (∃ x, f = .id x ∧ e = .assetNotFound x) ∨
      (∃ i, s = .batchTransfer i ∧ e = .batchTransferNotFound i) := by
  unfold Wallet.listTransfers at h
  cases f with
  | id x =>
    cases ha : w.db.asset? x with
    | none =>
      simp [Wallet.asset?, ha, bind, Except.bind] at h
      exact .inl ⟨x, rfl, h.symm⟩
    | some a =>
      cases s with
      | batchTransfer i =>
        cases hb : (w.db.batch? i).isNone <;>
          simp [Wallet.asset?, ha, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] at h
        exact .inr ⟨i, rfl, h.symm⟩
      | _ => simp [Wallet.asset?, ha, bind, Except.bind, pure, Except.pure] at h
  | _ =>
    cases s with
    | batchTransfer i =>
      cases hb : (w.db.batch? i).isNone <;>
        simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      exact .inr ⟨i, rfl, h.symm⟩
    | _ => simp [pure, Except.pure] at h

/-- The scope's filter of a row list commutes with the view: a view keeps its batch's index and
TXID. -/
theorem filter_view (w : Wallet) (files : WalletFiles) (s : TransferScope)
    (l : List (DbTransfer × DbAssetTransfer × DbBatchTransfer)) :
    (l.filter fun (_, _, b) => s.admits b.idx (b.txid.map toString)).map
      (fun (t, a, b) => w.transferView files t a b) =
    (l.map fun (t, a, b) => w.transferView files t a b).filter
      fun v => s.admits v.batchTransferIdx (v.txid.map toString) := by
  rw [List.filter_map]
  rfl

/-- A scope cuts the full listing (`check_scopes_match_all`), once its batch exists. -/
theorem listTransfers_scope (w : Wallet) (world : World) (f : AssetFilter) (s : TransferScope)
    (h : ∀ i, s = .batchTransfer i → (w.db.batch? i).isSome) :
    w.listTransfers world f s = (w.listTransfers world f).map
      (·.filter fun v => s.admits v.batchTransferIdx (v.txid.map toString)) := by
  have htrue {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.filter, ih]
  have hall (i : Nat) (t : Option String) : TransferScope.all.admits i t = true := rfl
  have hb : ∀ i, s = .batchTransfer i → (w.db.batch? i).isNone = false := by
    intro i hi; simpa using h i hi
  unfold Wallet.listTransfers
  cases f with
  | id x =>
    cases ha : w.db.asset? x with
    | none => simp [Wallet.asset?, ha, bind, Except.bind, Except.map]
    | some a =>
      cases s with
      | batchTransfer i =>
        simp [Wallet.asset?, ha, hb i rfl, bind, Except.bind, pure, Except.pure, Except.map,
          hall, htrue, filter_view]
      | _ => simp [Wallet.asset?, ha, bind, Except.bind, pure, Except.pure, Except.map, hall,
          htrue, filter_view]
  | _ =>
    cases s with
    | batchTransfer i =>
      simp [hb i rfl, pure, Except.pure, Except.map, hall, htrue, filter_view]
    | _ => simp [pure, Except.pure, Except.map, hall, htrue, filter_view]

/-- An issuance or a receive shows no PSBT and no change (`get_transfer_data`), even the receive
of a send to self, whose batch has the TXID of an operation the wallet began. -/
theorem transferView_incoming (w : Wallet) (files : WalletFiles) (t : DbTransfer)
    (a : DbAssetTransfer) (b : DbBatchTransfer)
    (h : (w.transferView files t a b).kind.isIncoming = true) :
    (w.transferView files t a b).psbtPath = none ∧
      (w.transferView files t a b).changeUtxos = [] := by
  simp only [Wallet.transferView] at h ⊢
  simp [h]

/-- An inflation shows no consignment: it has no counterparty. -/
theorem transferView_inflation (w : Wallet) (files : WalletFiles) (t : DbTransfer)
    (a : DbAssetTransfer) (b : DbBatchTransfer)
    (h : (w.transferView files t a b).kind = .inflation) :
    (w.transferView files t a b).consignmentPath = none := by
  simp only [Wallet.transferView] at h ⊢
  simp [h]

/-- A witness never changes a transaction's id. -/
theorem Tx.txid_withWitness (tx : Tx) (ws : List (Option TxSig)) :
    (tx.withWitness ws).txid = tx.txid := by
  unfold Tx.withWitness; split <;> rfl

/-- Finalizing a PSBT without inputs succeeds. -/
theorem Wallet.finalizeInputs_noInputs (w : Wallet) (tx : Tx) :
    (w.finalizeInputs { tx, inputs := [] }).2 = true := rfl

/-! ## The hooks of a multisig wallet -/

/-- A singlesig wallet accepts a transfer without asking a hub. -/
theorem Wallet.hubAcceptStatus_singlesig (w : Wallet) (bi : Nat) (world : World)
    (h : w.isMultisig = false) : (w.hubAcceptStatus bi).exec world = (.ok (some true), world) := by
  simp [Wallet.hubAcceptStatus, h]; rfl

/-- A singlesig wallet finds no failure registered on a hub. -/
theorem Wallet.hubFailStatus_singlesig (w : Wallet) (bi : Nat) (world : World)
    (h : w.isMultisig = false) : (w.hubFailStatus bi).exec world = (.ok false, world) := by
  simp [Wallet.hubFailStatus, h]; rfl

/-- A singlesig wallet registers no failure on a hub. -/
theorem Wallet.setHubFailStatus_singlesig (w : Wallet) (bi : Nat) (world : World)
    (h : w.isMultisig = false) : (w.setHubFailStatus bi).exec world = (.ok (), world) := by
  simp [Wallet.setHubFailStatus, h]; rfl

/-- The scripts `get_new_addresses` reveals include the one at the index the hub handed out. -/
theorem Wallet.hubRevealNext_gt (next first count : Nat) (h : 0 < count) :
    first < Wallet.hubRevealNext next first count := by
  unfold Wallet.hubRevealNext; split <;> omega

end Rgb.Lib
