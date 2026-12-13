import Percolator.Verify.TypedRewardAccountDbOpPres

/-!
Persistent account-database write masks, `Frame` lifting from `commitTx`, opcode effect predicates
`D1`–`D4`, and pure helper lemmas for raw `CompleteRewardDbStep` preservation.
-/
namespace Percolator.Verify.TypedRewardDbFrame

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardAccountDbLiveness (settlementBurnMem)

abbrev V (t : RewardDbTxn) (c : AccountDb) (j : Nat) : AccountView :=
  accPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) j

abbrev AtKey (t : RewardDbTxn) (j : Nat) (k : Pubkey) : Prop :=
  (t.metas[j]?).map TxAccMeta.key = some k

abbrev Run (a : Pubkey) (L : RewardDbLayout) (c d : AccountDb)
    (t : RewardDbTxn) (op : UInt8) : Prop :=
  CompleteRewardDbInv a L c ∧ a ∉ t.signers ∧ byteArrayRead t.ix 0 = op ∧
    t.Bound L c ∧ t.Succeeds L c d

abbrev Mask := Pubkey → Nat → Prop

def Slot (t : RewardDbTxn) (c : AccountDb) (k : Pubkey) (p : AccountView) : Prop :=
  ∃ (j : Nat) (h : j < t.metas.length), (t.metas[j]'h).key = k ∧
    ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ h)).isDup = false ∧
    p = V t c j

def Local (t : RewardDbTxn) (c : AccountDb) (u : SvmState) (W : Mask) : Prop :=
  ∀ k p, Slot t c k p → metaIsWritable t.metas k = true →
    accOwner u p = dbOwner c k ∧ (u.readU64 (p + 80)).toNat = (dbData c k).size ∧
    ∀ i, i < (dbData c k).size → ¬ W k i →
      u.mem (p.dataPtr + UInt64.ofNat i) = byteArrayRead (dbData c k) i

structure Frame (c d : AccountDb) (W : Mask) : Prop where
  owner : ∀ k, dbOwner d k = dbOwner c k
  size : ∀ k, (dbData d k).size = (dbData c k).size
  byte : ∀ k i, ¬ W k i → byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i

theorem liftFrame {t : RewardDbTxn} {c : AccountDb} {u : SvmState} {W : Mask}
    (h : Local t c u W) : Frame c (commitTx c t.metas t.signers u) W := by
  let d := commitTx c t.metas t.signers u
  have one (k : Pubkey) : dbOwner d k = dbOwner c k ∧
      (dbData d k).size = (dbData c k).size ∧
      ∀ i, ¬ W k i → byteArrayRead (dbData d k) i = byteArrayRead (dbData c k) i := by
    cases w : metaIsWritable t.metas k with
    | false =>
      simp only [d, dbOwner, dbData, Chain.acctOrEmpty, commitTx_readOnly_eq _ _ _ _ w]
      exact ⟨trivial, trivial, fun _ _ => trivial⟩
    | true =>
      obtain ⟨j, hj, hk, nd, eq⟩ := commitTx_writable_slot c t.metas t.signers u w
      obtain ⟨o, n, b⟩ := h k (V t c j) ⟨j, hj, hk, nd, rfl⟩ w
      have data : dbData d k = readByteArray u (V t c j).dataPtr (dbData c k).size := by
        rw [← n]
        unfold dbData d Chain.acctOrEmpty
        rw [eq]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · unfold dbOwner d Chain.acctOrEmpty
        rw [eq]
        exact o
      · rw [data, readByteArray_size]
      · intro i hi
        rw [data]
        by_cases fit : i < (dbData c k).size
        · rw [byteArrayRead_readByteArray _ _ _ _ fit]
          exact b i fit hi
        · simp [byteArrayRead, readByteArray_size, fit]
  exact ⟨fun k => (one k).1, fun k => (one k).2.1, fun k => (one k).2.2⟩

theorem Frame.same {c d : AccountDb} {W : Mask} {k : Pubkey}
    (h : Frame c d W) (off : ∀ i, ¬ W k i) : dbData d k = dbData c k :=
  byteArray_ext_of_read_eq (h.size k) fun i _ => h.byte k i (off i)

theorem frozenWord {c d : AccountDb} {W : Mask} {k : Pubkey} {o : UInt64}
    (fr : Frame c d W) (f : ∀ i, i < 8 → ¬ W k (o.toNat + i)) :
    dbWord d k o = dbWord c k o :=
  byteArrayReadU64_eq_of_bytes (fun i hi => fr.byte _ _ (f i hi))

theorem frozenPubkey {c d : AccountDb} {W : Mask} {k : Pubkey} {o : UInt64}
    (fr : Frame c d W) (f : ∀ i, i < 32 → ¬ W k (o.toNat + i))
    (hnw : o.toNat + 32 < 2 ^ 64) :
    dbPubkey d k o = dbPubkey c k o := by
  have w (off : UInt64) (k0 : Nat) (hk0 : off.toNat = k0) (hlim : k0 + 8 ≤ 32) :
      dbWord d k (o + off) = dbWord c k (o + off) := by
    apply frozenWord fr
    intro i hi
    have hadd : (o + off).toNat = o.toNat + k0 := by
      rw [u64_add_toNat_noWrap (by omega), hk0]
    rw [hadd, Nat.add_assoc]
    exact f (k0 + i) (by omega)
  have h0 : dbWord d k o = dbWord c k o := frozenWord fr (fun i hi => f i (by omega))
  have h8 := w 8 8 rfl (by decide)
  have h16 := w 16 16 rfl (by decide)
  have h24 := w 24 24 rfl (by decide)
  unfold dbPubkey
  rw [h0, h8, h16, h24]

theorem sameRec {L : RewardDbLayout} {c d : AccountDb} {W : Mask} {k e : Pubkey}
    (h : Frame c d W) (f : dbOwner c k = L.progId → ∀ i, ¬ W k i) (id : UInt64) :
    RewardReceiptBound L d k e id ↔ RewardReceiptBound L c k e id := by
  unfold RewardReceiptBound
  rw [h.owner]
  by_cases o : dbOwner c k = L.progId
  · simp only [dbPubkey, dbWord, h.same (f o)]
  · simp [o]

theorem recUniq {L : RewardDbLayout} {c : AccountDb} {k e x : Pubkey} {id j : UInt64}
    (h : RewardReceiptBound L c k e id) :
    RewardReceiptBound L c k x j ↔ x = e ∧ j = id := by
  obtain ⟨own, mg, cfg, ep, i⟩ := h
  simp [RewardReceiptBound, own, mg, cfg, ep, i, eq_comm]

abbrev N (c : AccountDb) (k : Pubkey) (i : UInt64) : Nat := (dbWord c k i).toNat
abbrev bal (c : AccountDb) (k : Pubkey) : Nat := N c k SPL_TOKEN_AMOUNT_OFF
abbrev magic (c : AccountDb) (k : Pubkey) : UInt32 := (dbWord c k 0).toUInt32
abbrev E (c : AccountDb) (e : Pubkey) : Epoch := dbEpoch c e []
abbrev amt (c : AccountDb) (r : Pubkey) : Nat := N c r BidOff.amount
abbrev A (L : RewardDbLayout) (c : AccountDb) : Nat := N c L.cfgKey RewOff.activeQuote
abbrev R (L : RewardDbLayout) (c : AccountDb) : Nat := N c L.cfgKey RewOff.rolloverQuote
abbrev P (L : RewardDbLayout) (c : AccountDb) : Nat := N c L.cfgKey RewOff.pendingClaims

def dust (x : Epoch) (b : Nat) : Nat :=
  if 0 < x.totalBids ∧ x.claimedBids + b = x.totalBids then x.remaining - x.payout b else 0

def edits (L : RewardDbLayout) (c : AccountDb) (op : UInt8) (e r : Pubkey) : Mask := fun k i =>
  (dbOwner c k ≠ L.progId ∧ k ≠ L.quoteVaultKey ∧ k ≠ L.targetEscrowKey) ∨
  ((op = 3 ∨ op = 4) ∧ k = L.quoteVaultKey ∧ 64 ≤ i ∧ i < 72) ∨
  (op ≠ 1 ∧ k = L.targetEscrowKey ∧ 64 ≤ i ∧ i < 72) ∨
  (k = L.cfgKey ∧ ((op = 1 ∧ 296 ≤ i ∧ i < 376) ∨ (op = 3 ∧ 344 ≤ i) ∨
    (op = 4 ∧ 368 ≤ i ∧ i < 384))) ∨
  (k = e ∧ (op = 1 ∨ (op = 2 ∧ 64 ≤ i ∧ i < 72) ∨
    (op = 3 ∧ (i = 4 ∨ 72 ≤ i ∧ i < 80)) ∨ (op = 4 ∧ 96 ≤ i))) ∨
  (k = r ∧ (op = 2 ∨ op = 4))

def D1 (L : RewardDbLayout) (c d : AccountDb) (e : Pubkey) : Prop :=
  dbOwner c e = L.progId ∧ magic c e = 0 ∧ magic d e = MAGIC_EPOCH ∧
  dbPubkey d e EpochOff.cfg = L.cfgKey ∧ dbByte d e EpochOff.settled = 0 ∧
  dbPubkey d L.cfgKey RewOff.activeEpochAcc = e ∧
  (E d e).quotePot = A L d ∧ (E d e).totalBids = 0 ∧
  (E d e).claimedBids = 0 ∧ (E d e).claimedQuote = 0 ∧ A L d + R L d = R L c

def D2 (L : RewardDbLayout) (c d : AccountDb) (e r : Pubkey) : Prop :=
  (magic c r = 0 ∨ RewardReceiptBound L c r e (dbWord c e EpochOff.epochId)) ∧
  RewardReceiptBound L d r e (dbWord c e EpochOff.epochId) ∧
  ∃ n : Nat, 0 < n ∧ bal d L.targetEscrowKey = bal c L.targetEscrowKey + n ∧
    (E d e).totalBids = (E c e).totalBids + n ∧
    amt d r = (if magic c r = 0 then 0 else amt c r) + n

def D3 (L : RewardDbLayout) (c d : AccountDb) (e : Pubkey) : Prop :=
  let x := E c e
  let y := epochQuotePaidNat x.quotePot x.totalBids x.virtBids
  dbByte d e EpochOff.settled = 1 ∧ (E d e).quotePaid = y ∧ A L d = 0 ∧
  R L d = R L c + (x.quotePot - y) ∧ P L d = P L c + y ∧
  bal c L.quoteVaultKey ≤ bal d L.quoteVaultKey

def D4 (L : RewardDbLayout) (c d : AccountDb) (e r : Pubkey) : Prop :=
  let x := E c e
  let b := amt c r
  let y := x.payout b
  magic d r = MAGIC_CLOSED ∧ (E d e).claimedBids = x.claimedBids + b ∧
  (E d e).claimedQuote = x.claimedQuote + y + dust x b ∧
  P L d + y + dust x b = P L c ∧ R L d = R L c + dust x b ∧
  bal d L.quoteVaultKey + y = bal c L.quoteVaultKey ∧
  bal c L.targetEscrowKey ≤ bal d L.targetEscrowKey

abbrev Rows := List (Pubkey × List Pubkey)

def cut (L : RewardDbLayout) (e : Pubkey) (b f : Rows) (p q : List Pubkey) : RewardDbLayout :=
  { L with settledEpochs := b ++ (e, p ++ q) :: f }

abbrev Split (L : RewardDbLayout) (e r : Pubkey) (b f : Rows) (p q : List Pubkey) : Prop :=
  L.settledEpochs = b ++ (e, p ++ r :: q) :: f

theorem burnInv {m v : UInt64 → UInt8} {i : CpiInvocation} {x y z : CpiAccountInfo}
    (spl : isSplTokenV1Inv m i) (len : i.dataLen = 9) (op : m i.dataPtr = 8)
    (infos : i.infos = [x, y, z]) (nd : memReadU32 m (x.dataPtr + 72) = 0)
    (ok : defaultCpiHandler m i = (0, v)) :
    memEq32 m y.ownerPtr i.progKeyPtr = true ∧ y.dataLen = 82 ∧ x.dataLen = 165 ∧
    v = settlementBurnMem m x y (memReadU64 m (i.dataPtr + 1)) := by
  obtain ⟨h0, h1, h2, h3⟩ := spl
  unfold defaultCpiHandler at ok
  simp [h0, h1, h2, h3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2,
    CPI.TOKEN_PROG_W3, op, len, infos, nd] at ok
  split at ok
  · cases ok
  rename_i good
  simp only [not_or, Bool.not_eq_false] at good
  split at ok
  · cases ok
  split at ok
  · cases ok
  exact ⟨good.1.1.1.1.1.1.2, Classical.byContradiction good.1.1.1.1.2,
    Classical.byContradiction good.1.1.1.1.1.2, (Prod.mk.inj ok).2.symm⟩

theorem no2022 {s : SvmState} {i : CpiInvocation} {v : UInt64 → UInt8}
    (id : readPubkey s i.progKeyPtr = splToken2022ProgId)
    (ok : defaultCpiHandler s.mem i = (0, v)) : False := by
  have h0 : memReadU64 s.mem i.progKeyPtr = CPI.TOKEN_2022_W0 := congrArg Pubkey.w0 id
  have h1 : memReadU64 s.mem (i.progKeyPtr + 8) = CPI.TOKEN_2022_W1 := congrArg Pubkey.w1 id
  have h2 : memReadU64 s.mem (i.progKeyPtr + 16) = CPI.TOKEN_2022_W2 := congrArg Pubkey.w2 id
  have h3 : memReadU64 s.mem (i.progKeyPtr + 24) = CPI.TOKEN_2022_W3 := congrArg Pubkey.w3 id
  unfold defaultCpiHandler at ok
  simp [h0, h1, h2, h3, CPI.TOKEN_2022_W0, CPI.TOKEN_2022_W1, CPI.TOKEN_2022_W2,
    CPI.TOKEN_2022_W3] at ok

theorem srcNeQuote {a k bidder : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    (h : CompleteRewardDbInv a L c) (us : a ∉ t.signers) (sig : bidder ∈ t.signers)
    (auth : dbPubkey c k 32 = bidder ∨ byteArrayReadU32 (dbData c k) 72 = 1) :
    k ≠ L.quoteVaultKey := by
  rintro rfl
  rcases auth with eq | eq
  · exact h.quote_authority_not_signer us (eq.symm ▸ sig)
  · rw [h.custody.quoteDelegate] at eq
    contradiction

theorem mintNeQuote {a k : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    (h : CompleteRewardDbInv a L c) (sz : (dbData c k).size = 82) :
    k ≠ L.quoteVaultKey := by
  rintro rfl
  have init := h.custody.quoteInitialized
  simp [dbByte, byteArrayRead, sz] at init

theorem charge {x : Epoch} (h : x.Inv) (l r : List Nat) (b : Nat)
    (s : x.unclaimed = l ++ b :: r) :
    (x.close b (l ++ r)).remaining + x.payout b + dust x b = x.remaining ∧
    (x.close b (l ++ r)).claimedQuote = x.claimedQuote + x.payout b + dust x b := by
  have bd := h.claim_bounds (show b ∈ x.unclaimed by simp [s])
  unfold dust Epoch.remaining Epoch.close
  dsimp
  unfold Epoch.remaining at *
  split
  · omega
  · omega

theorem bidSum {c d : AccountDb} {r : Pubkey} {xs : List Pubkey} (nd : xs.Nodup) (n : Nat)
    (frame : ∀ k ∈ xs, k ≠ r → amt d k = amt c k)
    (v : amt d r = (if r ∈ xs then amt c r else 0) + n) :
    ((if r ∈ xs then xs else r :: xs).map (amt d)).sum = (xs.map (amt c)).sum + n := by
  by_cases hr : r ∈ xs
  · obtain ⟨l, h, eq⟩ := List.append_of_mem hr
    rw [ite_eq_left hr] at v ⊢
    subst xs
    have ne : r ∉ l ++ h := by
      simp only [List.nodup_append, List.nodup_cons] at nd
      simp [nd]
      exact fun hr => nd.2.2 _ hr _ (List.mem_cons_self ..) rfl
    have same : ((l ++ h).map (amt d)) = ((l ++ h).map (amt c)) :=
      List.map_congr_left fun k hk => frame k
        (by
          simp only [List.mem_append, List.mem_cons] at hk ⊢
          rcases hk with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2))
        (by
          rintro rfl
          exact ne hk)
    have sum := congrArg List.sum same
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at sum ⊢
    omega
  · rw [ite_eq_right hr] at v ⊢
    have same : xs.map (amt d) = xs.map (amt c) :=
      List.map_congr_left fun k hk => frame k hk (by
        rintro rfl
        exact hr hk)
    rw [List.map_cons, List.sum_cons, same, v, Nat.zero_add, Nat.add_comm]

theorem zeroPay {x : Epoch} (h : x.Inv) (b : Nat) (mem : b ∈ x.unclaimed)
    (z : ¬ (0 < b ∧ 0 < x.totalBids)) : x.payout b = 0 := by
  have bound := (h.claim_bounds mem).1
  have hb : b = 0 := by omega
  simp [Epoch.payout, batchPayoutNat, hb]

theorem settleRow {x : Epoch} (b : x.claimedBids = 0) (q : x.claimedQuote = 0)
    (sum : x.unclaimed.sum = x.totalBids) :
    ({ x with quotePaid := epochQuotePaidNat x.quotePot x.totalBids x.virtBids } : Epoch).Inv := by
  cases x
  dsimp at *
  subst_vars
  exact epoch_settle_inv _ _ _

end Percolator.Verify.TypedRewardDbFrame

#print axioms Percolator.Verify.TypedRewardDbFrame.liftFrame
#print axioms Percolator.Verify.TypedRewardDbFrame.burnInv
#print axioms Percolator.Verify.TypedRewardDbFrame.charge
#print axioms Percolator.Verify.TypedRewardDbFrame.bidSum
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbFrame."
