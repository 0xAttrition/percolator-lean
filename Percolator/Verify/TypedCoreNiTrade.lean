import Percolator.Verify.TypedCoreNoninterference
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedCoreExactRules

namespace Percolator.Verify.TypedCoreNiTrade

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference

/-- Account-local transport, including a possible increase of free capital. -/
theorem flat_nondelegated_of_readback
    {p d o k : Pubkey} {c post : AccountDb} {n : Nat} {a b : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (live : IsPflAcct p b)
    (dex : (pflOf b).dex = (pflOf a).dex)
    (owner : (pflOf b).owner = (pflOf a).owner)
    (flat : ∀ j : Fin 8, (legOf b j).active = 0 ∨ (legOf b j).side = SIDE_FLAT)
    (im : (pflOf b).totalIm = (pflOf a).totalIm)
    (lock : (pflOf b).totalLockedMm = (pflOf a).totalLockedMm)
    (ctx : (pflOf b).matcherCtx = (pflOf a).matcherCtx)
    (cap : (pflOf a).capital.toNat ≤ (pflOf b).capital.toNat) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  obtain ⟨old, hold, _, hd, ho, _, hi, hl, hc, hn⟩ := hFlat
  cases Option.some.inj (ha.symm.trans hold)
  exact ⟨b, hb, live, dex.trans hd, owner.trans ho, flat, im.trans hi,
    lock.trans hl, ctx.trans hc, Nat.le_trans hn cap⟩

/-- A lookup preserved by the transaction suffices for the whole protected predicate. -/
theorem flat_nondelegated_of_lookup
    {p d o k : Pubkey} {c post : AccountDb} {n : Nat}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (lookup : post.accts k = c.accts k) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  obtain ⟨a, ha, live, dex, owner, flat, im, lock, ctx, cap⟩ := hFlat
  exact ⟨a, lookup.trans ha, live, dex, owner, flat, im, lock, ctx, cap⟩

/-- Matching a signed portfolio owner would put the protected owner among the signers. -/
theorem signed_owner_excludes_protected
    {p d o k target authority : Pubkey} {c : AccountDb} {n : Nat}
    {signers : List Pubkey} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n) (hNoSign : o ∉ signers)
    (ha : c.accts target = some a) (owner : (pflOf a).owner = authority)
    (signed : authority ∈ signers) : target ≠ k := by
  obtain ⟨old, hold, _, _, ho, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact hNoSign ((ho.symm.trans owner) ▸ signed)

/-- An active non-flat target leg excludes the protected portfolio. -/
theorem active_leg_excludes_protected
    {p d o k target : Pubkey} {c : AccountDb} {n : Nat} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts target = some a) (j : Fin 8)
    (active : (legOf a j).active ≠ 0) (side : (legOf a j).side ≠ SIDE_FLAT) :
    target ≠ k := by
  obtain ⟨old, hold, _, _, _, flat, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact (flat j).elim active side

/-- A delegated LP cannot be the protected portfolio. -/
theorem matcher_context_excludes_protected
    {p d o k target : Pubkey} {c : AccountDb} {n : Nat} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts target = some a) (ctx : (pflOf a).matcherCtx ≠ Pubkey.zero) :
    target ≠ k := by
  obtain ⟨old, hold, _, _, _, _, _, _, zero, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact ctx zero

/-- The compiled matcher authorization checks exclude both trading portfolios. -/
theorem tradeWithMatcher_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∀ b : TxSlotBundle c metas signers ix w.progId 6,
      b.key 1 ≠ pflKey ∧ b.key 3 ≠ pflKey := by
  exact matcher_excludes_protected hFlat hNoSign hB hCpi hRun

open Core.TradeAndLiqOps Core.Kernels Core.Kernels.Specs
open TypedTradeWire1 TypedTradeWire3 TypedKernelInvPfl
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs

/-- Owner and data transport suffices, even when lamports change. -/
theorem flat_nondelegated_of_account_data
    {p d o k : Pubkey} {c post : AccountDb} {n : Nat} {a b : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (owner : b.owner = a.owner) (data : b.data = a.data) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  obtain ⟨old, hold, live, dex, own, flat, im, lock, ctx, cap⟩ := hFlat
  cases Option.some.inj (ha.symm.trans hold)
  have hdr : pflOf b = pflOf a := congrArg PortfolioHeader.readBytes data
  have legs (j : Nat) : legOf b j = legOf a j :=
    congrArg (fun bytes => portfolioLayout.readSlotBytes bytes j) data
  refine ⟨b, hb, ⟨owner.trans live.1, (congrArg ByteArray.size data).trans live.2.1,
    (congrArg PortfolioHeader.magic hdr).trans live.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdr.trans rfl ▸ dex
  · exact hdr ▸ own
  · intro j
    simpa only [legs] using flat j
  · exact hdr ▸ im
  · exact hdr ▸ lock
  · exact hdr ▸ ctx
  · exact hdr ▸ cap

/-- Checked record sizes distinguish DEX and market slots from the protected portfolio. -/
theorem size_excludes_protected
    {p d o k target : Pubkey} {c : AccountDb} {n size : Nat} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts target = some a) (sz : a.data.size = size)
    (ne : size ≠ portfolioLayout.totalSize.toNat) : target ≠ k := by
  obtain ⟨old, hold, live, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact ne (sz.symm.trans live.2.1)

/-- A frame on keys other than the protected portfolio transports its local predicate. -/
theorem flat_nondelegated_of_frame
    {p d o k : Pubkey} {c post : AccountDb} {n : Nat} {dirty : Pubkey → Prop}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (frame : AccountFrame c post dirty) (clean : ¬ dirty k) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  have original := hFlat
  obtain ⟨a, ha, _⟩ := hFlat
  obtain ⟨b, hb, own, data, _⟩ := frame.present k a clean ha
  exact flat_nondelegated_of_account_data original ha hb own data

/-- The serialized owner check and signer flag exclude a checked portfolio slot. -/
theorem signed_slot_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap n : Nat}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (b : TxSlotBundle c metas signers ix w.progId n)
    {i authority : Fin n} (portfolio : Owned b i PflOff.size MAGIC_PORTFOLIO)
    (nd : b.nonDup authority = true)
    (owner : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).owner =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr authority.val)))
    (signed : b.sPre.readU8 (b.slotPtr authority.val + ABI.accIsSignerOffset) ≠ 0) :
    b.key i ≠ pflKey := by
  have hdr := PortfolioHeader.readBytes_eq_read_pre b portfolio.nd
    (Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) portfolio.fits)
  exact signed_owner_excludes_protected hFlat hNoSign portfolio.old
    ((congrArg PortfolioHeader.owner hdr).trans (owner.trans (b.lift_read_keyPtr nd)))
    ((b.slot_info nd).2.2.2.2.2.2.2.1.mp signed)

theorem trade_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ len : 6 ≤ metas.length,
      (fullBundle hB w.progId).key ⟨2, by omega⟩ ≠ pflKey ∧
      (fullBundle hB w.progId).key ⟨4, by omega⟩ ≠ pflKey := by
  obtain ⟨_, _, _, _, left, right, _⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, idx, hidx, _, rfl, ndx, _⟩ :=
    resolveDup_txAccSpecs_ok (s := b.sPreCpi hCpi) (progId := w.progId)
      (k := 5) (prev := 3) hB rfl (by omega) (by omega) dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have nd3 := canonical ⟨3, by omega⟩ hreq_3
  have ndIdx : b.nonDup ⟨idx, hidx⟩ = true := by
    change !((txAccSpecs c metas signers)[idx]'_).isDup = true
    rw [ndx]
    rfl
  rw [dmp_hdr_mem (b.sPreCpi_mem hCpi), dmp_rp_mem (b.sPreCpi_mem hCpi)] at hkey_3 hkey_4
  rw [b.sPreCpi_readU8] at hrequireSigner hrequireSigner_1
  refine ⟨len, ?_, ?_⟩
  · exact signed_slot_excludes_protected hFlat hNoSign b left nd3 hkey_3 hrequireSigner
  · exact signed_slot_excludes_protected hFlat hNoSign b right ndIdx hkey_4 hrequireSigner_1

theorem trade_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  obtain ⟨len, _, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  obtain ⟨_, nl, nr⟩ := trade_excludes_protected hFlat hNoSign hB hRun
  have mem := (body.frame.to_memStackOr (Nat.le_refl _)).weaken fun x hx =>
    dataSlots_wall dex market left right x hx
  let dirty (key : Pubkey) := key = b.key ⟨0, by omega⟩ ∨ key = b.key ⟨1, by omega⟩ ∨
    key = b.key ⟨2, by omega⟩ ∨ key = b.key ⟨4, by omega⟩
  have avoid : SlotsAvoid c metas signers dirty (b.inDirtyDataSlots [0, 1, 2, 4]) := by
    apply SlotsAvoid.of_dirtyDataSlots
    intro i hi
    obtain h | h | h | h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by simpa using hi
    · exact .inl (congrArg b.key (Fin.ext h))
    · exact .inr (.inl (congrArg b.key (Fin.ext h)))
    · exact .inr (.inr (.inl (congrArg b.key (Fin.ext h))))
    · exact .inr (.inr (.inr (congrArg b.key (Fin.ext h))))
  apply flat_nondelegated_of_frame hFlat (accountFrame_of_avoid hB rfl mem avoid)
  intro hit
  rcases hit with h | h | h | h
  · exact size_excludes_protected hFlat dex.old dex.is.2.1 (by decide) h.symm
  · exact size_excludes_protected hFlat market.old market.is.2.1 (by decide) h.symm
  · exact nl h.symm
  · exact nr h.symm

theorem clearDeadLeg_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.clearDeadLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  obtain ⟨u, idx, hi, active, side, cert⟩ := handleClearDeadLeg_core_spec w hB hRun
  have read := chain_leg_eq_read u.pf.vp u.agP hi
  rw [UInt64.ofNat_toNat] at read
  have np := active_leg_excludes_protected hFlat u.hP ⟨idx.toNat, hi⟩
    (by rwa [read]) (by rwa [read])
  have mem := cert.1.weaken fun _ => dmp_foot_dirty u
  let dirty (key : Pubkey) := key = u.b.key 0 ∨ key = u.b.key 1 ∨ key = u.b.key 2
  have avoid : SlotsAvoid c metas signers dirty (u.b.inDirtyDataSlots [0, 1, 2]) := by
    apply SlotsAvoid.of_dirtyDataSlots
    intro i hi
    obtain h | h | h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by simpa using hi
    · exact .inl (congrArg u.b.key (Fin.ext h))
    · exact .inr (.inl (congrArg u.b.key (Fin.ext h)))
    · exact .inr (.inr (congrArg u.b.key (Fin.ext h)))
  apply flat_nondelegated_of_frame hFlat (accountFrame_of_avoid hB rfl mem avoid)
  intro hit
  rcases hit with h | h | h
  · exact size_excludes_protected hFlat u.hD u.szD (by decide) h.symm
  · exact size_excludes_protected hFlat u.hM u.szM (by decide) h.symm
  · exact np h.symm

open TypedTradeWire2 TypedLiqMode1 TypedLiqPhases TypedLiqId TypedLiqEnv4

private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The liquidation fee needs only CPI policy for its memory frame and stack room. -/
private theorem fee_frame {w : TypedWorld} {c metas signers ix ownerKey pflKey minCap}
    {b : TxSlotBundle c metas signers ix w.progId 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    ∃ ds : List Nat,
      (∀ j, j ∈ ds → j = 3 ∨ j = 5) ∧
      (∀ {sPost : SvmState} {ex : List Nat}, MemStackOr sFee sPost (DirtyData b ex) →
        (∀ j ∈ ex, j < 3 ∨ j = 7) →
        (∀ j (hj : j < metas.length), j ∈ ds → (metas[j]'hj).key ≠ pflKey) ∨
        (∀ a, c.accts pflKey = some a → ∃ a', (commitTx c metas signers sPost).accts pflKey = some a' ∧
          a'.owner = a.owner ∧ a'.data = a.data)) ∧
      MemStackOr (b.sPreCpi hCpi) sFee
        (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat) ∧
      StackRoom sFee 456 := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, runtime, hspD, hCPI⟩
  · exact ⟨[], nofun, fun _ _ => Or.inl nofun,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), room.mono (by omega)⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨tok, hOwn5, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have caller : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [caller, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
    rcases tok with tok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨post, cpiFrame, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨_, _, _, _, lenSrc, lenDst, _⟩ := post.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      refine ⟨[5, 3], fun j h => (by simpa using h : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)),
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩⟩
      intro _ _ _ _
      refine Or.inl fun j hj mem eq => ?_
      obtain ⟨old, hold, live, _⟩ := hFlat
      rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
      · have e5 := z5
        change (c.acctOrEmpty (metas[5]'_).key).data.size = 165 at e5
        rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hold] at e5
        exact (by decide : 165 ≠ portfolioLayout.totalSize.toNat) (e5.symm.trans live.2.1)
      · have e3 := z3
        change (c.acctOrEmpty (metas[3]'_).key).data.size = 165 at e3
        rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hold] at e3
        exact (by decide : 165 ≠ portfolioLayout.totalSize.toNat) (e3.symm.trans live.2.1)
    · obtain ⟨hstk, _, _, hFr, hKeep, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller (runtime.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      refine ⟨[5, 3], fun j h => (by simpa using h : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)),
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
            Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
              (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩⟩
      intro sPost ex tail slots
      by_cases k3 : b.key 3 = pflKey
      · refine Or.inr fun a ha => ?_
        have clEx : (3 : Nat) ∉ ex := fun h => by
          have := slots 3 h
          omega
        have cl012 : (3 : Nat) ∉ ([0, 1, 2] : List Nat) := by decide
        have fit3 := Nat.le_refl (88 + (b.acct 3).data.size)
        have hNot22 : accOwner sD (b.slotPtr 3) ≠ splToken2022ProgId := by
          obtain ⟨old, hold, live, _⟩ := hFlat
          have eq3 : b.acct 3 = old := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hold)
          change accOwner sD (b.slotPtr (3 : Fin 7).val) ≠ splToken2022ProgId
          rw [(hdr 3).2.1, eq3, live.1]
          exact w.hProgNe2022
        refine k3 ▸ (TypedVaultWire.commit_slot_unchanged_of_mem b (hnd 3) fun x hx => ?_).1 a (k3.symm ▸ ha)
        have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd 3) hx
        have hPostFee := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
          (Nat.lt_of_lt_of_le (3 : Fin 7).isLt b.hLen) (b.hNonDup 3 (hnd 3)) nofun (Or.inl clEx) fit3 hSub
        have hDPre := mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
          (Nat.lt_of_lt_of_le (3 : Fin 7).isLt b.hLen) (b.hNonDup 3 (hnd 3)) nofun (Or.inl cl012) fit3 hSub
        exact hPostFee.trans ((hKeep 3 hNot22 x hx).trans hDPre)
      · refine Or.inl fun j hj mem eq => ?_
        have hj53 : j = 5 ∨ j = 3 := by simpa using mem
        rcases hj53 with rfl | rfl
        · obtain ⟨old, hold, live, _⟩ := hFlat
          have eq5 : b.acct 5 = old := (congrArg c.acctOrEmpty eq).trans (acctOrEmpty_eq_of_lookup hold)
          exact w.hProgNe2022 (live.1.symm.trans (eq5 ▸ hOwn5.trans hTok22))
        · exact k3 eq

/-- Liquidation checks a non-flat active victim before running settlement. -/
theorem liquidate_victim_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (b : TxSlotBundle c metas signers ix w.progId 7)
    (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hp : c.accts (b.key 2) = some P.oP)
    (agree : DataAgrees b.sPre (b.dataPtr 2) P.oP)
    {slice : LeanSVM.ByteSlice}
    (unpack : LiquidateBaseAccs.unpack ACC_MEM_LO (b.sPreCpi hCpi) =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3,
        b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, slice, b.progIdPtr) (b.sPreCpi hCpi))
    (run : handleLiquidate ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost) : b.key 2 ≠ pflKey := by
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, tok, mint, vault, prog, data, pid, mode, side, n, qty, raw,
    idx, cur, mid, shortfall, ctx, sIn, sSettle, sD4, sFresh, head, _, _⟩ :=
    TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee room
      (fun _ _ _ _ _ _ _ _ _ parsed _ => by
        cases unpack.symm.trans parsed
        exact pf) run
  obtain ⟨settled, _, _, _, _, _, _, _, hi, nonflat, _⟩ := head
  obtain ⟨parsed, _, clock, _, found, hSide, _⟩ := settled
  cases unpack.symm.trans parsed
  obtain ⟨mem, _, _⟩ := getClockSlot_stk (room.mono (by omega)) clock
  have sideEq := ((rawLoadU8_ok_iff ..).mp hSide).1
  have act := o10_first (findLegLoop_spec _ _ _ _ _ _ found).2 hi
  have read := chain_leg_eq_read pf.vp agree hi
  rw [UInt64.ofNat_toNat] at read
  have same := Leg.read_eq_of_memStackOr (pf.leg hi).vl mem (fun _ _ h => h)
  apply active_leg_excludes_protected hFlat hp ⟨idx.toNat, hi⟩
  · rw [read]
    intro zero
    apply act
    change (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).active = 0
    rw [same]
    exact zero
  · rw [read]
    intro flat
    apply nonflat
    rw [sideEq]
    change (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).side = SIDE_FLAT
    rw [same]
    exact flat

theorem liquidate_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have victimNe := liquidate_victim_excludes_protected hFlat b accounts pf
    accounts.hP accounts.agP hU hRun
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, _⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, feeSlots, feePfl, feeFoot, feeRoom⟩ := fee_frame hFlat accounts pf hnd hPol hi room cert
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  have hL := b.hLen
  have nd (j : Nat) (hj : j < 7) : NdSlot c metas signers j (by omega) :=
    b.hNonDup ⟨j, hj⟩ (hnd ⟨j, hj⟩)
  have feeHdr {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj)
      (clean : j ∉ dsS) : AccMemUnchanged b.sPre sFee (b.slotPtr j) 88 := fun _ hx =>
    (mem_clean feeFoot hj ndj clean (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  suffices tail : ∃ ex : List Nat, MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)) ∧
      (∀ j ∈ ex, j < 3 ∨ j = 7) ∧
      (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ pflKey) by
    obtain ⟨ex, tail, ex7, cleanEx⟩ := tail
    rcases feePfl tail (fun j h => (List.mem_append.mp h).elim (fun h => .inl (lt3 h)) (ex7 j)) with
      cleanFee | hKeepPfl
    · let dirty (key : Pubkey) :=
        ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = key
      have avoid : SlotsAvoid c metas signers dirty
          (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨
            x.toNat < ACC_MEM_LO.toNat) :=
        fun j hj ndj clean x hx => slot_avoid b hj ndj
          (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
          (inSlotHeaderOrData_sub_inSlotFull
            (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
          (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
      have frame := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) hB rfl
        ((feeFoot.trans tail).weaken fun _ h => h.elim
          (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, nd, hit⟩ =>
            ⟨j, hj, List.mem_append_left _ mem, nd, hit⟩)) (Or.inl ∘ Or.inl)) avoid
      apply flat_nondelegated_of_frame hFlat frame
      rintro ⟨j, hj, mem, eq⟩
      rcases List.mem_append.mp mem with small | feeSlot
      · rcases List.mem_append.mp small with small | extra
        · obtain h | h | h : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
          · subst j
            exact size_excludes_protected hFlat accounts.hD accounts.szD (by decide) eq
          · subst j
            exact size_excludes_protected hFlat accounts.hM accounts.szM (by decide) eq
          · subst j
            exact victimNe eq
        · exact cleanEx j hj extra eq
      · exact cleanFee j hj feeSlot eq
    · obtain ⟨a, ha, fields⟩ := hFlat
      obtain ⟨a', ha', ho, hd⟩ := hKeepPfl a ha
      refine ⟨a', ha', ?_⟩
      simpa only [IsPflAcct, pflOf, legOf, ho, hd] using fields
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, hlo, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have agree6 (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) :
        sFee.mem x = (b.sPreCpi hCpi).mem x := by
      have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
      have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
          x.toNat < (b.slotPtr 6).toNat := by
        obtain ⟨j, mem, ndj, _, stop⟩ := hit
        have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem))
          (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
        have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
        change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
        omega
      exact feeFoot x (not_or.mpr ⟨Nat.not_lt_of_ge
        (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) above),
        not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
          (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
            (b.inDirtyDataSlots_sub_inDirtySlots
              ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
          (below fun j hj => by
            rcases feeSlots j hj with h | h
            · omega
            · omega)), Nat.not_lt_of_ge above⟩⟩)
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr (by omega) (nd 0 (by decide))
        fun h => absurd (feeSlots 0 h) (by decide))).1 hN hn9 pf
      (size_le accounts.hD accounts.szD) (size_le accounts.hM accounts.szM)
      (size_le accounts.hP accounts.szP) hlq hG
    obtain ⟨oQ, eQ, typed, hdrQ, _⟩ := ts.account
    have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId hCpi hB
    have h9 : 9 ≤ metas.length := by
      have bound := UInt64.le_iff_toNat_le.mp hn9
      have count := ((rawLoadU64_ok_iff ..).mp hN).1.trans hv.numAccsEq
      rw [count, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, txAccSpecs_length] at bound
      exact bound
    have mem : MemStackOr (b.sPreCpi hCpi) sFee (fun x => x.toNat < (b.slotPtr 6).toNat) :=
      fun x hx => agree6 x (Nat.le_of_not_lt (hx ∘ Or.inr))
    have cursor (i : Nat) (hi : i < metas.length) (after : 6 ≤ i) :=
      MemStackOr.validInput_cursor_readback hv mem (idx := i) (txAccSpecs_length .. ▸ hi)
        fun x hx hw => absurd hw
          (Nat.not_lt.mpr (Nat.le_trans (slotPtr_mono b after (Nat.le_of_lt hi)) hx.1))
    cases hlo.symm.trans (cursor 7 (by omega) (by decide)).1
    obtain ⟨_, ndOwner, signed, _, _, _, _, own⟩ := hG
    have nd8 := (cursor 8 (by omega) (by decide)).2.2.2.1.mp
      ((requireNonDup_ok_iff ..).mp ndOwner).1
    let all := fullBundle hB w.progId
    have canonical : all.nonDup ⟨8, by omega⟩ = true := by
      change !((txAccSpecs c metas signers)[8]'_).isDup = true
      rw [nd8]
      rfl
    have header : AccMemUnchanged all.sPre sFee (all.slotPtr 8) 88 :=
      fun x hx => (agree6 x
        (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 8) (by omega)) hx.1)).symm
    have info := all.slot_hdr_info_of_unchanged canonical header
    have valid8 : SpanValid (all.slotPtr 8) 88 := by
      have lo := (all.slot_info canonical).1
      have hi := (all.slot_info canonical).2.1
      change (all.slotPtr 8).toNat + 88 + (all.acct ⟨8, by omega⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hi
      exact ⟨Nat.le_trans (by decide) lo, by
        change (all.slotPtr 8).toNat + 88 < 2 ^ 64
        omega⟩
    have signerEq := header.readU8 valid8 (off := ABI.accIsSignerOffset) (by decide)
    have signedKey : all.key ⟨8, by omega⟩ ∈ signers :=
      (all.slot_info canonical).2.2.2.2.2.2.2.1.mp
        (fun hz => ((requireSigner_ok_iff ..).mp signed).1 (signerEq.symm.trans hz))
    have ownKey := (PortfolioHeader.require_owner_ok_iff ..).mp own
    have excluded := signed_owner_excludes_protected hFlat hNoSign eQ
      ((congrArg PortfolioHeader.owner hdrQ).trans (ownKey.1.trans info.1)) signedKey
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame feeRoom rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, mem, nd, span⟩ := dirty_lift (pflFoot_inDirty b hnd accounts hit)
      exact ⟨j, hj, List.mem_append_left [7] mem, nd, span⟩
    have sizeQ : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typed.2.1)
    refine ⟨[7], out.2.2.2.weaken (fun x hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical sizeQ)), fun j hj => .inr (List.mem_singleton.mp hj), ?_⟩
    · intro j hj mem
      obtain rfl := List.mem_singleton.mp mem
      exact excluded
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨_, _, mem, _, _⟩ := mode0_id_frame_gsum pf hi side _ curSlot
      (feeRoom.mono (by omega)) hTail
    exact ⟨[], mem.weaken (fun x h => dirty_lift (pflFoot_inDirty b hnd accounts h)), nofun, nofun⟩

theorem tradeWithMatcher_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  have excluded := tradeWithMatcher_excludes_protected hFlat hNoSign hB hRun
  obtain ⟨_, _, _, _, _, _, _, count, _, _, _, _, _, _, _, _, frame⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  have b : TxSlotBundle c metas signers ix w.progId 6 :=
    mkCanonBundle hB (by omega)
  obtain ⟨nl, nr⟩ := excluded b
  apply flat_nondelegated_of_frame hFlat frame
  intro hit
  rcases hit with h | h | ⟨a, ha, nonPfl⟩
  · exact nl h.symm
  · exact nr h.symm
  · obtain ⟨old, hold, live, _⟩ := hFlat
    cases Option.some.inj (ha.symm.trans hold)
    exact nonPfl live

end Percolator.Verify.TypedCoreNiTrade

#audit_namespace "Percolator.Verify.TypedCoreNiTrade."
