import Percolator.Verify.TypedCoreMarketIdKernels

/-!
Account-data framing for initialized foreign accounts (`owner ∉ {progId, splToken, splToken2022}`,
non-empty, non-zero magic) and `Market.marketId` preservation on live markets across all
7 Vault Core LiveOps (`depositCollateral`, `withdrawCollateral`, `depositInsurance`,
`withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`).
-/
namespace Percolator.Verify.TypedCoreLiveFrameVault

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedToken2022Vault Percolator.Verify.TypedInsuranceSpecs

/-- Unified framing conclusion for a Core handler run: foreign initialized accounts retain
their `owner` and `data`, and every live market retains its `marketId`. -/
def CoreOpFrames (pid : Pubkey) (c c' : AccountDb) : Prop :=
  (∀ k a, c.accts k = some a → a.owner ≠ pid → a.owner ≠ splTokenProgId →
    a.owner ≠ splToken2022ProgId → 0 < a.data.size → byteArrayReadU32 a.data 0 ≠ 0 →
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
  (∀ k m1 m2, c.accts k = some m1 → c'.accts k = some m2 →
    isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
    byteArrayReadU64 m2.data MktOff.marketId.toNat =
      byteArrayReadU64 m1.data MktOff.marketId.toNat)

theorem mid_eq_of_data {m1 m2 : ChainAcct} (h : m2.data = m1.data) :
    byteArrayReadU64 m2.data MktOff.marketId.toNat =
      byteArrayReadU64 m1.data MktOff.marketId.toNat :=
  congrArg (fun d => byteArrayReadU64 d MktOff.marketId.toNat) h

theorem frames_of_dirty_owned {pid : Pubkey} {c c' : AccountDb} {D : Pubkey → Prop}
    (hFr : TypedSimpleWire.AccountFrame c c' D)
    (hOwn : ∀ k, D k → ∀ a, c.accts k = some a → a.owner = pid)
    (hMid : ∀ k, D k → ∀ m1 m2, c.accts k = some m1 → c'.accts k = some m2 →
      isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
      byteArrayReadU64 m2.data MktOff.marketId.toNat =
        byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    CoreOpFrames pid c c' := by
  refine ⟨fun k a ha ho _ _ _ _ => hFr.present k a (fun hd => ho (hOwn k hd a ha)) ha,
    fun k m1 m2 h1 h2 l1 l2 => ?_⟩
  by_cases hd : D k
  · exact hMid k hd m1 m2 h1 h2 l1 l2
  · obtain ⟨a', ha', -, hdata⟩ := hFr.present k m1 hd h1
    cases Option.some.inj (h2.symm.trans ha')
    exact mid_eq_of_data hdata

private theorem postGen_frames {α : Type} {codec : TypedStructCodec α}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : Slots c metas sg ix pid} {sz : UInt64} {mag : UInt32}
    {src dst mint : Fin 7} {amt : UInt64} {du : Dex → Dex} {au : α → α}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen codec b sz mag) (pg : PostGen codec b src dst mint amt du au hCpi post)
    (hMid1 : ∀ m1 m2, c.accts (b.key 1) = some m1 →
      (commitTx c metas sg post).accts (b.key 1) = some m2 →
      isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
      byteArrayReadU64 m2.data MktOff.marketId.toNat =
        byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  have keep (k : Pubkey) (a : ChainAcct) (ha : c.accts k = some a)
      (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hN22 : a.owner ≠ splToken2022ProgId)
      (hNSpl : a.owner ≠ splTokenProgId ∨ a.data.size ≠ 165) :
      ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
    by_cases hs : k = b.key src
    · subst hs
      rcases pg.tokProg with hTok | h22
      · have hEq : b.acct src = a := acctOrEmpty_eq_of_lookup ha
        exact hNSpl.elim (fun h => absurd (hEq ▸ (pg.spl hTok).srcOwner) h)
          (fun h => absurd (hEq ▸ (pg.spl hTok).srcSize) h)
      · exact (pg.tok22Keep h22 src (Or.inl rfl)
          (fun he => hN22 ((congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup ha)).symm.trans he))).1 a ha
    · by_cases hd : k = b.key dst
      · subst hd
        rcases pg.tokProg with hTok | h22
        · have hEq : b.acct dst = a := acctOrEmpty_eq_of_lookup ha
          exact hNSpl.elim (fun h => absurd (hEq ▸ (pg.spl hTok).dstOwner) h)
            (fun h => absurd (hEq ▸ (pg.spl hTok).dstSize) h)
        · exact (pg.tok22Keep h22 dst (Or.inr rfl)
            (fun he => hN22 ((congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup ha)).symm.trans he))).1 a ha
      · exact pg.others k a h0 h1 hs hd ha
  refine ⟨fun k a ha ho hNSpl hN22 _ _ => ?_, fun k m1 m2 h1 h2 l1 l2 => ?_⟩
  · have h0 : k ≠ b.key 0 := fun e => ho ((congrArg ChainAcct.owner
      (acctOrEmpty_eq_of_lookup (e ▸ ha))).symm.trans pre.dexOwner)
    have h1 : k ≠ b.key 1 := fun e => ho ((congrArg ChainAcct.owner
      (acctOrEmpty_eq_of_lookup (e ▸ ha))).symm.trans pre.stOwner)
    exact keep k a ha h0 h1 hN22 (Or.inl hNSpl)
  · by_cases e1 : k = b.key 1
    · subst e1
      exact hMid1 m1 m2 h1 h2 l1 l2
    · have h0 : k ≠ b.key 0 := fun e => by
        have hSz : m1.data.size = Dex.size.toNat :=
          (congrArg (fun x : ChainAcct => x.data.size)
            (acctOrEmpty_eq_of_lookup (e ▸ h1))).symm.trans pre.dexSize
        exact (by decide : Market.size.toNat ≠ Dex.size.toNat) (l1.2.1.symm.trans hSz)
      obtain ⟨a', ha', -, hdata⟩ := keep k m1 h1 h0 e1 (l1.1 ▸ hNe22) (Or.inr (l1.2.1 ▸ by decide))
      cases Option.some.inj (h2.symm.trans ha')
      exact mid_eq_of_data hdata

private theorem postGen_mkt_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : Slots c metas sg ix pid}
    {src dst mint : Fin 7} {amt : UInt64} {du : Dex → Dex} {mu : Market → Market}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (pg : PostGen (svm_codec Market) b src dst mint amt du mu hCpi post)
    (hMu : ∀ m, (mu m).marketId = m.marketId) :
    CoreOpFrames pid c (commitTx c metas sg post) :=
  postGen_frames hNe22 pre pg fun m1 m2 h1 h2 _ _ => by
    obtain ⟨a', ha', -, -, hR⟩ := pg.stateCommit
    have hEq2 : m2 = a' := Option.some.inj (h2.symm.trans ha')
    subst hEq2
    have hEq : b.acct 1 = m1 := acctOrEmpty_eq_of_lookup h1
    change Market.readBytes m2.data = mu (Market.readBytes (b.acct 1).data) at hR
    change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
    rw [hR, hEq, hMu]

private theorem postGen_pfl_frames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : Slots c metas sg ix pid}
    {src dst mint : Fin 7} {amt : UInt64} {du : Dex → Dex} {pu : PortfolioHeader → PortfolioHeader}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (pg : PostGen (svm_codec PortfolioHeader) b src dst mint amt du pu hCpi post) :
    CoreOpFrames pid c (commitTx c metas sg post) :=
  postGen_frames hNe22 pre pg fun m1 _ h1 _ l1 _ => by
    have hSz : m1.data.size = portfolioLayout.totalSize.toNat :=
      (congrArg (fun x : ChainAcct => x.data.size) (acctOrEmpty_eq_of_lookup h1)).symm.trans pre.stSize
    exact absurd (l1.2.1.symm.trans hSz) (by decide)

/-- All 7 Vault Core LiveOps satisfy `CoreOpFrames`. -/
theorem vaultOps_coreOpFrames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (op : LiveOp)
    (hScope : op ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance,
      .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hScope
  rcases hScope with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨b, -, -, -, -, pre, ⟨pg, -⟩, -⟩ := handleDepositCollateral_complete hB hPol hNe22 hRun
    exact postGen_pfl_frames hNe22 pre pg
  · obtain ⟨b, -, -, -, -, -, pre, ⟨pg, -⟩, -⟩ := handleWithdrawCollateral_complete hB hPol hNe22 hRun
    exact postGen_pfl_frames hNe22 pre pg
  · obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, ⟨pg, -⟩⟩ := handleClaimReward_complete hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleDepositBuffer_gen_noWrap hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl

#print axioms vaultOps_coreOpFrames

end Percolator.Verify.TypedCoreLiveFrameVault

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreLiveFrameVault."
