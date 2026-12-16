module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.AddIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogStrictBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NLeMHantiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]



open Classical in
def artinLSeriesLocalResolutionData_11 (E : LocalResolutionData L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : PrimesResLargeErrData L :=
  fun τ j k => if (τ, j) = V then 0 else E.logToNNReal σ r τ j k

open Classical in
def logInProof_110 (E : LocalResolutionData L) (F : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : MvPolynomialSubringCondition L :=
  fun τ j => if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ (τ, j) ≠ V then F else 0

theorem logIdentity_65 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomialSubringCondition L} {n m F : ℕ} {Λ : ℝ}
    {q : ℕ} [NeZero q] {a : ι} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hI : E.NLeMDepthLeDisjointNLeMData f n m F Λ) (hfaImpl : f a τ i ≠ 0)
    (hq : IntegralIdentityLogCondition E.w E.sc m q) :
    E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F) =
        E.coneAckMembershipNe (E.toNNRealInProof_13 (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F (E.logInProof_8 (τ, i))) +
          E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F (E.logInProof_8 (τ, i))) ∧
      E.MatrixPosCardBitsData m (E.coneAckMembershipNe (E.toNNRealInProof_13 (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F (E.logInProof_8 (τ, i)))) q ∧
      E.MatrixPosCardBitsData m (E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F (E.logInProof_8 (τ, i)))) q ∧
      E.MatrixPosCardBitsData m (E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F)) q ∧
      E.MatrixPosCardBitsData m (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f a τ i))) q ∧
      (∀ τ' j μ, E.coneAckMembershipNe (E.toNNRealInProof_13 (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F (E.logInProof_8 (τ, i))) τ' j μ ≤
        E.idealInclusion (artinLSeriesLocalResolutionData (E.logInProof_8 (τ, i)).1 (E.logInProof_8 (τ, i)).2 F) τ' j μ) ∧
      (∀ τ' j μ, E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F (E.logInProof_8 (τ, i))) τ' j μ ≤
        E.idealInclusion (logInProof_110 E F (E.logInProof_8 (τ, i))) τ' j μ) ∧
      (∀ τ' j, artinLSeriesLocalResolutionData (E.logInProof_8 (τ, i)).1 (E.logInProof_8 (τ, i)).2 F τ' j ≤ m) ∧
      (∀ τ' j, logInProof_110 E F (E.logInProof_8 (τ, i)) τ' j ≤ m) ∧
      E.LogCondition_4 (artinLSeriesLocalResolutionData (E.logInProof_8 (τ, i)).1 (E.logInProof_8 (τ, i)).2 F) (logInProof_110 E F (E.logInProof_8 (τ, i))) ∧
      ((E.disjointUnionImpl (artinLSeriesLocalResolutionData (E.logInProof_8 (τ, i)).1 (E.logInProof_8 (τ, i)).2 F) +
          E.disjointUnionImpl (logInProof_110 E F (E.logInProof_8 (τ, i))) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧
      (∀ W, E.univRange (artinLSeriesLocalResolutionData (E.logInProof_8 (τ, i)).1 (E.logInProof_8 (τ, i)).2 F) W ≤ F) ∧
      (∀ W, E.univRange (logInProof_110 E F (E.logInProof_8 (τ, i))) W ≤ F) := by
  classical
  set V := E.logInProof_8 (τ, i) with hVdef
  set σ := E.localStarCondition (artinLSeriesLocalResolutionData_3 f) with hRoots_5
  have hILeK : i < E.intermediateFieldAlgebraicClosure := by have := hI.hAddStrictBound a τ i hfaImpl; omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hILeK⟩
  have hmemT : ∀ {τ' : L ≃ₐ[ℚ] L} {j : ℕ}, j < E.intermediateFieldAlgebraicClosure → E.logInProof_8 (τ', j) = (τ', j) → (τ', j) ∈ E.kernelInProof := by
    intro τ' j hj ht
    unfold LocalResolutionData.kernelInProof
    exact Finset.mem_image.2 ⟨(τ', j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, ht⟩
  have hVV : E.logInProof_8 V = V := DvdNotUnitWellFoundedDvdNotUnitTheory.logIdentity_52 E (τ, i)
  have hV2 : V.2 < E.intermediateFieldAlgebraicClosure := DvdNotUnitWellFoundedDvdNotUnitTheory.logStrictBound_9 E (x := (τ, i)) hILeK
  have hMulEqSubMem : ∀ W ∈ E.kernelInProof, ∀ k, σ W k ≤ E.A := fun W hW k => (E.mulBoundInProof_46 hI hW k).trans hI.hMulBound_17
  have hanti : ∀ W ∈ E.kernelInProof, Antitone (σ W) := fun W hW => (E.antitoneBound (artinLSeriesLocalResolutionData_3 f) hW).1
  have monicInProof_34 : F ≤ m := hI.hFLeM
  have hm1 : 1 ≤ m := hI.nBound.trans hI.n_le_m
  have univInvFun : ∀ τ' j k, E.logToNNReal σ F τ' j k ≤ 1 := by
    intro τ' j k
    simp only [LocalResolutionData.logToNNReal]
    split_ifs with hc
    · have h1 : σ (τ', j) k / (E.A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (hMulEqSubMem _ (hmemT hc.1 hc.2.1) k) E.A.coe_nonneg
      exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
    · exact zero_le_one
  have hAddEqBy_118 : ∀ τ' j k, E.logToNNReal σ F τ' j (k + 1) ≤ E.logToNNReal σ F τ' j k := by
    intro τ' j k
    simp only [LocalResolutionData.logToNNReal]
    by_cases hc : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ', j) = (τ', j) ∧ k + 1 < F
    · have hc' : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ', j) = (τ', j) ∧ k < F := ⟨hc.1, hc.2.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (hanti _ (hmemT hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  have hNLeM_4 : ∀ τ' j k, F ≤ k → E.logToNNReal σ F τ' j k = 0 := by
    intro τ' j k hk
    simp only [LocalResolutionData.logToNNReal]
    rw [if_neg]
    rintro ⟨-, -, h⟩
    omega
  have hNLeM_2 : ∀ τ' j k, m ≤ k → E.logToNNReal σ F τ' j k = 0 := fun τ' j k hk => hNLeM_4 τ' j k (monicInProof_34.trans hk)
  have hT : ∀ τ' j k, E.toNNRealInProof_13 (σ V) F V τ' j k = if (τ', j) = V then E.logToNNReal σ F τ' j k else 0 := by
    intro τ' j k
    by_cases h : (τ', j) = V
    · have hj : j = V.2 := by rw [← h]
      have hJLeK : j < E.intermediateFieldAlgebraicClosure := hj ▸ hV2
      rw [if_pos h]
      simp [LocalResolutionData.toNNRealInProof_13,   LocalResolutionData.logToNNReal, h, hVV, hJLeK]
    · rw [if_neg h]
      simp [LocalResolutionData.toNNRealInProof_13, h]
  have hR : ∀ τ' j k, artinLSeriesLocalResolutionData_11 E σ F V τ' j k = if (τ', j) = V then 0 else E.logToNNReal σ F τ' j k :=
    fun _ _ _ => rfl
  have hsplit : E.coneAckMembershipNe (E.logToNNReal σ F) = E.coneAckMembershipNe (E.toNNRealInProof_13 (σ V) F V) + E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E σ F V) := by
    funext τ' k μ
    simp only [LocalResolutionData.coneAckMembershipNe, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, hR, ← add_mul]
    congr 1
    split_ifs <;> simp
  have hToNNRealEqBy_7 : ∀ τ' j k, E.toNNRealInProof_13 (σ V) F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hT]; split_ifs
    · exact univInvFun _ _ _
    · exact zero_le_one
  have hToNNRealEqBy_6 : ∀ τ' j k, E.toNNRealInProof_13 (σ V) F V τ' j (k + 1) ≤ E.toNNRealInProof_13 (σ V) F V τ' j k := by
    intro τ' j k; rw [hT, hT]; split_ifs
    · exact hAddEqBy_118 _ _ _
    · exact le_rfl
  have hToNNRealIdentity_11 : ∀ τ' j k, m ≤ k → E.toNNRealInProof_13 (σ V) F V τ' j k = 0 := by
    intro τ' j k hk; rw [hT]; split_ifs
    · exact hNLeM_2 _ _ _ hk
    · rfl
  have hByIdentity_461 : ∀ τ' j k, artinLSeriesLocalResolutionData_11 E σ F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hR]; split_ifs
    · exact zero_le_one
    · exact univInvFun _ _ _
  have hAddEqBy_109 : ∀ τ' j k, artinLSeriesLocalResolutionData_11 E σ F V τ' j (k + 1) ≤ artinLSeriesLocalResolutionData_11 E σ F V τ' j k := by
    intro τ' j k; rw [hR, hR]; split_ifs
    · exact le_rfl
    · exact hAddEqBy_118 _ _ _
  have hNLeM_3 : ∀ τ' j k, m ≤ k → artinLSeriesLocalResolutionData_11 E σ F V τ' j k = 0 := by
    intro τ' j k hk; rw [hR]; split_ifs
    · rfl
    · exact hNLeM_2 _ _ _ hk
  have hFV : E.MatrixPosCardBitsData m (E.coneAckMembershipNe (E.toNNRealInProof_13 (σ V) F V)) q :=
    ⟨hm1, hI.natAbsLeSubgroup, hI.realInProof_10, DvdNotUnitWellFoundedDvdNotUnitTheory.subringInProof_53 E hToNNRealEqBy_7 hToNNRealEqBy_6 hToNNRealIdentity_11, hq⟩
  have hSubMemIdeal : E.MatrixPosCardBitsData m (E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E σ F V)) q :=
    ⟨hm1, hI.natAbsLeSubgroup, hI.realInProof_10, DvdNotUnitWellFoundedDvdNotUnitTheory.subringInProof_53 E hByIdentity_461 hAddEqBy_109 hNLeM_3, hq⟩
  have analyticAtInProof_74 : E.MatrixPosCardBitsData m (E.coneAckMembershipNe (E.logToNNReal σ F)) q :=
    ⟨hm1, hI.natAbsLeSubgroup, hI.realInProof_10, DvdNotUnitWellFoundedDvdNotUnitTheory.subringInProof_53 E univInvFun hAddEqBy_118 hNLeM_2, hq⟩
  have hContinuousIdentity : E.MatrixPosCardBitsData m (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f a τ i))) q := by
    refine E.idealInclusion_3 _ (fun τ' j => ?_) hm1 hI.natAbsLeSubgroup hI.realInProof_10 hq
    unfold artinLSeriesLocalResolutionData
    split_ifs
    · exact (hI.depth_le a τ i).trans hI.n_le_m
    · exact Nat.zero_le _
  have hIdealInclusionEqBy_2 : ∀ τ' j μ, E.coneAckMembershipNe (E.toNNRealInProof_13 (σ V) F V) τ' j μ ≤ E.idealInclusion (artinLSeriesLocalResolutionData V.1 V.2 F) τ' j μ := by
    refine DvdNotUnitWellFoundedDvdNotUnitTheory.idealInclusionBound_3 E hToNNRealEqBy_7 (fun τ' j k hk => ?_)
    rw [hT]
    split_ifs with h
    · have h1 : τ' = V.1 := by rw [← h]
      have h2 : j = V.2 := by rw [← h]
      simp only [artinLSeriesLocalResolutionData, h1, h2, and_self, if_true] at hk
      exact hNLeM_4 _ _ _ (not_lt.1 hk)
    · rfl
  have hPrimeFactorsIdentity_2 : ∀ τ' j μ, E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E σ F V) τ' j μ ≤ E.idealInclusion (logInProof_110 E F V) τ' j μ := by
    refine DvdNotUnitWellFoundedDvdNotUnitTheory.idealInclusionBound_3 E hByIdentity_461 (fun τ' j k hk => ?_)
    rw [hR]
    split_ifs with h
    · rfl
    · by_cases hc : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ', j) = (τ', j)
      · have hg : logInProof_110 E F V τ' j = F := by
          simp only [logInProof_110]
          rw [if_pos ⟨hc.1, hc.2, h⟩]
        rw [hg] at hk
        exact hNLeM_4 _ _ _ (not_lt.1 hk)
      · simp only [LocalResolutionData.logToNNReal]
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hc ⟨h1, h2⟩
  have hCombEqSubMem : ∀ τ' j, artinLSeriesLocalResolutionData V.1 V.2 F τ' j ≤ m := by
    intro τ' j; unfold artinLSeriesLocalResolutionData; split_ifs
    · exact monicInProof_34
    · exact Nat.zero_le _
  have hdR : ∀ τ' j, logInProof_110 E F V τ' j ≤ m := by
    intro τ' j; unfold logInProof_110; split_ifs
    · exact monicInProof_34
    · exact Nat.zero_le _
  have hap : E.LogCondition_4 (artinLSeriesLocalResolutionData V.1 V.2 F) (logInProof_110 E F V) := by
    intro x y _ _ hfx hgy
    have hxV : x = V := by
      unfold artinLSeriesLocalResolutionData at hfx
      split_ifs at hfx with hc
      · exact Prod.ext hc.1 hc.2
      · exact absurd rfl hfx
    unfold logInProof_110 at hgy
    split_ifs at hgy with hc
    · have hy' : E.logInProof_8 y = y := by simpa using hc.2.1
      have hyV : y ≠ V := by simpa using hc.2.2
      rw [hxV, hVV, hy']
      exact fun h => hyV h.symm
    · exact absurd rfl hgy
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [E.w.cardEqFinrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hDisjointUnionEqBy : ∀ g : MvPolynomialSubringCondition L, (∀ τ' j, g τ' j ≤ F) → E.disjointUnionImpl g ≤ Fintype.card E.w.D * E.intermediateFieldAlgebraicClosure * F := by
    intro g hg
    unfold LocalResolutionData.disjointUnionImpl
    calc ∑ τ', ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, g τ' j ≤ ∑ rangeIoi_17 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.intermediateFieldAlgebraicClosure, F :=
          Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun j _ => hg τ' j
      _ = Fintype.card E.w.D * E.intermediateFieldAlgebraicClosure * F := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hcard, smul_eq_mul,
            smul_eq_mul, mul_assoc]
  have hgV : ∀ τ' j, artinLSeriesLocalResolutionData V.1 V.2 F τ' j ≤ F := by
    intro τ' j; unfold artinLSeriesLocalResolutionData; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hMulBound_24 : ∀ τ' j, logInProof_110 E F V τ' j ≤ F := by
    intro τ' j; unfold logInProof_110; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have coeffInProof_52 : ((E.disjointUnionImpl (artinLSeriesLocalResolutionData V.1 V.2 F) + E.disjointUnionImpl (logInProof_110 E F V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 := hDisjointUnionEqBy _ hgV
    have h2 := hDisjointUnionEqBy _ hMulBound_24
    have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
    have hd1Impl : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast E.w.oneLeCard
    have hdc : (Fintype.card E.w.D : ℝ) ≤ E.w.algebraMapInProof := E.w.cardLeAlgebraMap
    have hclImpl : E.w.algebraMapInProof ^ 10 ≤ E.Z := E.algebraMapLeS
    have hd2Impl : (Fintype.card E.w.D : ℝ) ^ 2 ≤ E.Z := by
      have a1 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ (Fintype.card E.w.D : ℝ) ^ 10 := pow_le_pow_right₀ hd1Impl (by norm_num)
      have a2 : (Fintype.card E.w.D : ℝ) ^ 10 ≤ E.w.algebraMapInProof ^ 10 := pow_le_pow_left₀ (by linarith) hdc 10
      linarith
    have cardinalInProof_2 : 2 * (Fintype.card E.w.D : ℝ) ≤ E.Z := by nlinarith
    have hKpImpl : (E.intermediateFieldAlgebraicClosure : ℝ) ≤ E.Z := by
      have hK : E.intermediateFieldAlgebraicClosure ≤ E.g.K := by
        rw [E.valuationIdentityIdentity_5]
        have := E.hLe_11
        nlinarith
      exact (Nat.cast_le.2 hK).trans E.monotoneLe_2
    have logHeightInProof_10 : (F : ℝ) ≤ E.Z := (Nat.cast_le.2 monicInProof_34).trans hI.realInProof_10
    have hsum : ((E.disjointUnionImpl (artinLSeriesLocalResolutionData V.1 V.2 F) + E.disjointUnionImpl (logInProof_110 E F V) : ℕ) : ℝ) ≤
        2 * ((Fintype.card E.w.D : ℝ) * E.intermediateFieldAlgebraicClosure * F) := by
      have := Nat.add_le_add h1 h2
      have h' : ((E.disjointUnionImpl (artinLSeriesLocalResolutionData V.1 V.2 F) + E.disjointUnionImpl (logInProof_110 E F V) : ℕ) : ℝ) ≤
          ((Fintype.card E.w.D * E.intermediateFieldAlgebraicClosure * F + Fintype.card E.w.D * E.intermediateFieldAlgebraicClosure * F : ℕ) : ℝ) := Nat.cast_le.2 this
      push_cast at h' ⊢
      linarith
    have hValueNonneg_128 : (0 : ℝ) ≤ E.intermediateFieldAlgebraicClosure := Nat.cast_nonneg _
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc ((E.disjointUnionImpl (artinLSeriesLocalResolutionData V.1 V.2 F) + E.disjointUnionImpl (logInProof_110 E F V) : ℕ) : ℝ)
        ≤ 2 * ((Fintype.card E.w.D : ℝ) * E.intermediateFieldAlgebraicClosure * F) := hsum
      _ = (2 * (Fintype.card E.w.D : ℝ)) * E.intermediateFieldAlgebraicClosure * F := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul cardinalInProof_2 hKpImpl hValueNonneg_128 (by linarith)) logHeightInProof_10 hF0 (by positivity)
      _ = E.Z ^ 3 := by ring
  have hUnivRangeIdentity : ∀ W, E.univRange (artinLSeriesLocalResolutionData V.1 V.2 F) W ≤ F := by
    intro W
    unfold LocalResolutionData.univRange
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = W), artinLSeriesLocalResolutionData V.1 V.2 F x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = W), if x = V then F else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold artinLSeriesLocalResolutionData
          by_cases h : x = V
          · rw [if_pos h]
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          · rw [if_neg h, if_neg]
            exact fun hc => h (Prod.ext hc.1 hc.2)
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have hLogEqBy_167 : ∀ W, E.univRange (logInProof_110 E F V) W ≤ F := by
    intro W
    unfold LocalResolutionData.univRange
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = W), logInProof_110 E F V x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = W), if x = W then F else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW : E.logInProof_8 x = W := (Finset.mem_filter.1 hx).2
          unfold logInProof_110
          split_ifs with hc h
          · exact le_rfl
          · exfalso
            have hx' : E.logInProof_8 x = x := by simpa using hc.2.1
            exact h (hx'.symm.trans hxW)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  exact ⟨hsplit, hFV, hSubMemIdeal, analyticAtInProof_74, hContinuousIdentity, hIdealInclusionEqBy_2, hPrimeFactorsIdentity_2, hCombEqSubMem, hdR, hap, coeffInProof_52, hUnivRangeIdentity, hLogEqBy_167⟩

end ArtinLSeries.LocalResolutionData.NLeMHantiTheory

end
