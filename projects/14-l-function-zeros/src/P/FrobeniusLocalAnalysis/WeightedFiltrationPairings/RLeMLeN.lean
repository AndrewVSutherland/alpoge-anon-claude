module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ArtinLSeriesLocalResolutionData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.MLeNLemmasTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Defs

variable {E : LocalResolutionData L}

open Classical in
def logInProof_92 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MvPolynomialSubringCondition L :=
  fun τ' j => if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def topInProof_30 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MvPolynomialSubringCondition L := artinLSeriesLocalResolutionData F.τ F.i F.f + artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r

end Defs

section Lemmas

variable {E : LocalResolutionData L}

theorem logIdentity_164 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.logInProof_8 (E.logInProof_8 x) = E.logInProof_8 x := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hq : (E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁ = 0 := by
    show (E.intermediateFieldAlgebraicClosure - 1 - (x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.intermediateFieldAlgebraicClosure - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.logInProof_8 (E.logInProof_8 x) = (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁) * (E.logInProof_8 x).1,
    (E.logInProof_8 x).2 + (E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem divPosMulPosLt_2 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hq : 0 < (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.fderivIdentityLtPow; omega) hm
  show F.i < F.i + (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem subringInProof_458 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.c := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.c
  refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E F.r (fun _ _ k => F.hMulBound k) τ j k
  · split_ifs
    · exact le_rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.addBound_53 E F.r (fun _ _ => F.antitoneInProof) τ j k
  · split_ifs
    · rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.valueEqZero_107 E _ (F.r_le.trans hk) τ j

theorem logBound_597 (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : logInProof_92 F τ j ≤ F.r := by
  unfold logInProof_92
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem addApplyExfalsoLe (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : topInProof_30 F τ j ≤ F.r := by
  have hV := divPosMulPosLt_2 F
  have hf := F.valuationLeOne_2
  simp only [topInProof_30, Pi.add_apply, artinLSeriesLocalResolutionData]
  split_ifs with h1 h2 h2
  · exfalso
    have e1 := h1.2
    have e2 := h2.2
    omega
  · omega
  · omega
  · omega

theorem idealInclusionBound_10 (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    F.c τ k μ ≤ E.idealInclusion (logInProof_92 F) τ k μ := by
  simp only [NeZeroSubmoduleExpIdentityMLeNData.c, LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hV : (τ, j) = F.V
  · rw [if_pos hV, zero_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · rw [if_neg hV]
    by_cases hc : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k < F.r
    · have hg : logInProof_92 F τ j = F.r := by
        unfold logInProof_92
        rw [if_pos ⟨hc.1, hc.2.1, hV⟩]
      rw [if_pos (by rw [hg]; exact hc.2.2)]
      exact (mul_le_mul_of_nonneg_right
        (AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E F.r (fun _ _ k => F.hMulBound k) τ j k)
        (zero_le)).trans_eq (one_mul _)
    · rw [AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.logIdentity_31, if_neg hc, zero_mul]
      exact zero_le

theorem logInProof_147 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : E.LogCondition_4 (topInProof_30 F) (logInProof_92 F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _ hfx hgy
  have hy : E.logInProof_8 (c, d) = (c, d) ∧ (c, d) ≠ F.V := by
    unfold logInProof_92 at hgy
    split_ifs at hgy with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hgy
  have hx : E.logInProof_8 (a, b) = F.V := by
    simp only [topInProof_30, Pi.add_apply, artinLSeriesLocalResolutionData] at hfx
    by_cases h1 : a = F.τ ∧ b = F.i
    · rw [h1.1, h1.2]
      rfl
    · rw [if_neg h1, zero_add] at hfx
      split_ifs at hfx with h2
      · have : (a, b) = F.V := Prod.ext h2.1 h2.2
        rw [this]
        exact logIdentity_164 (F.τ, F.i)
      · exact absurd rfl hfx
  rw [hx, hy.1]
  exact fun h => hy.2 h.symm

theorem disjointUnionLeF (E : LocalResolutionData L) (τ₀ : L ≃ₐ[ℚ] L) (i f : ℕ) : E.disjointUnionImpl (artinLSeriesLocalResolutionData τ₀ i f) ≤ f := by
  classical
  unfold LocalResolutionData.disjointUnionImpl artinLSeriesLocalResolutionData
  calc (∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, if τ = τ₀ ∧ j = i then f else 0)
      ≤ ∑ τ, if τ = τ₀ then f else 0 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ = τ₀
        · rw [if_pos h]
          calc (∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, if τ = τ₀ ∧ j = i then f else 0)
              ≤ ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, if j = i then f else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j = i
                  · simp [h, hj]
                  · simp [hj]
            _ ≤ f := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp
        · simp [h]
    _ ≤ f := by
        rw [Finset.sum_ite_eq']
        simp

theorem disjointUnionLeAdd (F : E.NeZeroSubmoduleExpIdentityMLeNData) : E.disjointUnionImpl (topInProof_30 F) ≤ F.f + F.r := by
  have h1 := disjointUnionLeF E F.τ F.i F.f
  have h2 := disjointUnionLeF E F.V.1 F.V.2 F.r
  have he : E.disjointUnionImpl (topInProof_30 F) = E.disjointUnionImpl (artinLSeriesLocalResolutionData F.τ F.i F.f) + E.disjointUnionImpl (artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r) := by
    simp only [LocalResolutionData.disjointUnionImpl, topInProof_30, Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem disjointUnionLeCard (F : E.NeZeroSubmoduleExpIdentityMLeNData) :
    E.disjointUnionImpl (logInProof_92 F) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.intermediateFieldAlgebraicClosure * F.r) := by
  unfold LocalResolutionData.disjointUnionImpl
  calc (∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, logInProof_92 F τ j) ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.intermediateFieldAlgebraicClosure, F.r :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => logBound_597 F τ j
    _ = _ := by simp

theorem logBound_617 (F : E.NeZeroSubmoduleExpIdentityMLeNData) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.univRange (logInProof_92 F) V ≤ F.r := by
  classical
  unfold LocalResolutionData.univRange
  calc (∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = V), logInProof_92 F x.1 x.2)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = V),
          if V = x then F.r else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        unfold logInProof_92
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have e : E.logInProof_8 x = x := by simpa only [Prod.mk.eta] using h1.2.1
          exact h2 (hx'.symm.trans e)
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ F.r := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp

theorem disjointUnionBound_4 (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.univRange f V ≤ E.disjointUnionImpl f := by
  classical
  unfold LocalResolutionData.univRange LocalResolutionData.disjointUnionImpl
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem cardCardPosLe (E : LocalResolutionData L) : (4 : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  linarith [MeasurableSetBiUnionOneAddMulLePowTheory.cardBound_117 E]

end Lemmas

theorem injOnDistinct : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (∀ τ j μ, F.c τ j μ ≤ E.idealInclusion (logInProof_92 F) τ j μ) ∧ E.LogCondition_4 (topInProof_30 F) (logInProof_92 F) ∧
      (∀ V, E.univRange (topInProof_30 F) V ≤ 2 * F.r) ∧ (∀ V, E.univRange (logInProof_92 F) V ≤ 2 * F.r) ∧
      ((E.disjointUnionImpl (topInProof_30 F) + E.disjointUnionImpl (logInProof_92 F) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, topInProof_30 F τ j ≤ F.m) ∧
      ∀ τ j, logInProof_92 F τ j ≤ F.m := by
  refine ⟨0, fun E _ F => ?_⟩
  have hf := F.valuationLeOne_2
  have hr := F.r_le
  refine ⟨idealInclusionBound_10 F, logInProof_147 F, fun V => ?_, fun V => ?_, ?_, fun τ j => (addApplyExfalsoLe F τ j).trans hr,
    fun τ j => (logBound_597 F τ j).trans hr⟩
  · have := (disjointUnionBound_4 (topInProof_30 F) V).trans (disjointUnionLeAdd F)
    omega
  · have := logBound_617 F V
    omega
  · have hZImpl := cardCardPosLe E
    have hG := MeasurableSetBiUnionOneAddMulLePowTheory.cardBound_117 E
    have hK := MeasurableSetBiUnionOneAddMulLePowTheory.mulLeMulRightLe E
    have hs := disjointUnionLeAdd F
    have hg := disjointUnionLeCard F
    have realInProof_34 := F.realInProof_10
    have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast hr
    have hfR : (F.f : ℝ) ≤ F.r := by exact_mod_cast hf
    have hSMemR : (E.disjointUnionImpl (topInProof_30 F) : ℝ) ≤ F.f + F.r := by exact_mod_cast hs
    have hMulBound_24 : (E.disjointUnionImpl (logInProof_92 F) : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.intermediateFieldAlgebraicClosure * F.r) := by exact_mod_cast hg
    have hr0 : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ E.intermediateFieldAlgebraicClosure := Nat.cast_nonneg _
    have hKr : (E.intermediateFieldAlgebraicClosure : ℝ) * F.r ≤ E.Z / 2 * E.Z := mul_le_mul hK (hrR.trans realInProof_34) hr0 (by linarith)
    have hCardIdentity_138 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.intermediateFieldAlgebraicClosure * F.r) ≤ E.Z / 4 * (E.Z / 2 * E.Z) :=
      mul_le_mul hG hKr (mul_nonneg hK0 hr0) (by linarith)
    push_cast
    nlinarith

theorem subInProof_8 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    E.NeZeroSubmoduleCondition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.NeZeroSubmoduleCondition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y := by
  intro k'
  obtain ⟨c, hc⟩ := LocalResolutionData.localResolutionDataSubring hH k'
  refine ⟨c, fun E hE F => ?_⟩
  have hZImpl := cardCardPosLe E
  have realInProof_34 := F.realInProof_10
  have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have hAddNeZero : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have realInProof_42 : (F.r : ℝ) ≤ E.Z := hrR.trans realInProof_34
    have h3 : 2 * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    push_cast
    linarith
  have hf := F.valuationLeOne_2
  have hr := F.r_le
  constructor
  · exact hc E hE F.m (2 * F.r) _ (logInProof_92 F) F.hOneLeM F.realInProof_10 F.m_le_n hAddNeZero
      (fun τ j => (logBound_597 F τ j).trans hr) (subringInProof_458 F) (idealInclusionBound_10 F)
      (fun V => (logBound_617 F V).trans (by omega))
  · have hDepPos_3 : ∀ τ j, artinLSeriesLocalResolutionData F.τ F.i F.f τ j ≤ F.m := fun τ j => by
      simp only [artinLSeriesLocalResolutionData]
      split_ifs
      · omega
      · exact Nat.zero_le _
    have key := hc E hE F.m (2 * F.r) (DivMulCancelRightSumProductTheory.artinLSeriesLocalResolutionData_8 (artinLSeriesLocalResolutionData F.τ F.i F.f)) (artinLSeriesLocalResolutionData F.τ F.i F.f)
      F.hOneLeM F.realInProof_10 F.m_le_n hAddNeZero hDepPos_3
      (by rw [DivMulCancelRightSumProductTheory.idealInclusionIdentity_21]; exact IsGaloisNeZeroTheory_2.subringIdealInclusion E hDepPos_3)
      (fun τ j μ => by rw [DivMulCancelRightSumProductTheory.idealInclusionIdentity_21])
      (fun V => ((disjointUnionBound_4 _ V).trans (disjointUnionLeF E _ _ _)).trans (by omega))
    rw [DivMulCancelRightSumProductTheory.idealInclusionIdentity_21] at key
    exact key

end ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.MLeNLemmasTheory

end
