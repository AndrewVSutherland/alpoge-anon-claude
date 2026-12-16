module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.StepBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IntegralIdentityEqDist
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IntegralIdentityEqDist2
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IcoEqToNNReal
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ToNNRealZeroToNNRealOfNonposTheory

open Classical in
def hfInProof_7 (τ : L ≃ₐ[ℚ] L) (i F : ℕ) : PrimesResLargeErrData L :=
  fun τ' j k => if τ' = τ ∧ j = i ∧ k < F then 1 else 0

theorem unfoldGe_2 (τ : L ≃ₐ[ℚ] L) (i F k : ℕ) :
    ((hfInProof_7 τ i F τ i k : ℝ≥0) : ℝ) = if k < F then 1 else 0 := by
  unfold hfInProof_7
  by_cases hk : k < F <;> simp [hk]

theorem idealInclusionIdentity_36 (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) :
    E.coneAckMembershipNe (hfInProof_7 τ i F) = E.idealInclusion (artinLSeriesLocalResolutionData τ i F) := by
  funext τ' k μ
  simp only [coneAckMembershipNe, idealInclusion, hfInProof_7, artinLSeriesLocalResolutionData]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k < F <;> simp [hk]
  · have h' : ¬ (τ' = τ ∧ j = i ∧ k < F) := fun h'' => h ⟨h''.1, h''.2.1⟩
    simp [h, h']

theorem sumLeM_3 {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ x ∈ S, g x ≤ n)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, g x ≠ 0 → g y ≠ 0 → x = y) : ∑ x ∈ S, g x ≤ n := by
  by_cases h : ∃ x ∈ S, g x ≠ 0
  · obtain ⟨x, hx, hgx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      by_contra hgy
      exact hyx (h1 y hy x hx hgy hgx)]
    exact hg x hx
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem rangeEqMul_6 (r : ℝ) (F : ℕ) :
    ∑ i ∈ Finset.range F, (r - i) = r * F - (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem oneLeIffNeZeroNeZero_3 (E : LocalResolutionData L) {m r q : ℕ} (h : E.TopCondition m r q) : E.NumberFieldCloseLogHeightSetupData m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hPowEqLocalResolutionData : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneBound_29
  refine ⟨?_, ?_, h3⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · calc E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hPowEqLocalResolutionData (by norm_num)) hY
        _ ≤ q := h1
    · have h0 : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) 2)
      exact h0.trans (Nat.cast_nonneg q)
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ r * E.Υ ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneBound_29 (by norm_num))
      _ ≤ q := h2

end ToNNRealZeroToNNRealOfNonposTheory

open ToNNRealZeroToNNRealOfNonposTheory CoeToNNRealPowLeTheory

theorem sumMemRange_12 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (n r q : ℕ) [NeZero q] (f : MvPolynomialSubringCondition L) (t : ℝ) (X : MixedSampleSpace → expIdentity E.w.D q),
      1 ≤ n → n ≤ r → (r : ℝ) ≤ E.Z → (∀ τ j, f τ j ≤ n) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.intermediateFieldAlgebraicClosure → y.2 < E.intermediateFieldAlgebraicClosure → f x.1 x.2 ≠ 0 → f y.1 y.2 ≠ 0 →
        E.logInProof_8 x = E.logInProof_8 y → x = y) →
      (∀ τ j, j < E.intermediateFieldAlgebraicClosure → f τ j ≠ 0 → (r : ℝ) * E.expInProof_12 j ≤ t) → t ≤ E.g.β * E.Z →
      E.MatrixPosCardBitsData n (E.idealInclusion f) q → E.TopCondition n r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
          E.localResolutionData_2 * E.expInProof_12 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion f) q X) (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) := by
  intro k
  obtain ⟨k', c1, hc1⟩ := stepBoundInProof_2 hH (k + 3)
  obtain ⟨c2, hc2Impl⟩ := localResolutionDataSubring hH k'
  obtain ⟨c3Impl, hc3⟩ := integralIdentityEqDist hH (k + 1)
  obtain ⟨ofNatCond, hc4Impl⟩ := integralIdentityEqDist_2 (L := L)
  refine ⟨max (max c1 c2) (max c3Impl ofNatCond), ?_⟩
  intro E hE n r q _ f t X hn hnr realInProof_42 hfnImpl honeImpl hlowImpl ht elimSym_2 hCardBound_12 hTopIdentity_3 hX
  classical
  have hE1 : E.SubringLamCondition c1 := hE.mono (by omega)
  have hE2Impl : E.SubringLamCondition c2 := hE.mono (by omega)
  have hMap_3 : E.SubringLamCondition c3Impl := hE.mono (by omega)
  have hMap_7 : E.SubringLamCondition ofNatCond := hE.mono (by omega)
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hIsIntegralEqBy : 0 ≤ E.g.β * E.Z := mul_nonneg hβ.le hZ0.le
  have hByIdentity_605 : r ≤ E.sc.n := by
    have := E.hZLeSc
    exact_mod_cast realInProof_42.trans this
  have hZModDistinct : (n : ℝ) ≤ E.Z := (Nat.cast_le.mpr hnr).trans realInProof_42
  have hByIdentity_120 : n ≤ E.sc.n := hnr.trans hByIdentity_605
  have hr1 : 1 ≤ r := hn.trans hnr
  have hPowEqLeSelfPow_35 : (r : ℝ) ≤ E.Z ^ 3 := realInProof_42.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hHf_3 := oneLeIffNeZeroNeZero_3 E hCardBound_12
  have hmax : (max t 0).toNNReal = t.toNNReal := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  obtain ⟨hvol, hdist⟩ := hc4Impl E hMap_7 n r q (max t 0) X hn realInProof_42 (le_max_right _ _) (max_le ht hIsIntegralEqBy) hCardBound_12 hX
  rw [hmax] at hvol hdist
  obtain ⟨f', hf'⟩ : ∃ f' : MvPolynomialSubringCondition L, f' = fun τ j => if j < E.intermediateFieldAlgebraicClosure then f τ j else 0 := ⟨_, rfl⟩
  have hAevalIdentity_7 : E.idealInclusion f' = E.idealInclusion f := by
    funext τ k μ
    simp only [idealInclusion, hf']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  have hByIdentity_800 : ∀ τ j, f' τ j ≤ n := by
    intro τ j
    rw [hf']
    simp only
    split_ifs
    exacts [hfnImpl τ j, Nat.zero_le _]
  have hAdjoinRoot_2 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → x.2 < E.intermediateFieldAlgebraicClosure ∧ f x.1 x.2 ≠ 0 := by
    intro x hx
    rw [hf'] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd rfl hx
  have hone' : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 →
      E.logInProof_8 x = E.logInProof_8 y → x = y := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := hAdjoinRoot_2 x hx
    obtain ⟨hy1, hy2⟩ := hAdjoinRoot_2 y hy
    exact honeImpl x y hx1 hy1 hx2 hy2 hxy
  have topInProof_65 : ∀ V, E.univRange f' V ≤ r := by
    intro V
    unfold univRange
    refine (sumLeM_3 _ _ n (fun x _ => hByIdentity_800 _ _) fun x hx y hy hfx hfy => ?_).trans hnr
    exact hone' x y hfx hfy (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have hScEqHn : E.MatrixPosCardBitsData n (E.idealInclusion f') q := by
    rw [hAevalIdentity_7]
    exact elimSym_2
  have hsum := hc3 E hMap_3 n r q f' X (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) hn hPowEqLeSelfPow_35 hByIdentity_800 hone'
    topInProof_65 hScEqHn hHf_3 hX hvol hdist
  rw [hAevalIdentity_7] at hsum
  have he : ∀ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f' τ j))) q X) (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) =
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f τ j))) q X) (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) := by
    intro τ
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf']
    simp only [if_pos (Finset.mem_range.mp hj)]
  simp only [he] at hsum
  have hpiece : ∀ τ, ∀ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      E.localResolutionData_2 * E.expInProof_12 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ (k + 3))⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j (f τ j))) q X)
          (E.S.isUnitIffEval (t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X))) := by
    intro τ j hj
    have hJLeK := Finset.mem_range.mp hj
    have hexpImpl : 1 ≤ Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E.g.hValuePos_2.le)
    have hL0Impl : 0 ≤ E.expInProof_12 j := mul_nonneg hβ.le (Real.exp_pos _).le
    have hExpEqBy_70 : E.g.β / E.sc.T ≤ E.expInProof_12 j := by
      have h1 : E.g.β / E.sc.T ≤ E.g.β := div_le_self hβ.le (by linarith [E.sc.tEqLeSelfPowLe])
      have h2 : E.g.β * 1 ≤ E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
        mul_le_mul_of_nonneg_left hexpImpl hβ.le
      unfold expInProof_12
      linarith
    have hM0Impl : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have flipCondition_12 : t ≤ max t 0 := le_max_left _ _
    have lamInProof_93 : max t 0 ≤ E.g.β * E.Z := max_le ht hIsIntegralEqBy
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => if i < r then max t 0 else 0 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i =>
        if f τ j = 0 then 0 else if i < r then ((r : ℝ) - i) * E.expInProof_12 j else 0 := ⟨_, rfl⟩
    have hanti : Antitone σ := by
      intro a b hab
      rw [hσ]
      simp only
      split_ifs <;> first | exact le_rfl | exact hM0Impl | omega
    have hBBound_11 : ∀ i, σ i ≤ E.g.β * E.Z := by
      intro i
      rw [hσ]
      simp only
      split_ifs
      exacts [lamInProof_93, hIsIntegralEqBy]
    have algebraMapInProof_146 : ∀ i, r ≤ i → σ i = 0 := by
      intro i hi
      rw [hσ]
      simp only
      rw [if_neg (by omega)]
    have hα0 : ∀ i, r ≤ i → α i = 0 := by
      intro i hi
      rw [hα]
      simp only
      split_ifs <;> first | rfl | omega
    have hByIdentity_139 : ∀ i, α i ≤ σ i := by
      intro i
      rw [hα, hσ]
      simp only
      by_cases h0 : f τ j = 0
      · simp only [h0, ↓reduceIte]
        split_ifs
        exacts [hM0Impl, le_rfl]
      · by_cases hi : i < r
        · simp only [h0, hi, ↓reduceIte]
          have hl := hlowImpl τ j hJLeK h0
          have h3 : ((r : ℝ) - i) * E.expInProof_12 j ≤ r * E.expInProof_12 j :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) hL0Impl
          linarith
        · simp [h0, hi]
    have existsSmall : ∀ i, α i - α (i + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ α i - α (i + 1) ∧ α i - α (i + 1) ≤ E.expInProof_12 j) := by
      intro i
      rw [hα]
      simp only
      by_cases h0 : f τ j = 0
      · left
        simp [h0]
      · by_cases hi1 : i + 1 < r
        · have hi : i < r := by omega
          simp only [h0, hi, hi1, ↓reduceIte]
          right
          have h4 : ((r : ℝ) - i) * E.expInProof_12 j - ((r : ℝ) - ((i + 1 : ℕ) : ℝ)) * E.expInProof_12 j =
              E.expInProof_12 j := by
            push_cast
            ring
          rw [h4]
          exact ⟨hExpEqBy_70, le_rfl⟩
        · by_cases hi : i < r
          · have hri : (r : ℝ) - i = 1 := by
              have h5 : r = i + 1 := by omega
              rw [h5]
              push_cast
              ring
            simp only [h0, hi, hi1, ↓reduceIte]
            right
            rw [hri, one_mul, sub_zero]
            exact ⟨hExpEqBy_70, le_rfl⟩
          · have hOneBound_48 : ¬ i + 1 < r := by omega
            simp only [h0, hi, hOneBound_48, ↓reduceIte]
            left
            ring
    have hopImpl : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, artinLSeriesLocalResolutionData τ j (f τ j) x.1 x.2 ≠ 0 → x = (τ, j) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [artinLSeriesLocalResolutionData]
      rw [if_neg]
      intro h
      exact hc (Prod.ext h.1 h.2)
    have hByIdentity_157 : E.MatrixPosCardBitsData n (E.coneAckMembershipNe (hfInProof_7 τ j (f τ j))) q := by
      rw [idealInclusionIdentity_36]
      obtain ⟨h1, h2, h3, h4, h5⟩ := elimSym_2
      exact ⟨h1, h2, h3, subringIdealInclusion_3 E h4 τ j, h5⟩
    have hPowEqBy_384 : E.NeZeroSubmoduleCondition n r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe (hfInProof_7 τ j (f τ j))) := by
      refine hc2Impl E hE2Impl n r (hfInProof_7 τ j (f τ j)) (artinLSeriesLocalResolutionData τ j (f τ j)) hn hZModDistinct hByIdentity_120 hPowEqLeSelfPow_35 ?_ ?_ ?_ ?_
      · intro τ' j'
        simp only [artinLSeriesLocalResolutionData]
        split_ifs
        exacts [hfnImpl τ j, Nat.zero_le _]
      · rw [idealInclusionIdentity_36]
        exact subringIdealInclusion_3 E elimSym_2.2.2.2.1 τ j
      · intro τ' j' μ
        exact (congrFun (congrFun (congrFun (idealInclusionIdentity_36 E τ j (f τ j)) τ') j') μ).le
      · intro V
        unfold univRange
        refine sumLeM_3 _ _ r (fun x _ => ?_) fun x _ y _ hx hy => (hopImpl x hx).trans (hopImpl y hy).symm
        simp only [artinLSeriesLocalResolutionData]
        split_ifs
        exacts [(hfnImpl τ j).trans hnr, Nat.zero_le _]
    have key := hc1 E hE1 n r r q σ α τ j (hfInProof_7 τ j (f τ j)) X hn hnr le_rfl realInProof_42 hByIdentity_605 hJLeK hanti
      hBBound_11 algebraMapInProof_146 hα0 hByIdentity_139 existsSmall hByIdentity_157 hPowEqBy_384 hHf_3 hTopIdentity_3 hX
    rw [idealInclusionIdentity_36, hσ, icoEqToNNReal E hr1 t X] at key
    have hvalImpl : ∑ i ∈ Finset.range r, α i * ((hfInProof_7 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
        E.expInProof_12 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) := by
      by_cases h0 : f τ j = 0
      · rw [hα]
        simp [h0]
      · have hfr : f τ j ≤ r := (hfnImpl τ j).trans hnr
        rw [← Finset.sum_range_add_sum_Ico _ hfr]
        have h1 : ∑ i ∈ Finset.range (f τ j), α i * ((hfInProof_7 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
            ∑ i ∈ Finset.range (f τ j), ((r : ℝ) - i) * E.expInProof_12 j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hα, unfoldGe_2]
          simp [h0, hi', show i < r by omega]
        have h2 : ∑ i ∈ Finset.Ico (f τ j) r, α i * ((hfInProof_7 τ j (f τ j) τ j i : ℝ≥0) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := (Finset.mem_Ico.mp hi).1
          rw [unfoldGe_2]
          simp [show ¬ i < f τ j by omega]
        rw [h1, h2, add_zero, ← Finset.sum_mul, rangeEqMul_6]
        ring
    rw [hvalImpl] at key
    linarith
  have hSummableNormMulPowIdentity := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.range E.intermediateFieldAlgebraicClosure) => hpiece τ j hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul] at hSummableNormMulPowIdentity
  have hcard := cardLePow_45 E
  have hw : 0 ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg hZ0.le _))
  have hw1 : 0 ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg hZ0.le _))
  have e1 : (E.Z ^ (k + 3))⁻¹ * E.Z ^ 2 = (E.Z ^ (k + 1))⁻¹ := by
    field_simp
    ring
  have e2 : (E.Z ^ (k + 1))⁻¹ * E.Z = (E.Z ^ k)⁻¹ := by
    field_simp
    ring
  have hLogEqBy_7 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.intermediateFieldAlgebraicClosure * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.intermediateFieldAlgebraicClosure * (E.g.β * (E.Z ^ (k + 3))⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure) * (E.g.β * (E.Z ^ (k + 3))⁻¹) := by ring
      _ ≤ E.Z ^ 2 * (E.g.β * (E.Z ^ (k + 3))⁻¹) := mul_le_mul_of_nonneg_right hcard hw
      _ = E.g.β * ((E.Z ^ (k + 3))⁻¹ * E.Z ^ 2) := by ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [e1]
  have hLogEqBy_17 : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.Z by linarith) hw1]
  linarith

end ArtinLSeries.LocalResolutionData

end

