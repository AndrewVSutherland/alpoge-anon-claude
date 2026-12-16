module
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLeDist2
public import P.ResidueConePoints.TransvectionCones.AppIncGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem unfoldLeDivIffLe (ω : TotalDegreeRegularCondition) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.EvalGtNcardCondition (M / t) fun P => f P ≤ t := by
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem polynomialIdentityEqRes_7 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) :
    w.polynomialIdentity P y = w.resInProof (w.pairNode P hP) y := by
  unfold PairMemDomUpperData.polynomialIdentity
  rw [dif_pos hP]
  rfl

private theorem polynomialIdentityEqLift (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {S : Subgroup mixedRenamingGroup} {N : ℕ}
    (θ : Fin N → S) (v : w.W.M.F) (i : ℕ) :
    w.polynomialIdentity P (Lift.liftInProof_7 θ v i) = Lift.liftInProof_7 θ (w.polynomialIdentity P v) i := by
  rw [polynomialIdentityEqRes_7 w hP, polynomialIdentityEqRes_7 w hP]
  unfold Lift.liftInProof_7
  by_cases hi : i < N
  · simp only [hi, ↓reduceDIte, GaussianGeometry.arithmeticActionLeftMulMatrix, SubmoduleMaskElimMaskData.resIdentity_5]
    rfl
  · simp only [hi, ↓reduceDIte]
    rfl

theorem isRatLeSqrt_3 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.algebraMapInProof ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {v : w.W.M.F} (hvImpl : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (hPowIdentity_12 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.algebraMapInProof * N * (R + 1) * Real.log S) ∧
      dist u (projFixedByStabilizer Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.EvalGtNcardCondition (σ + δ) fun P => dist (w.polynomialIdentity P u) (projFixedByStabilizer Z (w.polynomialIdentity P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hValuationLeOne : radius v ≤ R := (hvImpl.range.filterLeB w.W.mass).1
  have hR0Impl : 0 ≤ R := hvImpl.range.sizeLePow w.W.mass
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.distBound_27 hZImpl v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.distBound_27 hZImpl (w.polynomialIdentity P v) hε)).exists
  haveI : Finite (Lift.subgroupInProof_23 Z I) := Lift.subgroupInProof_26 Z I
  letI : Fintype (Lift.subgroupInProof_23 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.subgroupInProof_23 Z I) → ℝ := fun θ =>
    dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ v) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.subgroupInProof_23 Z I) → ℝ := fun P θ =>
    dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (w.polynomialIdentity P v)) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) (w.polynomialIdentity P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.distLePow _ hValuationLeOne hN₀
  have ePImpl : ∀ P ∈ ω.S, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P hP =>
    Lift.distLePow _ (by
      rw [polynomialIdentityEqRes_7 w (hω hP)]; exact (SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData _ v).2.trans_le hValuationLeOne) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (ePImpl P hP) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.expLeAdd, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have hc2Impl : w.algebraMapInProof ≤ S ^ 2 := by nlinarith
  have hSBound_5 : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, w.IsRat (Lift.liftInProof_7 θ v i) R B := fun i hi => by
    unfold Lift.liftInProof_7
    rw [dif_pos hi, GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact hvImpl.valuationStrictBound _
  obtain ⟨y, hy, distInProof_13, toExtInProof_19⟩ := isRatLeDist_4 w ω hω hS2 hc2Impl hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have differentiableOnEqExp : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hNpos.le]; ring
  have commuteInProof_56 : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ v) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by rw [differentiableOnEqExp]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 y (ResidueGeometry.spanToList (Lift.liftInProof_7 θ v) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) v) (projFixedByStabilizer Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with adicAbvAddLeMax_2
    have hPowEqDivNonneg_2 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos hPowEqDivNonneg_2 (by positivity)
    have hMk := unfoldLeDivIffLe ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have onePoint_32 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, adicAbvAddLeMax_2, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω toExtInProof_19 hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => w.polynomialIdentity P (Lift.liftInProof_7 θ v i)) = Lift.liftInProof_7 θ (w.polynomialIdentity P v) :=
      funext fun i => polynomialIdentityEqLift w (hω hP) θ v i
    rw [e] at h₂
    have hMulEqMulNonneg_5 : 0 ≤ (N : ℝ) * σ := mul_nonneg hNpos.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt hMulEqMulNonneg_5]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (w.polynomialIdentity P v)) N) (Lift.projInProof (Lift.subgroupInProof_23 Z I) (w.polynomialIdentity P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (w.polynomialIdentity P y) (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (w.polynomialIdentity P v)) N)
      (Lift.projInProof (Lift.subgroupInProof_23 Z I) (w.polynomialIdentity P v)) (projFixedByStabilizer Z (w.polynomialIdentity P v))]

theorem PairMemDomUpperData.isRatLeSqrt_2 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.algebraMapInProof ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {v : w.W.M.F} (hvImpl : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (hPowIdentity_12 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.algebraMapInProof * N * (R + 1) * Real.log S) ∧
      dist u (projFixedByStabilizer Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.EvalGtNcardCondition (σ + δ) fun P => ∀ x : (w.core P).W'.M.F,
        dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 (projFixedByStabilizer Z x)) ≤
          dist (w.polynomialIdentity P v) ((w.core P).evalEqZero_2 x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, huM⟩ := isRatLeSqrt_3 w ω hω hS hc hδ hδ₁ hR hB hZImpl hvImpl hN₀ hN hσ hPowIdentity_12 hΛ
  refine ⟨u, hu, hud, TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω huM le_rfl fun P _ hP x => ?_⟩
  rw [eqOfForallDistLeLiftEq (w.core P) hZImpl x]
  have hl : dist (projFixedByStabilizer Z (w.polynomialIdentity P v)) (projFixedByStabilizer Z ((w.core P).evalEqZero_2 x)) ≤ dist (w.polynomialIdentity P v) ((w.core P).evalEqZero_2 x) := by
    have := (IsCompleteCAT0.lipschitzWithProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul (w.polynomialIdentity P v) ((w.core P).evalEqZero_2 x)
    simpa [projFixedByStabilizer] using this
  linarith [dist_triangle (w.polynomialIdentity P u) (projFixedByStabilizer Z (w.polynomialIdentity P v)) (projFixedByStabilizer Z ((w.core P).evalEqZero_2 x))]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
