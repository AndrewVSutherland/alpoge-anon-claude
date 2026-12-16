module
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData)

theorem distIdentity_139 {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [MetricSpace Y] [RadialMetricAction Y] {x x' : X} {y y' : Y}
    (h : conePairing y y' = conePairing x x') (h1 : radius y = radius x) (h2 : radius y' = radius x') : dist y y' = dist x x' := by
  have e1 : dist y y' ^ 2 = dist x x' ^ 2 := by
    unfold conePairing at h
    rw [h1, h2] at h
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e1

theorem PairMemDomUpperData.matrixEqCone_12 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (hb : MeasurableCondition n b) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    conePairing (w.coneImpl P n a E) (w.coneImpl P n b E) = Cone.cardEqT P n a b := by
  unfold PairMemDomUpperData.coneImpl
  rw [dif_pos h7, dif_pos h7, ((w.core P).isometryDistEqEq_2 _ _).1]
  exact Cone.matrixIdentity_47 (w.sys P h7) ha hb hE

theorem unfoldIndicatorOfMemEq_3 {p : ℕ} (hW : IooCondition) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : aevalEqRange p γ = γ := by
  funext μ
  unfold aevalEqRange
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem measureEqIoi_2 {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂logMeasure p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold logMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem coneIdentity_61 {p : ℕ} [Fact p.Prime] (hW : IooCondition) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.cardEqT p n a b = rangeIoi n a b := by
  unfold Cone.cardEqT rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [unfoldIndicatorOfMemEq_3 hW hlo (ha m), unfoldIndicatorOfMemEq_3 hW hlo (hb m)]
  unfold ArithmeticProofFramework.PrimePowerModules.weightInner
  refine measureEqIoi_2 fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem PairMemDomUpperData.matrixNonneg_46 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    0 ≤ conePairing (w.coneImpl P n a E) (entropyFiltration (w.A.res P) Z) := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h
  · rw [← (w.core P).rangeStepEq hZImpl, ((w.core P).isometryDistEqEq_2 _ _).1]
    exact ZeroFreeHalfPlane.Cone.valuePos_11 (w.sys P h) ha hE ((submoduleMatrix_3 hZImpl).impMono hZImpl)
  · simp

theorem PairMemDomUpperData.matrixBound_39 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hsbImpl : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Γ : Type}
    {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    rangeIoi n b a ≤ conePairing (w.coneImpl P n b E) (w.coneImpl P n a E ⊞₂ entropyFiltration (w.A.res P) Z) := by
  have h1 := ZeroSmulMetricSpaceTheory.matrixBound (w.coneImpl P n b E) (w.coneImpl P n a E) (entropyFiltration (w.A.res P) Z)
  have h2 := w.matrixNonneg_46 P hb hE hZImpl
  have h3 : conePairing (w.coneImpl P n b E) (w.coneImpl P n a E) = rangeIoi n b a := by
    rw [w.matrixEqCone_12 P h7 hb ha hE, coneIdentity_61 w.fueterPolyaConjectureStatement hlo hsbImpl hsa]
  linarith

theorem PairMemDomUpperData.distLeAdd_11 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : MeasurableCondition n a) (ha1Impl : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (hEZ : Indep E Z)
    (hEImpl : IsUniformLocal E') (hAddGt_2 : IsUniformLocal fun ω => E ω + κ (Z ω)) :
    dist (w.coneImpl P n a E ⊞₂ entropyFiltration (w.A.res P) Z) (w.coneImpl P n a E' ⊞₂ entropyFiltration (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have := (w.core P).dense
  have hs := Cone.spanRangeIdentity_3 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => ha1Impl 0 μ) hE hEZ
  simp only [one_smul] at hs
  have hm := Cone.distLeMul_5 (w.sys P h7) ha (ϱ := 1) (fun μ _ => ha1Impl 0 μ) hAddGt_2 hEImpl
  simp only [NNReal.coe_one, mul_one] at hm
  unfold PairMemDomUpperData.coneImpl
  rw [dif_pos h7, dif_pos h7, ← (w.core P).rangeStepEq hZImpl, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq, ← hs]
  have hd : dist ((w.core P).evalEqZero_2 (spanRange (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ entropyFiltration (w.core P).W' Z))
      ((w.core P).evalEqZero_2 (spanRange (w.sys P h7) n a E' ⊞₂ entropyFiltration (w.core P).W' Z)) =
      dist (spanRange (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ entropyFiltration (w.core P).W' Z)
        (spanRange (w.sys P h7) n a E' ⊞₂ entropyFiltration (w.core P).W' Z) :=
    distIdentity_139 ((w.core P).isometryDistEqEq_2 _ _).1 ((w.core P).isometryDistEqEq_2 _ 0).2 ((w.core P).isometryDistEqEq_2 _ 0).2
  rw [hd]
  calc _ ≤ dist (spanRange (w.sys P h7) n a (fun ω => E ω + κ (Z ω))) (spanRange (w.sys P h7) n a E') +
        dist (entropyFiltration (w.core P).W' Z) (entropyFiltration (w.core P).W' Z) := ZeroSmulMetricSpaceTheory.distBound _ _ _ _
    _ ≤ _ := by rw [dist_self, add_zero]; exact hm

end ZeroFreeHalfPlane
