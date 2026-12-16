module
public import P.ResidueConePoints.ProfileSpans.DistLeCone
public import P.ResidueConePoints.ProfileSpans.MeasurableGe2
public import P.ResidueConePoints.ProfileSpans.SqrtBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.IsSaturatedImpl

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem distLeLog_14 (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r)
    (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : OfSupportFiniteCoeCondition p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (coneInProof_46 : ∀ k ≤ r, DistSubmoduleCondition δ (ZeroFreeHalfPlane.Cone.lNeCard S n (centerInvariantNeNoneIffExists r k (polynomialInProof_3 r (r - k) k f))) (existsDetNatAbs S n ϖ r 0 f))
    (h0 : ∀ E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (existsDetNatAbs S n ϖ r 0 f E)) ≤ δ)
    {E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    dist (existsDetNatAbs S n ϖ r 0 f E) (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) ≤
      100 * (r + 1) * (δ + √(δ * (r * radius (entropyFiltration W E) + r * √((r + 1) * n * Real.log p) + r + 1))) := by
  have hsq := ArtinLSeries.FullImpl.distLeCone S hW hp hr hpr hn hϖ hf hδ coneInProof_46 h0 hE
  have hhk : radius (existsDetNatAbs S n ϖ r 0 f E) ≤ radius (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) +
      dist (existsDetNatAbs S n ϖ r 0 f E) (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) := by
    show dist (existsDetNatAbs S n ϖ r 0 f E) 0 ≤ dist (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) 0 +
      dist (existsDetNatAbs S n ϖ r 0 f E) (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E)
    linarith [dist_triangle (existsDetNatAbs S n ϖ r 0 f E) (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) 0]
  have hMle : radius (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) ≤ 6 * r * √((r + 1) * n * Real.log p) := by
    have h := ZeroFreeHalfPlane.Cone.sqrtBound_2 S (A := matrixInProof_55 r f) (fun α => ArtinLSeries.IsSaturatedImpl.matrixInProof_495 hf α)
      (ϱ := 6 * (r : ℝ≥0)) ?_ hE
    · simp only [Fintype.card_fin] at h
      push_cast at h
      exact h
    · intro α μ _
      simp only [matrixInProof_55]
      split_ifs
      · have h6Impl : 5 * r + (r - ((α : ℕ) + 0)) - ((α : ℕ) + 0 + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast h6Impl
      · positivity
  set d := dist (existsDetNatAbs S n ϖ r 0 f E) (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) with hd
  set M := radius (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) with hM
  set submoduleInProof_4 := radius (entropyFiltration W E) with hFn
  set R := √((r + 1) * n * Real.log p) with hR
  set G := (r : ℝ) * submoduleInProof_4 + r * R + r + 1 with hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hSubmoduleEqValueNonneg : 0 ≤ submoduleInProof_4 := RadialMetricAction.valueNonneg _
  have hR0Impl : 0 ≤ R := Real.sqrt_nonneg _
  have hd0Impl : 0 ≤ d := dist_nonneg
  have hG0Impl : 0 ≤ G := by positivity
  have ha0 : 0 ≤ 10 * ((r : ℝ) + 1) * δ := by positivity
  set a := 10 * ((r : ℝ) + 1) * δ with ha
  set b := a * (10 * r * submoduleInProof_4 + 2 * M + (r + 1) * δ) with hb
  have h1 : d ^ 2 ≤ a * d + b := by
    have := mul_le_mul_of_nonneg_left hhk ha0
    nlinarith
  have hs : 10 * r * submoduleInProof_4 + 2 * M + (r + 1) * δ ≤ 12 * G := by
    have : ((r : ℝ) + 1) * δ ≤ (r : ℝ) + 1 := by nlinarith
    have : 10 * (r : ℝ) * submoduleInProof_4 ≤ 12 * (r * submoduleInProof_4) := by nlinarith [mul_nonneg hr0 hSubmoduleEqValueNonneg]
    nlinarith [mul_nonneg hr0 hR0Impl]
  have hb0Impl : 0 ≤ b := by
    have : 0 ≤ M := RadialMetricAction.valueNonneg _
    positivity
  have hq : d ≤ a + √b := by
    by_contra hc
    push_neg at hc
    have hsbImpl := Real.sqrt_nonneg b
    have hsq2 := Real.sq_sqrt hb0Impl
    nlinarith [mul_pos (lt_of_le_of_lt (add_nonneg ha0 hsbImpl) hc) (sub_pos.2 hc),
      mul_nonneg hsbImpl (sub_nonneg.2 (le_trans (le_add_of_nonneg_left ha0) hc.le))]
  have hb' : b ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := by
    have e1 : b ≤ a * (12 * G) := mul_le_mul_of_nonneg_left hs ha0
    have e2 : 0 ≤ δ * G := mul_nonneg hδ hG0Impl
    have e3Impl : 120 * ((r : ℝ) + 1) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    calc b ≤ a * (12 * G) := e1
      _ = 120 * ((r : ℝ) + 1) * (δ * G) := by rw [ha]; ring
      _ ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := mul_le_mul_of_nonneg_right e3Impl e2
  have hsbImpl : √b ≤ 100 * ((r : ℝ) + 1) * √(δ * G) := by
    calc √b ≤ √((100 * ((r : ℝ) + 1)) ^ 2 * (δ * G)) := Real.sqrt_le_sqrt hb'
      _ = 100 * ((r : ℝ) + 1) * √(δ * G) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have haaImpl : a ≤ 100 * ((r : ℝ) + 1) * δ := by rw [ha]; nlinarith
  calc d ≤ a + √b := hq
    _ ≤ 100 * ((r : ℝ) + 1) * δ + 100 * ((r : ℝ) + 1) * √(δ * G) := add_le_add haaImpl hsbImpl
    _ = 100 * (r + 1) * (δ + √(δ * (r * submoduleInProof_4 + r * R + r + 1))) := by rw [hG]; ring

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
