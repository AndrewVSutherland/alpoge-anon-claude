module
public import P.AbcRelativeForms.MinimalPolynomialModels.MinpolyIsRoot

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide

theorem mulBoundInProof_217 {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem mvPolynomialIdentity_210 {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all

theorem mvPolynomialLeSupportCoeff_3 {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (supportCoeff P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, supportCoeff, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : ∑ i ∈ d.support, d i ≤ a := (MvPolynomial.le_totalDegree hd).trans hP
  have hc : ∀ c : ℤ, ‖algebraMap ℤ ℂ c‖ = (c.natAbs : ℝ) := fun c => by
    simp [Nat.cast_natAbs]
  rw [norm_mul, norm_prod, hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by
      gcongr with i
      exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR hd'

namespace DerivationMvPolynomialCondition
variable {X a b s : ℕ} {y y' : integralClosureIntermediateField s}

theorem mono (h : DerivationMvPolynomialCondition X a y) (hX : 2 ≤ X) (hab : a ≤ b) : DerivationMvPolynomialCondition X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [mulBoundInProof_217 hX hr]) hab)

theorem existsCharZeroIsAlgClosed (h : DerivationMvPolynomialCondition X b y) : DerivationMvPolynomialCondition X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht

theorem add (h : DerivationMvPolynomialCondition X a y) (h' : DerivationMvPolynomialCondition X b y') (hX : 2 ≤ X) : DerivationMvPolynomialCondition X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := mulBoundInProof_217 hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have e3Impl := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : DerivationMvPolynomialCondition X a y) (h' : DerivationMvPolynomialCondition X b y') : DerivationMvPolynomialCondition X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem derivationInProof_64 (hX : 2 ≤ X) {P : mvPolynomialFractionRing_2 s} (hP : MatrixDerivationCondition X b P) : DerivationMvPolynomialCondition X b (derivationInProof_4 P) := by
  intro χ r hr ht
  rw [show χ (derivationInProof_4 P) = _ from mvPolynomialIdentity_210 (χ.comp derivationInProof_4) P]
  refine (mvPolynomialLeSupportCoeff_3 P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem mvPolynomialAeval_36 (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → integralClosureIntermediateField s} (hP : MatrixDerivationCondition X a P)
    (hvImpl : ∀ i, DerivationMvPolynomialCondition X b (v i)) : DerivationMvPolynomialCondition X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [mulBoundInProof_217 hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using mvPolynomialIdentity_210 (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (mvPolynomialLeSupportCoeff_3 P _ hR (fun i => hvImpl i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have hOneStrictBound_4 : (supportCoeff P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (supportCoeff P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right hOneStrictBound_4 (pow_nonneg (by linarith) _)

theorem restrictScalarsIntegralClosure (h : DerivationMvPolynomialCondition X b y) (φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgebraicClosure s] algebraicClosureIntegralClosure s) (hφ : IsIntegral (mvPolynomialFractionRing_2 s) (φ y)) :
    DerivationMvPolynomialCondition X b (⟨φ y, hφ⟩ : integralClosureIntermediateField s) := by
  intro χ r hr ht
  let f : integralClosureIntermediateField s →ₐ[mvPolynomialFractionRing_2 s] algebraicClosureIntegralClosure s :=
    ((φ : algebraicClosureIntegralClosure s →ₐ[fractionRingAlgebraicClosure s] algebraicClosureIntegralClosure s).restrictScalars (mvPolynomialFractionRing_2 s)).comp
      (integralClosure (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s)).val
  let ψ : integralClosureIntermediateField s →ₐ[mvPolynomialFractionRing_2 s] integralClosureIntermediateField s := f.codRestrict (integralClosure (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s)) fun w =>
    IsIntegral.map ((φ : algebraicClosureIntegralClosure s →ₐ[fractionRingAlgebraicClosure s] algebraicClosureIntegralClosure s).restrictScalars (mvPolynomialFractionRing_2 s)) w.2
  have hψ : ∀ p, ψ (derivationInProof_4 p) = derivationInProof_4 p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : integralClosureIntermediateField s →+* integralClosureIntermediateField s)) r hr fun i => by
    show ‖χ (ψ (derivationInProof_4 (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this

end DerivationMvPolynomialCondition

theorem finrankBoundFinrankNonneg : MaxDerivationCondition := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.existsCharZeroIsAlgClosed, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => DerivationMvPolynomialCondition.derivationInProof_64 hX hP, fun ι P v hP hvImpl => DerivationMvPolynomialCondition.mvPolynomialAeval_36 hX hP hvImpl,
    fun φ hφ h => h.restrictScalarsIntegralClosure φ hφ⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
