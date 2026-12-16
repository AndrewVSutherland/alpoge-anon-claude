import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V SumAssocPolyTheory

namespace CardConditionDerivationCondition_2

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem powIdentity_21 {α : Type} [CommMonoid α] (F : ArithmeticFixedDegreeCarrier_2 s r φ → α) (a : ArithmeticFixedDegreeCarrier_2 s r φ)
    (n : ℕ) : ∏ x, F x ^ derivativeEqHahnSeries a n x = F a ^ n := by
  simp [derivativeEqHahnSeries, pow_ite]

theorem prodEqShape {α : Type} [CommMonoid α] (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ)
    (F : ArithmeticFixedDegreeCarrier_2 s r φ → α) :
    ∏ x, F x ^ inrInlShape_2 P j f x = F (inrInl_6 (P.shape f).real) * ∏ i, F (inrInl_16 j f i) := by
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, powIdentity_21]
  rw [Finset.prod_comm]
  simp only [powIdentity_21, pow_one]

omit [Fintype φ] in
theorem addBound_136 (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ) (x : ArithmeticFixedDegreeCarrier_2 s r φ) :
    inrInlShape_2 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : ArithmeticFixedDegreeCarrier_2 s r φ, derivativeEqHahnSeries a 1 x ≤ 1 := fun a => by
    unfold derivativeEqHahnSeries; split_ifs <;> simp
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end CardConditionDerivationCondition_2

open CardConditionDerivationCondition_2 in
theorem dsimpHk : CardConditionDerivationCondition_2 := by
  intro hIsFractionRingEqHB hLinearIndependentGt s r D W T θ e t g φ _ _ P 𝓛 hsetImpl R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_2 P j f i)) = 0
    simp [basicOpenEqPresheaf, polyInProof_2, hk']
  · show derivationInProof_2 c x (polyInProof_3 j f q) = 0
    simp [polyInProof_3, not_le.mpr hq]
  set F : ArithmeticFixedDegreeCarrier_2 s r φ → R := fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)
  have hE : E * ∏ i, F i ^ kindInProof g = 1 := by
    rw [← hden, mul_comm]
    simp [polynomialMvPolynomial_5, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := hsetImpl; omega
  have hk : ∀ i, inrInlShape_2 P j f i ≤ kindInProof g := fun i =>
    (addBound_136 P j f i).trans (by unfold kindInProof; nlinarith)
  have hfr : ∀ (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) a,
      derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g k a) = derivationInProof_2 c x a * ∏ i, F i ^ (kindInProof g - k i) := by
    intro k a
    simp only [basicOpenEqPresheaf, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (matrixPoly_2 𝓛 j f).map (derivationInProof_2 c x)
  set M := (matrixPoly P 𝓛 j f).map (derivationInProof_2 c x)
  have hdetImpl : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show derivationInProof_2 c x (polyInProof_3 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [polyInProof_3, hki']
  have hProdEqDerivation : ∏ i, F i ^ inrInlShape_2 P j f i = derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * B.det := by
    rw [prodEqShape, hdetImpl]; rfl
  set w := E * ∏ i, F i ^ (kindInProof g - inrInlShape_2 P j f i) with hw
  have hwu : w * (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * B.det) = 1 := by
    have := hIsFractionRingEqHB R (ArithmeticFixedDegreeCarrier_2 s r φ) F (kindInProof g) (inrInlShape_2 P j f) E 1 hk hE
    rwa [one_mul, hProdEqDerivation] at this
  have hCoeffEqMulPos : (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate).map (derivationInProof_2 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (derivationInProof_2 c x) _
  have hcol : ∀ i, derivationInProof_2 c x (polyInProof_13 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i) * B.det := by
    intro i
    rw [polyInProof_13, map_sub, map_mul, map_mul, map_intCast, map_prod, hdetImpl, ← hCoeffEqMulPos]
    rfl
  have hY : ∀ i, E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i)) =
      w * derivationInProof_2 c x (polyInProof_13 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have hradImpl : ∀ i, E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_2 P j f i)) =
      derivationInProof_2 c x (polyInProof_2 P j f i) := by
    intro i
    have := hIsFractionRingEqHB R (ArithmeticFixedDegreeCarrier_2 s r φ) F (kindInProof g) 0 E (derivationInProof_2 c x (polyInProof_2 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have hDerivationIdentity_10 : M l k = derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * derivationInProof_2 c x (size (P.shape f).real) ^
      P.σ j k * P.fieldIdentity (derivationCoord P 𝓛 D W T e t g c x E) j l k := by
    show derivationInProof_2 c x (matrixPoly P 𝓛 j f l k) = _
    simp only [matrixPoly, map_mul, map_pow]
    rw [(hLinearIndependentGt s r φ 𝓛.γ R P c x (derivationCoord P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * derivationInProof_2 c x (size (P.shape f).real) ^ P.σ j k *
      P.fieldIdentity (derivationCoord P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) *
      (E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_2 P j f i)))) * B i k
  simp only [hY, hradImpl, hcol, ← hDerivationIdentity_10]
  have key : ∀ i, (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i) * B.det)) +
      ((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i)) * B i k =
      derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end Arithmetic.FixedDegree
