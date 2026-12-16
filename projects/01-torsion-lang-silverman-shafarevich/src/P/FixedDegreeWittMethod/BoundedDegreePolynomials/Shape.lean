import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace CardConditionEvalCondition_3
variable {s r : ℕ} {φ γ F : Type}

theorem unfoldLe_5 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_3 j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold polyInProof_3
  split_ifs <;> simp [derivationInProof_2, algHomLiftEquiv]

theorem valuationIdentityIdentity_39 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (valuationIdentity_2 a) = z.u a := by
  simp [valuationIdentity_2, derivationInProof_2, algHomLiftEquiv]

theorem sizeIdentity_9 [CommRing F] (c : γ → F) (z : IterateClass s r φ F) (hvImpl : z.v false = 1) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (size a) = z.v a := by
  cases a <;> simp [size, derivationInProof_2, algHomLiftEquiv, hvImpl]

theorem unfoldEqInProof_10 [CommRing F] (c : γ → F) (P : ShapeKindData s r φ) (z : IterateClass s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_2 P j f i) = z.y j f (none, i) := by
  unfold polyInProof_2
  split_ifs with hk
  · simp [derivationInProof_2, algHomLiftEquiv]
  · simp [h hk]

variable [DecidableEq φ]

theorem powIdentity_21 [Fintype φ] {R : Type} [CommMonoid R] (E : ArithmeticFixedDegreeCarrier_2 s r φ → R)
    (a : ArithmeticFixedDegreeCarrier_2 s r φ) : ∏ i, E i ^ derivativeEqHahnSeries a 1 i = E a := by
  simp [derivativeEqHahnSeries, pow_ite]

theorem prodEqShape [Fintype φ] {R : Type} [CommMonoid R] (P : ShapeKindData s r φ)
    (E : ArithmeticFixedDegreeCarrier_2 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ inrInlShape_2 P j f i = E (inrInl_6 (P.shape f).real) * ∏ k, E (inrInl_16 j f k) := by
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [powIdentity_21, Finset.prod_comm]
  simp only [powIdentity_21]

theorem addBound_136 [Fintype φ] (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ) (i : ArithmeticFixedDegreeCarrier_2 s r φ) :
    inrInlShape_2 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : ArithmeticFixedDegreeCarrier_2 s r φ, derivativeEqHahnSeries a 1 b ≤ 1 := fun a b => by
    unfold derivativeEqHahnSeries; split_ifs <;> omega
  calc inrInlShape_2 P j f i
      = derivativeEqHahnSeries (inrInl_6 (P.shape f).real) 1 i + ∑ k, derivativeEqHahnSeries (inrInl_16 j f k) 1 i := by
        simp [inrInlShape_2, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end CardConditionEvalCondition_3

open CardConditionEvalCondition_3 in
theorem shapeInProof : CardConditionEvalCondition_3 := by
  intro hF hLinearIndependentGt hJImpl hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z elimSym_2 hU hjacImpl ev δ j f l i
  have hδ : δ ≠ 0 := hD hLinearIndependentGt hJImpl s r D W T θ e t g φ P 𝓛 hS F c z hU hjacImpl
  obtain ⟨hvImpl, hElimIdentity_2⟩ := elimSym_2
  obtain ⟨-, -, hj⟩ := hElimIdentity_2 f
  obtain ⟨hradImpl, htriImpl, hfr, -⟩ := hj j
  obtain ⟨-, hUuImpl, hPullEqCover⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let matrixInProof_20 : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let matrixInProof_19 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (hLinearIndependentGt s r φ 𝓛.γ F P c (algHomLiftEquiv z) z fun l k => by
    simp [polyInProof, derivationInProof_2, algHomLiftEquiv]).1 j
  have hM : (matrixPoly P 𝓛 j f).map ev = matrixInProof_19 * matrixInProof_20 := by
    ext l k
    simp only [Matrix.map_apply, matrixPoly, map_mul, map_pow, valuationIdentityIdentity_39, sizeIdentity_9 c z hvImpl,
      hframe, Matrix.mul_apply, Matrix.of_apply, matrixInProof_19, matrixInProof_20, ev]
    exact hfr l k
  have hB : (matrixPoly_2 𝓛 j f).map ev = matrixInProof_20 := by
    ext i k
    simp only [Matrix.map_apply, matrixPoly_2, Matrix.of_apply, ev, unfoldLe_5, matrixInProof_20]
    split_ifs with hik
    · rfl
    · exact (htriImpl (i, k) (lt_of_not_ge hik)).symm
  have hdetImpl : matrixInProof_20.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => htriImpl (i, k) hki
  have hadj := RingHom.map_adjugate ev (matrixPoly_2 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate).map ev = matrixInProof_20.det • matrixInProof_19 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (polyInProof_13 P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [polyInProof_13, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      unfoldEqInProof_10 c P z j f i (hradImpl · i), unfoldLe_5, le_refl, ite_true]
    simp only [Matrix.smul_apply, matrixInProof_19, Matrix.of_apply, hdetImpl, smul_eq_mul]
    ring
  have hN : ∀ k, inrInlShape_2 P j f k ≤ kindInProof g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := addBound_136 P j f k
    unfold kindInProof
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (polyInProof_4 P 𝓛 k) ^ kindInProof g = 1 := by
    have hPolyIdentity : δ = ∏ k, ev (polyInProof_4 P 𝓛 k) ^ kindInProof g := by
      simp only [δ, ev, polynomialMvPolynomial_5, map_prod, map_pow]
    rw [← hPolyIdentity]
    exact inv_mul_cancel₀ hδ
  have hValuationIdentity := hF F _ (fun k => ev (polyInProof_4 P 𝓛 k)) (kindInProof g) (inrInlShape_2 P j f) δ⁻¹
    (ev (polyInProof_13 P 𝓛 j f l i)) hN hinv
  rw [prodEqShape, hnum] at hValuationIdentity
  have hdiag : ∀ k, ev (polyInProof_4 P 𝓛 (inrInl_16 j f k)) = z.b j f (k, k) := fun k => by
    simp [polyInProof_4, inrInl_16, ev, unfoldLe_5]
  have hunif : ev (polyInProof_4 P 𝓛 (inrInl_6 (P.shape f).real)) = u := by
    simp [polyInProof_4, inrInl_6, ev, valuationIdentityIdentity_39, u, κ]
  simp only [hdiag, hunif] at hValuationIdentity
  have hNeInProof : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (hUuImpl _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (hPullEqCover j).2 f k)
  show ev (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i)) / δ = _
  have logHeightLeFinrank : ev (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i)) =
      ev (polyInProof_13 P 𝓛 j f l i) * ∏ k, ev (polyInProof_4 P 𝓛 k) ^ (kindInProof g - inrInlShape_2 P j f k) := by
    simp [basicOpenEqPresheaf, ev]
  rw [div_eq_inv_mul, logHeightLeFinrank, hnum]
  apply mul_right_cancel₀ hNeInProof
  linear_combination hValuationIdentity

end Arithmetic.FixedDegree
