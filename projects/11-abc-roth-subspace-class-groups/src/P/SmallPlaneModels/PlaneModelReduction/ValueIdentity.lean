import P.SmallPlaneModels.PlaneModelReduction.FoldlRange

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

omit [NumberField K] in
private lemma submonoidEndEqZero_4 (ι : K →+* AlgebraicNumbers) (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω) (a : 𝓞 K) :
    submonoidEnd_2.d ((((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact submonoidEnd_2.d.map_algebraMap _

omit [NumberField K] in
private lemma submonoidEndEqEval (ι : K →+* AlgebraicNumbers) (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω) (p : (𝓞 K)[X]) :
    submonoidEnd_2.d (eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) submonoidEnd_2.t p) =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) submonoidEnd_2.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, submonoidEnd_2.hOneIdentity_4,
      submonoidEndEqZero_4, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma sumMonomialIdentity (P Q : (𝓞 K)[X][X]) : sumMonomial_2 (P + Q) = sumMonomial_2 P + sumMonomial_2 Q := by
  unfold sumMonomial_2
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma sumMonomialEqMonomial (n : ℕ) (p : (𝓞 K)[X]) : sumMonomial_2 (monomial n p) =
    monomial n (derivative p) := by
  unfold sumMonomial_2
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma submonoidEndEqValue_2 (ι : K →+* AlgebraicNumbers) (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    submonoidEnd_2.d (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y P) =
        valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (sumMonomial_2 P) +
      valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (derivative P) * submonoidEnd_2.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [valueImpl, eval₂_add, map_add, sumMonomialIdentity] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [sumMonomialEqMonomial, derivative_monomial]
    simp only [valueImpl, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, submonoidEndEqEval,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma valueNeZero_224 (M : ModelInProof K δ Λ) (ι : K →+* AlgebraicNumbers) (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω) (y : Ω) :
    valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 submonoidEnd_2.transcendental
  simpa [valueImpl, aeval_def, eval₂_map, RingHom.comp_assoc] using h

theorem valueIdentity_11 (M : ModelInProof K δ Λ) (ι : K →+* AlgebraicNumbers) (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω) (y : Ω)
    (hM : M.FilterCondition ι submonoidEnd_2 y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.R) *
        submonoidEnd_2.d (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y A / valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y
            (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * submonoidEnd_2.d (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.R)) *
        (valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y A / valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y
            (.C M.Δ) ^ (k + 1)) =
      valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (sumMonomialDerivative M e c k A) /
        valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := valueImpl ((algebraMap AlgebraicNumbers Ω).comp ι) submonoidEnd_2.t y with logHeightLeFinrank
  have hD := valueNeZero_224 M ι submonoidEnd_2 y
  rw [← logHeightLeFinrank] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (sumMonomial_2 M.g) + ev (derivative M.g) * submonoidEnd_2.d y = 0 := by
    rw [logHeightLeFinrank, ← submonoidEndEqValue_2, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.normIdentity_2
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [logHeightLeFinrank, valueImpl, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * submonoidEnd_2.d y = - (ev M.B * ev (sumMonomial_2 M.g)) := by
    linear_combination ev M.B * h0 - submonoidEnd_2.d y * hB
  have hC : ∀ p : (𝓞 K)[X], submonoidEnd_2.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [logHeightLeFinrank, submonoidEndEqValue_2, derivative_C, sumMonomial_2]
    simp [valueImpl, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) submonoidEnd_2.t) y P :=
    fun _ => rfl
  have hValuationSubringEqLeOfLt : submonoidEnd_2.d y = -(ev M.B * ev (sumMonomial_2 M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have hdA : submonoidEnd_2.d (ev A) = ev (sumMonomial_2 A) + ev (derivative A) * submonoidEnd_2.d y := submonoidEndEqValue_2 ι submonoidEnd_2 y A
  rw [hE (sumMonomialDerivative M e c k A)]
  simp only [sumMonomialDerivative, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, hdA, hValuationSubringEqLeOfLt]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end ExplicitBounds.PlaneModelReduction
