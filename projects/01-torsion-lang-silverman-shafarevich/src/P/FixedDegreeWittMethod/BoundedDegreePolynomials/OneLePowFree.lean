import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

private lemma boundedDegreeMvPolynomial_25 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma boundedDegreeMvPolynomial_40 {σ : Type} (n : ℕ) : Bounded n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma boundedDegreeSize {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact boundedDegreeMvPolynomial_40 n
  · exact boundedDegreeMvPolynomial_25 hn _

private lemma derivationIdentity_55 (hF : ArithmeticFixedDegreeCondition_3) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : derivationInProof_2 c x a = E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) := by
  have hEImpl : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [mul_comm]
    simpa [polynomialMvPolynomial_5, map_prod, map_pow] using hE
  have h := hF R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g) 0 E
    (derivationInProof_2 c x a) (fun _ => Nat.zero_le _) hEImpl
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [basicOpenEqPresheaf, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem oneLePowFree : CardConditionBoundedDegreeCondition_6 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr hNormLeX R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded ((g + 2) ^ 4) a → q (derivationInProof_2 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, derivationIdentity_55 hF P 𝓛 g c x E hE a⟩
  have existsNeZeroInjective : ∀ j f i, q (E * derivationInProof_2 c x (mvPolynomialBase P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (hNormLeX j f i).1, rfl⟩
  have mvPolynomialEqEval : ∀ j f i a, mvPolynomialBase P 𝓛 g j f i = basicOpenEqPresheaf P 𝓛 g 0 a → q (derivationInProof_2 c x a) :=
    fun j f i a h => ⟨_, (hNormLeX j f i).1, by rw [h]; exact derivationIdentity_55 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (boundedDegreeMvPolynomial_25 hpos _), fun k => free _ (boundedDegreeMvPolynomial_25 hpos _)⟩,
    fun a => ⟨free _ (boundedDegreeMvPolynomial_25 hpos _), free _ (boundedDegreeSize hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact mvPolynomialEqEval 0 f (.inl (.inl (.inl none))) _ rfl
  · exact existsNeZeroInjective 0 f _
  · exact existsNeZeroInjective 0 f _
  · exact existsNeZeroInjective _ f _
  · exact mvPolynomialEqEval 0 f (.inr none) _ rfl
  · exact mvPolynomialEqEval (j.getD 0) f (.inr (some q')) _ rfl

end Arithmetic.FixedDegree
