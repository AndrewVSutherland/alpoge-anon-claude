module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open MvPolynomial

namespace AlgebraicNumbersPlaceCondition_4

theorem derivationEqElim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    derivationInProof_2 c x (X v) = Sum.elim c x v := by
  simp [derivationInProof_2]

theorem derivationEqMvPolynomial {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    derivationInProof_2 c x (C a) = a := by
  simp [derivationInProof_2]

theorem evalDistinct_8 {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          derivationInProof_2 c' x Q = (c' none * x (.inl none)) ^ K * derivationInProof_2 c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, derivationEqElim, derivationEqMvPolynomial, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨intermediateFieldAlgebraicClosure, hKpImpl⟩ := hp
    obtain ⟨subalgebraInProof_37, hKq⟩ := hq
    refine ⟨max intermediateFieldAlgebraicClosure subalgebraInProof_37, fun K hK => ?_⟩
    obtain ⟨ToRToRIdentityCondition, hQp⟩ := hKpImpl K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := hKq K ((le_max_right _ _).trans hK)
    refine ⟨ToRToRIdentityCondition + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hx]
      ring

theorem inlIdentity_69 {γ ι φ κ : Type} [Fintype κ] (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, derivationInProof_2 c' x (Q k) = (c' none * x (.inl none)) ^ K * derivationInProof_2 c t (P k) := by
  choose K₀ hK₀ using fun k => evalDistinct_8 (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem derivationIdentity_10 {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCondition γ ι ζ φ) (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : evalDerivation c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c t Θ q = derivationInProof_2 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = derivationInProof_2 c t (-𝒜.W.coeff 0) := by
    rw [evalDerivation, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, evalDerivation, Polynomial.eval₂_at_apply]

theorem mulIff_6 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u) (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem mulIffAdd {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d) (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mulIff_6 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end AlgebraicNumbersPlaceCondition_4

open AlgebraicNumbersPlaceCondition_4 in
theorem evalDistinctEval : NatDegreeDenCondition := by
  intro γ ι ζ φ _ _ 𝒜 A e hW
  classical
  obtain ⟨K₁, h₁⟩ := evalDistinct_8 (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := evalDistinct_8 (φ := φ) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0))
  obtain ⟨K₃, h₃⟩ := inlIdentity_69 (φ := φ) fun f => (𝒜.β f).eval (-𝒜.W.coeff 0)
  obtain ⟨mvPolynomialInProof_61, h₄⟩ := inlIdentity_69 (φ := φ) fun singleMembership : φ × ζ =>
    (𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)
  obtain ⟨icoInProof_12, h₅⟩ := inlIdentity_69 (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)
  set K := K₁ + K₂ + K₃ + mvPolynomialInProof_61 + icoInProof_12 with hK
  obtain ⟨mkSingle, hD⟩ := h₁ K (by omega)
  obtain ⟨polynomialMvPolynomial_6, hP⟩ := h₂ K (by omega)
  obtain ⟨mvPolynomialInProof_1023, hB⟩ := h₃ K (by omega)
  obtain ⟨subringZMod, hZImpl⟩ := h₄ K (by omega)
  obtain ⟨optionInProof_2, hE⟩ := h₅ K (by omega)
  refine ⟨(X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ A * optionInProof_2 f),
    X (.inl none) * X (.inr (.inl none)) * polynomialMvPolynomial_6 * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
      (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
      X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
          (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
          X (.inr (.inr (.inr 1)))) *
        (X (.inr (.inr (.inr 1))) *
            ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ A * optionInProof_2 f -
          X (.inr (.inr (.inr 0))) *
            ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ A * optionInProof_2 f))
      fun inlInr_146 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * (∏ f, mvPolynomialInProof_1023 f) *
          (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
          X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ A * optionInProof_2 f) *
        (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 inlInr_146.1 inlInr_146.2.1)) * subringZMod (inlInr_146.1, inlInr_146.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [map_mul, map_pow, derivationEqElim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := derivationIdentity_10 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, derivationInProof_2 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f s)) ^ A * optionInProof_2 f) =
        (c' none * x (.inl none)) ^ K *
          inrInl_2 A x (derivationInProof_2 c t 𝒜.D) (fun f => derivationInProof_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, derivationEqElim, Sum.elim_inr, hE R c' x c t hc hx, map_prod, inrInl_2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [oneLeExpExp, map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIff_6 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (mulIff_6 hu hD' (by ring)).mpr (hs f s i)

end Arithmetic.V.DegreeOneTransfer
