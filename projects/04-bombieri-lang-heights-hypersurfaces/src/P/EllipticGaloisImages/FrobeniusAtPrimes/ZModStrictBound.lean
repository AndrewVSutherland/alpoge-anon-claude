module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MatrixIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationLeOne
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsIntegralCoeff
public import P.EllipticGaloisImages.FrobeniusAtPrimes.AsIdealMembership

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix MvPolynomial
open scoped MatrixGroups

private def subringMvPolynomial_8 (σ : Type) : Subring (MvPolynomial σ ℂ) where
  carrier := {P | ∀ m, P.coeff m ∈ integralClosure ℤ ℂ}
  mul_mem' {P Q} hP hQ m := by
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hP _) (hQ _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  add_mem' {P Q} hP hQ m := by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact Subalgebra.add_mem _ (hP m) (hQ m)
  zero_mem' m := by
    rw [show (0 : MvPolynomial σ ℂ).coeff m = 0 by simp]
    exact Subalgebra.zero_mem _
  neg_mem' {P} hP m := by
    rw [coeff_neg]
    exact Subalgebra.neg_mem _ (hP m)

private theorem coeffCSubalgebraMem {σ : Type} {c : ℂ} (hc : IsIntegral ℤ c) :
    C c ∈ subringMvPolynomial_8 σ := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

private theorem mvPolynomialMembership_65 {σ : Type} (i : σ) :
    (X i : MvPolynomial σ ℂ) ∈ subringMvPolynomial_8 σ := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

private theorem bindMembership_8 {σ τ : Type} {f : σ → MvPolynomial τ ℂ}
    (hf : ∀ i, f i ∈ subringMvPolynomial_8 τ) {P : MvPolynomial σ ℂ} (hP : P ∈ subringMvPolynomial_8 σ) :
    bind₁ f P ∈ subringMvPolynomial_8 τ := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [bind₁_monomial]
  exact Subring.mul_mem _ (coeffCSubalgebraMem (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hf i) _)

private theorem matrixEqZero_151 (l : ℕ) (b : Option (Fin l)) : matrixInProof_134 l b 1 0 = 0 := by
  cases b <;> simp [matrixInProof_134]

private theorem ofComplexEqMatrix {l : ℕ} (hl : 0 < l) (b : Option (Fin l)) (τ : ℍ) :
    ((ofComplexInProof l b τ : ℍ) : ℂ) =
      (((matrixInProof_134 l b 0 0 : ℤ) : ℂ) * τ + ((matrixInProof_134 l b 0 1 : ℤ) : ℂ)) /
        ((matrixInProof_134 l b 1 1 : ℤ) : ℂ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases b with
  | none =>
    have himImpl : 0 < ((l : ℂ) * τ).im := by simpa using mul_pos hl' τ.im_pos
    simp only [ofComplexInProof, matrixInProof_134]
    rw [ofComplex_apply_of_im_pos himImpl]
    simp
  | some k =>
    have himImpl : 0 < (((τ : ℂ) + k.val) / l).im := by simpa using div_pos τ.im_pos hl'
    simp only [ofComplexInProof, matrixInProof_134]
    rw [ofComplex_apply_of_im_pos himImpl]
    simp

private theorem ofComplexIdentity_10 {l : ℕ} (hl : 0 < l) {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {γ : SL(2, ℤ)} {b : Option (Fin l)} (hAEqMatrix : A = γ.1 * matrixInProof_134 l b) (hArithmeticActionMemA : NullCondition A τ₀ τ₀) :
    γ • ofComplexInProof l b τ₀ = τ₀ := by
  set w := ofComplexInProof l b τ₀
  have hden : ((γ.1 1 0 : ℤ) : ℂ) * (w : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have himImpl := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, Complex.zero_im] at himImpl
    have h10Impl : γ.1 1 0 = 0 := by
      have := mul_eq_zero.1 himImpl
      rcases this with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 w.im_pos.ne'
    rw [h10Impl] at h
    have h11Impl : γ.1 1 1 = 0 := by simpa using h
    have hdetImpl := γ.2
    rw [Matrix.det_fin_two, h10Impl, h11Impl] at hdetImpl
    simp at hdetImpl
  have hd : ((matrixInProof_134 l b 1 1 : ℤ) : ℂ) ≠ 0 := by
    cases b <;> simp [matrixInProof_134, hl.ne']
  obtain ⟨_, hc⟩ := hArithmeticActionMemA
  have e : ∀ i j, A i j = ∑ k, γ.1 i k * matrixInProof_134 l b k j := fun i j => by
    rw [hAEqMatrix, Matrix.mul_apply]
  simp only [Fin.sum_univ_two] at e
  rw [e 0 0, e 0 1, e 1 0, e 1 1, matrixEqZero_151] at hc
  push_cast at hc
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, ofComplexEqMatrix hl]
  field_simp
  linear_combination hc

theorem zModStrictBound_3 (hT : KroneckerSymmetricSeparationData) {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p)
    (w' : HeightOneSpectrum (𝓞 M)) (bindInProof_9 : ((l : 𝓞 M)) ∈ w'.asIdeal) (τ₀ : ℍ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hArithmeticActionMemA : NullCondition A τ₀ τ₀)
    (k : Fin 3) (Ξ : (Fin 2 → ZMod p) → M)
    (powerSeriesCoeff_13 : ∀ v, v ≠ 0 → ιM (Ξ v) = corollariesInProof_2 k p * periodPair_2 k p v τ₀) :
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) - Ξ v ^ l) < 1) ∨
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) ^ l -
      Ξ ((l : ZMod p) • v)) < 1) := by
  obtain ⟨γ, b, hAEqMatrix⟩ := matrixIdentity_341 hl A hA
  have hj : IsIntegral ℤ (modularFormDiscriminant τ₀) := isIntegralInProof_23 hT hl hA hArithmeticActionMemA
  have hLogEqBy_36 : γ • ofComplexInProof l b τ₀ = τ₀ := ofComplexIdentity_10 hl.pos hAEqMatrix hArithmeticActionMemA
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hG
  have hModLtIdentity : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hlpImpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have hDetEqMatrix : G.det ≠ 0 := by
    have : G.det = (l : ZMod p) := by
      rw [hG, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
        ← RingHom.map_det, hA]
      simp
    rw [this]
    exact hModLtIdentity
  have hEqInProof_36 : ∀ v, v ≠ 0 → G.mulVec v ≠ 0 := fun v hvImpl h => hvImpl (eq_zero_of_mulVec_eq_zero hDetEqMatrix h)
  have hlv : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (l : ZMod p) • v ≠ 0 := fun v hvImpl => smul_ne_zero hModLtIdentity hvImpl
  set W : (Fin 2 → ZMod p) → ℂ := fun v => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p v τ₀ with hW
  have hIsIntegralIdentity_47 : ∀ v, v ≠ 0 → IsIntegral ℤ (W v) := fun v hvImpl =>
    isIntegralPeriodPair hT k p hj hvImpl
  have hIsIntegralIdentity_45 : ∀ v, v ≠ 0 → IsIntegral ℤ (Ξ v) := fun v hvImpl => by
    have : IsIntegral ℤ (ιM (Ξ v)) := by rw [powerSeriesCoeff_13 v hvImpl]; exact hIsIntegralIdentity_47 v hvImpl
    exact (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 this
  let O : (Fin 2 → ZMod p) → 𝓞 M := fun v => if hvImpl : v = 0 then 0 else ⟨Ξ v, hIsIntegralIdentity_45 v hvImpl⟩
  have hO : ∀ v, v ≠ 0 → algebraMap (𝓞 M) M (O v) = Ξ v := fun v hvImpl => by simp [O, hvImpl]; rfl
  let φ : 𝓞 M →+* ℂ := ιM.comp (algebraMap (𝓞 M) M)
  have hφ : ∀ v, v ≠ 0 → φ (O v) = W v := fun v hvImpl => by
    simp only [φ, RingHom.comp_apply]
    rw [hO v hvImpl, powerSeriesCoeff_13 v hvImpl]
  set s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0 with hs
  have hmem : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have key := asIdealMembership_5 hl w' bindInProof_9 s (fun a => O (G.mulVec a)) O
    (fun a => O ((l : ZMod p) • a)) ?_
  · have hvalImpl : ∀ r : 𝓞 M, r ∈ w'.asIdeal → w'.valuation M (algebraMap (𝓞 M) M r) < 1 := fun r hr =>
      (w'.valuation_lt_one_iff_mem r).2 hr
    have hmemImpl : ∀ v, v ≠ 0 → v ∈ s := fun v hvImpl => Finset.mem_filter.2 ⟨Finset.mem_univ _, hvImpl⟩
    rcases key with h | h
    · left
      intro v hvImpl
      have := hvalImpl _ (h v (hmemImpl v hvImpl))
      rwa [map_sub, map_pow, hO _ (hEqInProof_36 v hvImpl), hO v hvImpl] at this
    · right
      intro v hvImpl
      have := hvalImpl _ (h v (hmemImpl v hvImpl))
      rwa [map_sub, map_pow, hO _ (hEqInProof_36 v hvImpl), hO _ (hlv v hvImpl)] at this
  · intro m
    have hOneBound_36 : ¬ l ∣ 6 * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with h6Impl | hp
      · have : l ≤ 6 := Nat.le_of_dvd (by norm_num) h6Impl
        interval_cases l
        · omega
        · norm_num at hl
      · exact hlpImpl ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 hp)
    let f : Option (Fin 2 → ZMod p) → MvPolynomial (Fin 2 → ZMod p) ℂ :=
      fun o => o.elim (∑ a ∈ s, X a * C (W (G.mulVec a))) X
    have hf : ∀ o, f o ∈ subringMvPolynomial_8 _ := by
      rintro (_ | a)
      · exact Subring.sum_mem _ fun a ha => Subring.mul_mem _ (mvPolynomialMembership_65 a)
          (coeffCSubalgebraMem (hIsIntegralIdentity_47 _ (hEqInProof_36 a (hmem a ha))))
      · exact mvPolynomialMembership_65 a
    have hdivImpl : IsIntegral ℤ ((bind₁ f (mvPolynomialZMod_2 k p l τ₀)).coeff m / l) := by
      have hAlgebraMapNeZero : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      have hD' : mvPolynomialZMod_2 k p l τ₀ = C (l : ℂ) * (C (l : ℂ)⁻¹ * mvPolynomialZMod_2 k p l τ₀) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hAlgebraMapNeZero, C_1, one_mul]
      have hValuationIff_2 : C (l : ℂ)⁻¹ * mvPolynomialZMod_2 k p l τ₀ ∈ subringMvPolynomial_8 _ := fun m' => by
        rw [coeff_C_mul, inv_mul_eq_div]
        exact isIntegralCoeff hT k p l hl hOneBound_36 hj m'
      rw [hD', map_mul, bind₁_C_right, coeff_C_mul, mul_div_cancel_left₀ _ hAlgebraMapNeZero]
      exact bindMembership_8 hf hValuationIff_2 m
    have eD : bind₁ f (mvPolynomialZMod_2 k p l τ₀) = 0 - (f none - ∑ a ∈ s, X a * C (W a ^ l)) *
        (f none ^ l - ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a))) := by
      rw [mvPolynomialZMod_2]
      simp only [map_sub, map_mul, map_prod, map_sum, map_pow, bind₁_X_right, bind₁_C_right]
      have hZModEqBy_13 : G = γ.1.map ((↑) : ℤ → ZMod p) * (matrixInProof_134 l b).map ((↑) : ℤ → ZMod p) := by
        rw [hG, hAEqMatrix]
        exact Matrix.map_mul (f := Int.castRingHom (ZMod p))
      rw [Finset.prod_eq_zero (Finset.mem_univ b) ?_]
      · simp only [f, Option.elim, W, C_mul, hs]
      · rw [sub_eq_zero]
        simp only [f, Option.elim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← C_mul]
        congr 2
        have := hT.symmetricInProof k p γ ((matrixInProof_134 l b).map ((↑) : ℤ → ZMod p) *ᵥ a) (ofComplexInProof l b τ₀)
        rw [hLogEqBy_36, Matrix.mulVec_mulVec, ← hZModEqBy_13] at this
        change (corollariesInProof_2 k p : ℂ) * periodPair_2 k p (G *ᵥ a) τ₀ = _
        rw [this]
    change ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m ∈ w'.asIdeal
    have hsub : MvPolynomial.map φ ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) *
        ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l - ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))) =
        -(bind₁ f (mvPolynomialZMod_2 k p l τ₀)) := by
      rw [eD]
      simp only [map_mul, map_sub, map_sum, map_pow, map_X, map_C, zero_sub, neg_neg]
      have e2 : ∑ x ∈ s, X x * C (φ (O (G *ᵥ x))) = f none := by
        change _ = ∑ a ∈ s, X a * C (W (G *ᵥ a))
        exact Finset.sum_congr rfl fun a ha => by rw [hφ _ (hEqInProof_36 a (hmem a ha))]
      have e1 : ∑ x ∈ s, X x * (C (φ (O (G *ᵥ x))) - C (φ (O x)) ^ l) =
          f none - ∑ x ∈ s, X x * C (W x) ^ l := by
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by rw [hφ a (hmem a ha), mul_sub]
      have e3Impl : ∑ x ∈ s, X x ^ l * C (φ (O ((l : ZMod p) • x))) =
          ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a)) :=
        Finset.sum_congr rfl fun a ha => by rw [hφ _ (hlv a (hmem a ha))]
      rw [e1, e2, e3Impl]
    set c := ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m with hc
    have hφc : φ c = -(bind₁ f (mvPolynomialZMod_2 k p l τ₀)).coeff m := by
      rw [hc, ← MvPolynomial.coeff_map, hsub, coeff_neg]
    have hAlgebraMapNeZero : (l : M) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hint : IsIntegral ℤ (algebraMap (𝓞 M) M c / l) := by
      rw [← isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective]
      have : ιM.toIntAlgHom (algebraMap (𝓞 M) M c / l) =
          -((bind₁ f (mvPolynomialZMod_2 k p l τ₀)).coeff m / l) := by
        rw [RingHom.toIntAlgHom_apply, map_div₀, map_natCast, ← neg_div]
        rw [← hφc]
        rfl
      rw [this]
      exact hdivImpl.neg
    let d : 𝓞 M := ⟨algebraMap (𝓞 M) M c / l, hint⟩
    have hd : algebraMap (𝓞 M) M d = algebraMap (𝓞 M) M c / l := rfl
    have hclImpl : c = (l : 𝓞 M) * d := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 M) M c = algebraMap (𝓞 M) M ((l : 𝓞 M) * d)
      rw [map_mul, map_natCast, hd]
      field_simp
    rw [hclImpl]
    exact Ideal.mul_mem_right _ _ bindInProof_9

end Corollaries
