module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition
public import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

theorem castNeZeroOutEq_2 (i : Fin 2) : natDegreeBound p (comapIffValuation i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]

theorem oneIdentity_215 (i : Fin 2) : natDegreeBound p (comapIffValuation i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)

theorem powMemSubmoduleDep_9 (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (comapIffValuation i 0) ^ k : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent) ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (k * (arithmeticRoth_51 a b i / p)) := by
  have h := powMemDep_2 (SupportMonomialSubsetWeightTheory.depMembership_12 (p := p) (K := intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (comapIffValuation i 0)) k
  rw [castNeZeroOutEq_2, mul_one_div] at h
  exact h

theorem submoduleDepMembership_27 (a b : ℕ) (i : Fin 2) :
    (X (comapIffValuation i 1) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent) ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (arithmeticRoth_51 a b i) := by
  have h := SupportMonomialSubsetWeightTheory.depMembership_12 (p := p) (K := intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (comapIffValuation i 1)
  rw [oneIdentity_215, mul_one] at h
  exact h

theorem submoduleDepMembership_31 {a b w : ℕ} {f : intermediateFieldFrame p} (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) :
    lo p f ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (Arithmetic.Roth.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [Arithmetic.Roth.wt]
  have hmonImpl : lo p (monomial m (f.coeff m)) = f.coeff m • (X (comapIffValuation 0 0) ^ m 0 * X (comapIffValuation 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [hmonImpl]
  refine Submodule.smul_mem _ _ ?_
  have h := mulMemDep_3 (powMemSubmoduleDep_9 p a b 0 (m 0)) (powMemSubmoduleDep_9 p a b 1 (m 1))
  have e0 : arithmeticRoth_51 a b 0 = (a : ℝ) := rfl
  have e1 : arithmeticRoth_51 a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (arithmeticRoth_51 a b 0 / p) + (m 1 : ℝ) * (arithmeticRoth_51 a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h

theorem submoduleDepMembership_34 (a b : ℕ) : arithmeticRoth p a b ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (comapIffValuation i 0) ^ p * X (comapIffValuation j 1) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent) ∈
      submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (arithmeticRoth_51 a b i + arithmeticRoth_51 a b j) := by
    intro i j
    have h := mulMemDep_3 (powMemSubmoduleDep_9 p a b i p) (submoduleDepMembership_27 p a b j)
    have hd : arithmeticRoth_51 a b i + arithmeticRoth_51 a b j = (p : ℝ) * (arithmeticRoth_51 a b i / p) + arithmeticRoth_51 a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = arithmeticRoth_51 a b 1 + arithmeticRoth_51 a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = arithmeticRoth_51 a b 0 + arithmeticRoth_51 a b 1 := rfl
  unfold arithmeticRoth
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)

theorem supIdentityIdentity_32 (a b : ℕ) (f : intermediateFieldFrame p) : supIdentity p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (arithmeticRoth p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl

theorem algMemSubmoduleDep {a b E : ℕ} {Q : submoduleBinaryPolynomial p} (hQ : CoeffIsWeightedHomogeneousCondition p a b E Q) :
    supIdentity p a b Q ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (arithmeticRoth p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := mulMemDep_3 (submoduleDepMembership_31 p (hQ i).1) (powMemDep_2 (submoduleDepMembership_34 p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1

end

theorem mvPolynomialIsWeightedHomogeneous {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])

theorem pderivGtSingle {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem expandIsWeightedHomogeneous (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

private theorem isWeightedHomogeneous_10 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (mvPolynomialInProof_232 p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := expandIsWeightedHomogeneous p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : mvPolynomialInProof_232 p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold mvPolynomialInProof_232
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

section
variable (p : ℕ) [Fact p.Prime]

theorem coeffMemSubmoduleDep_20 (isWeightedHomogeneous_37 : PrimeMvPolynomialCondition_7) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) :
    (wittVectorSubfield_4 p Φ).coeff 0 ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) ((δ : ℝ) / p) := by
  rw [isWeightedHomogeneous_37 p Φ]
  exact submoduleDepMembership_31 p (mvPolynomialIsWeightedHomogeneous _ hΦ)

theorem coeffMemSubmoduleDep_17 (xMulPderivMonomial : PrimeMvPolynomialCondition_27) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) :
    (wittVectorSubfield_4 p Φ).coeff 1 ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hahnSeries_8 : (castRingHomInProof p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := mvPolynomialIsWeightedHomogeneous _ hΦ
  have htermImpl : ∀ i : Fin 2, Arithmetic.Roth.wt a b i ≤ δ →
      lo p (pderiv i (castRingHomInProof p Φ)) ^ p * X (comapIffValuation i 1) ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (δ : ℝ) := by
    intro i hi
    have h := mulMemDep_3 (powMemDep_2 (submoduleDepMembership_31 p (pderivGtSingle hahnSeries_8 i)) p)
      (submoduleDepMembership_27 p a b i)
    have hwi : arithmeticRoth_51 a b i = (Arithmetic.Roth.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - Arithmetic.Roth.wt a b i : ℕ) : ℝ) / p) + arithmeticRoth_51 a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (castRingHomMvPolynomial p Φ) ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (δ : ℝ) := by
    have h := submoduleDepMembership_31 p (mvPolynomialIsWeightedHomogeneous (Int.castRingHom (intermediateFieldAlgebraicClosure p)) (isWeightedHomogeneous_10 p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [xMulPderivMonomial p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (htermImpl 0 ha) (htermImpl 1 hb)) hc

theorem polynomialIdentity_135 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : intermediateFieldFrame p, polynomialAlgebraMap p a b l m Ψ = Polynomial.C (ContainsSpecialLinearCardCondition_3 p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  haveI : CharP (intermediateFieldFrame p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (intermediateFieldAlgebraicClosure p)) p
  refine ⟨C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Ψ) -
    C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) c) : intermediateFieldFrame p) ^ p = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : ContainsSpecialLinearCardCondition_3 p l m Ψ ^ p = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * pderiv 0 (castRingHomInProof p Ψ) ^ p +
      C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * pderiv 1 (castRingHomInProof p Ψ) ^ p := by
    unfold ContainsSpecialLinearCardCondition_3
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [polynomialAlgebraMap, polynomialPderiv, polynomialPderiv_2, map_add, map_sub, map_mul, map_neg]
  ring

theorem depIdentity_4 (i : Fin 2) : grpOver p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (X i) = X (comapIffValuation i 0) ^ p := by
  rw [grpOver, aeval_X]
  show (aevalIdentity p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) i).coeff 0 ^ p ^ 1 = X (comapIffValuation i 0) ^ p
  rw [pow_one]
  rfl

private theorem arithmeticRothEq (i : Fin 2) : lo p (X i) = X (comapIffValuation i 0) := rename_X _ _

theorem supIdentityEqRange (isWeightedHomogeneous_45 : PrimeIsUnitCondition_3) (isWeightedHomogeneous_46 : PrimeIsRelPrimeCondition) (rangeCondition_10 : RangeCondition_2) (isWeightedHomogeneous_43 : PrimeMvPolynomialCondition_26)
    (isWeightedHomogeneous_37 : PrimeMvPolynomialCondition_7) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : submoduleBinaryPolynomial p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (ContainsSpecialLinearCardCondition_3 p l m Φ) (castRingHomInProof p Φ)) (hI : IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p Φ) (polynomialAlgebraMap p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent, lo p ((ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) ^ T) * supIdentity p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((wittVectorSubfield_4 p Φ).coeff 0 ^ p) ^ (ν - j) * (wittVectorSubfield_4 p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, hvImpl⟩ := polynomialIdentity_135 p a b l m Φ
  rw [hvImpl] at hI
  obtain ⟨c, hc, -⟩ := isWeightedHomogeneous_45 p a b 0 T 0 (ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) v Q hT
  have hdivImpl := isWeightedHomogeneous_46 p a b (p * ν) T (castRingHomInProof p Φ) (ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : intermediateFieldFrame p, j ≤ T → c j = castRingHomInProof p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := hdivImpl j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := isWeightedHomogeneous_43 p a b δ Φ hΦ
  have hom : supIdentity p a b (Polynomial.C (ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * C (b : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 1 0) ^ p -
          C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * C (a : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 0 0) ^ p) * (wittVectorSubfield_4 p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * C (δ : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 0 1) -
          C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * C (δ : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 1 1)) * (wittVectorSubfield_4 p Φ).coeff 0 ^ p := by
    rw [← hvImpl, polynomialAlgebraMap, map_sub, map_mul, map_mul, hX, hY, supIdentityIdentity_32, supIdentityIdentity_32]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := rangeCondition_10 (idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent) ((wittVectorSubfield_4 p Φ).coeff 0 ^ p) ((wittVectorSubfield_4 p Φ).coeff 1)
    (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * C (b : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 1 0) ^ p -
      C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * C (a : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 0 0) ^ p)
    (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * C (δ : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 0 1) -
      C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * C (δ : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 1 1)) ν T (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← supIdentityIdentity_32 p a b ((ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) ^ T), ← map_mul (supIdentity p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjT : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((wittVectorSubfield_4 p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j hjT, map_mul, map_pow, ← isWeightedHomogeneous_37 p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, supIdentityIdentity_32, hom, hcj]

end

theorem hgoodCastNeZero (dvdMulOfDvdRight : MvPolynomialDataCondition_2) (isWeightedHomogeneous_45 : PrimeIsUnitCondition_3) (isWeightedHomogeneous_46 : PrimeIsRelPrimeCondition) (rangeCondition_10 : RangeCondition_2) (memWeightedHomogeneousSubmodule : MatrixDetCondition_8) (memWeightedHomogeneousSubmodule_4 : PrimeMvPolynomialCondition_19) (isWeightedHomogeneous_43 : PrimeMvPolynomialCondition_26) (isWeightedHomogeneous_37 : PrimeMvPolynomialCondition_7) (xMulPderivMonomial : PrimeMvPolynomialCondition_27) (memWeightedHomogeneousSubmodule_2 : PrimeSubmoduleDepCondition_6) (memWeightedHomogeneousSubmodule_3 : PrimeSupIdentityCondition) (isWeightedHomogeneous_47 : PrimeMvPolynomialCondition_37) : PrimeMvPolynomialCondition_18 := by
  intro p _ a b δ ν E T Φ Q hΦ hgood hν sqrtInProof_32 hT hEqInProof_35 hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have integerInProof_21 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have hbig := hΦ.factorialBound
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    memWeightedHomogeneousSubmodule_4 p a b δ Φ hΦ hgood integerInProof_21
  obtain ⟨A₁, h₁⟩ := supIdentityEqRange p isWeightedHomogeneous_45 isWeightedHomogeneous_46 rangeCondition_10 isWeightedHomogeneous_43 isWeightedHomogeneous_37 l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := supIdentityEqRange p isWeightedHomogeneous_45 isWeightedHomogeneous_46 rangeCondition_10 isWeightedHomogeneous_43 isWeightedHomogeneous_37 l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ Arithmetic.Roth.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < Arithmetic.Roth.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have e3Impl : p * (2 * δ * T) ≤ Arithmetic.Roth.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have e4 : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := memWeightedHomogeneousSubmodule p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.isRelPrimeBind hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : grpOver p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (X i) ^ (2 * δ * T) * supIdentity p a b Q = ∑ j ∈ Finset.range (ν + 1),
      ((wittVectorSubfield_4 p Φ).coeff 0 ^ (p * (ν - j)) * (wittVectorSubfield_4 p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [depIdentity_4, ← pow_mul, ← arithmeticRothEq p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have mvPowerSeriesConstantCoeff_4 := coeffMemSubmoduleDep_20 p isWeightedHomogeneous_37 hΦ.iso
  have castAddCard := coeffMemSubmoduleDep_17 p xMulPderivMonomial (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have finiteDimensionalInProof_43 : grpOver p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (X i) ^ (2 * δ * T) * supIdentity p a b Q ∈
      submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (((2 * δ * T : ℕ) : ℝ) * arithmeticRoth_51 a b i + (E : ℝ) / p) := by
    refine mulMemDep_3 ?_ (algMemSubmoduleDep p hiso)
    rw [depIdentity_4, ← pow_mul]
    have h := powMemSubmoduleDep_9 p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * arithmeticRoth_51 a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (arithmeticRoth_51 a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (wittVectorSubfield_4 p Φ).coeff 0 ^ (p * (ν - j)) * (wittVectorSubfield_4 p Φ).coeff 1 ^ j ∈
      submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => mulMemDep_3 (powMemDep_2 mvPowerSeriesConstantCoeff_4 _) (powMemDep_2 castAddCard _)
  obtain ⟨A', hHAArithmeticRoth, hA'⟩ := memWeightedHomogeneousSubmodule_2 p (arithmeticRoth_51 a b) ν _
    (fun j => (wittVectorSubfield_4 p Φ).coeff 0 ^ (p * (ν - j)) * (wittVectorSubfield_4 p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * arithmeticRoth_51 a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) finiteDimensionalInProof_43 hG hF
  refine ⟨2 * δ * T, A', hEqInProof_35, fun j => ?_, hA'⟩
  refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (hHAArithmeticRoth j)
  show ((2 * δ * T : ℕ) : ℝ) * arithmeticRoth_51 a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + arithmeticRoth_51 a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]

end Arithmetic.Roth.WittDerivationOperator
