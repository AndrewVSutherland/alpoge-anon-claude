module
public import P.EffectiveFunctionFields.DivisorialForms.DenNum
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.NumInvSelfTheory
open MvPolynomial Arithmetic.V.EffectiveForm
open scoped Nat

theorem polynomialEqZero_34 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (detLogIff w u ω).IsPrime) (ω : ℂ)
    (hω : Polynomial.aeval ω Φ = 0) (r : Polynomial ℤ) (hr : Polynomial.aeval (aeval w u) r = 0) :
    Polynomial.aeval ω r = 0 := by
  by_contra hNeInProof
  have hmem : mvPolynomialInProof_39 ℂ (Polynomial.aeval u r) ∈ detLogIff w u ω := by
    refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    rw [← Polynomial.aeval_algHom_apply]
    exact hr
  have flagInProof : mvPolynomialInProof_39 ℂ (Polynomial.aeval u r) = Polynomial.aeval (mvPolynomialInProof_39 ℂ u) r :=
    (Polynomial.aeval_algHom_apply (mvPolynomialInProof_39 ℂ (σ := ι)).toIntAlgHom u r).symm
  have hconst : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) = Polynomial.aeval (C ω : MvPolynomial ι ℂ) r :=
    (Polynomial.aeval_algHom_apply (C : ℂ →+* MvPolynomial ι ℂ).toIntAlgHom ω r).symm
  have hsub : mvPolynomialInProof_39 ℂ (Polynomial.aeval u r) - C (Polynomial.aeval ω r) ∈ detLogIff w u ω := by
    refine Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ?_)
    rw [flagInProof, hconst, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have hunit : IsUnit (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) := (Ne.isUnit hNeInProof).map C
  have hPolynomialEqBy_5 : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) ∈ detLogIff w u ω := by
    simpa using (detLogIff w u ω).sub_mem hmem hsub
  exact (hC ω hω).ne_top (Ideal.eq_top_of_isUnit_mem _ hPolynomialEqBy_5 hunit)

theorem aevalInProof_26 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hΦ : Φ.Monic) (hPolynomialMembership_2 : Polynomial.aeval u Φ ∈ evalEqZero_4 w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (detLogIff w u ω).IsPrime) (k : Type) [Field k] (ω : k)
    (hω : Polynomial.aeval ω Φ = 0) : PolynomialAevalCondition (aeval w u) ω := by
  intro r hr
  set f : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hsplit := (IsAlgClosed.splits (Φ.map f)).eq_prod_roots_of_monic (hΦ.map f)
  have hdvd : Φ ∣ r ^ (Φ.map f).roots.card := by
    rw [← Polynomial.map_dvd_map f f.injective_int hΦ]
    have h1 : ((Φ.map f).roots.map fun a => Polynomial.X - Polynomial.C a).prod ∣
        ((Φ.map f).roots.map fun _ => r.map f).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      refine polynomialEqZero_34 w u Φ hC a ?_ r hr
      rw [Polynomial.mem_roots (hΦ.map f).ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ha
      exact ha
    rw [Multiset.map_const', Multiset.prod_replicate, ← hsplit] at h1
    rwa [Polynomial.map_pow]
  have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hω
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

def mvPolynomialInProof_953 (p : Polynomial ℤ) : MvPolynomial Unit ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X () ^ i

theorem aevalEqPolynomial_24 {S : Type} [CommRing S] (p : Polynomial ℤ) (x : Unit → S) :
    aeval x (mvPolynomialInProof_953 p) = Polynomial.aeval (x ()) p := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [mvPolynomialInProof_953, map_sum, zsmul_eq_mul]

theorem boundedDegreeMvPolynomial_70 (p : Polynomial ℤ) (n : ℕ) (hdegImpl : p.natDegree ≤ n)
    (hc : ∀ i, (p.coeff i).natAbs ≤ 2 ^ n) : Bounded (3 * n + 1) (mvPolynomialInProof_953 p) := by
  have hX : Bounded 1 (X () : MvPolynomial Unit ℤ) := (boundedDegree_2 Unit Unit 0 0 0 0).2.2.1 ()
  have htermImpl : ∀ i ∈ Finset.range (p.natDegree + 1),
      Bounded (2 * n) ((fun j => C (p.coeff j) * X () ^ j : ℕ → MvPolynomial Unit ℤ) i) := by
    intro i hi
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have sizesInProof_6 : Bounded n (C (p.coeff i) : MvPolynomial Unit ℤ) :=
      (boundedDegree_2 Unit Unit n 0 0 0).2.2.2.1 _ (hc i)
    have hpowImpl : Bounded (i * 1) ((X () : MvPolynomial Unit ℤ) ^ i) :=
      (boundedDegree_2 Unit Unit 1 0 (X ()) 0).2.2.2.2.2.2.2.1 hX i
    have hprodImpl := (boundedDegree_2 Unit Unit n (i * 1) (C (p.coeff i)) (X () ^ i)).2.2.2.2.2.2.1 sizesInProof_6 hpowImpl
    exact (boundedDegree_2 Unit Unit (n + i * 1) (2 * n) _ 0).1 (by omega) hprodImpl
  have hsum := ((boundedDegree_2 Unit ℕ (2 * n) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.range (p.natDegree + 1)) _ htermImpl).1
  rw [Finset.card_range] at hsum
  exact (boundedDegree_2 Unit Unit _ (3 * n + 1) (mvPolynomialInProof_953 p) 0).1 (by omega) hsum

theorem polynomialLePow_6 (Φ : Polynomial ℤ) (g m i : ℕ) (hdegImpl : Φ.natDegree ≤ g)
    (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) :
    ((Polynomial.derivative^[m] Φ).coeff i).natAbs ≤ 2 ^ (g * g + g) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  by_cases h : i + m ≤ Φ.natDegree
  · have hg : g < 2 ^ g := Nat.lt_two_pow_self
    have h1 : (i + m).descFactorial m ≤ 2 ^ (g * g) :=
      calc (i + m).descFactorial m ≤ (i + m) ^ m := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ m := Nat.pow_le_pow_left (by omega) m
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    calc (i + m).descFactorial m * (Φ.coeff (i + m)).natAbs ≤ 2 ^ (g * g) * 2 ^ g :=
          Nat.mul_le_mul h1 (hcoeff _)
      _ = 2 ^ (g * g + g) := (pow_add 2 _ _).symm
  · rw [not_le] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp

theorem polynomialNeZero_19 {K : Type} [Field K] [CharZero K] (Φ : Polynomial ℤ)
    (hΦ : Φ.Monic) (x : K) : Polynomial.aeval x (Polynomial.derivative^[Φ.natDegree] Φ) ≠ 0 := by
  have hdegImpl : (Polynomial.derivative^[Φ.natDegree] Φ).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative _ _).trans (by simp)
  rw [Polynomial.eq_C_of_natDegree_le_zero hdegImpl, Polynomial.coeff_iterate_derivative, zero_add,
    hΦ.coeff_natDegree, Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

theorem polynomialNeZero_17 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {ζ : K} {ω : L}
    (hζ : IsIntegral ℤ ζ) (oneLeExpExp : PolynomialAevalCondition ζ ω) (q : Polynomial ℤ) (hq : Polynomial.aeval ζ q ≠ 0) :
    Polynomial.aeval ω q ≠ 0 := by
  intro hCoeffEqBy_2
  have hIsIntegralEqTowerTop_2 : IsIntegral ℚ ζ := hζ.tower_top
  have hminImpl : minpoly ℚ ζ = (minpoly ℤ ζ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ
  have hValueNeZero_18 : Polynomial.aeval ω (minpoly ℚ ζ) = 0 := by
    rw [hminImpl, Polynomial.aeval_map_algebraMap]
    exact oneLeExpExp _ (minpoly.aeval ℤ ζ)
  have heq : minpoly ℚ ζ = minpoly ℚ ω :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hIsIntegralEqTowerTop_2) hValueNeZero_18 (minpoly.monic hIsIntegralEqTowerTop_2)
  have hdvd : minpoly ℚ ω ∣ q.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ ω (by rw [Polynomial.aeval_map_algebraMap]; exact hCoeffEqBy_2)
  apply hq
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (heq ▸ hdvd) (minpoly.aeval ℚ ζ)

theorem addLePow_222 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : 3 * (g * g + g) + 3 ≤ G^[9] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g * g ≤ G^[1] g := hG.mulLeMax h0 h0
  have h2 : g * g + g ≤ G^[2] g := hG.add_memInProof (hG.up h1 (by norm_num)) (hG.up h0 (by norm_num))
  have lamInProof_81 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have h3 : 3 * (g * g + g) ≤ G^[3] g := hG.mulLeMax lamInProof_81 h2
  have h4 : 3 * (g * g + g) + 3 ≤ G^[4] g := hG.add_memInProof h3 (hG.up lamInProof_81 (by norm_num))
  exact h4.trans (hG.powLeSize (by norm_num) le_rfl)

theorem polynomialNeZero (G : ℕ → ℕ) (hG : ValuationCondition G) (hS : PairFilterLogUpdateCommData G) (hL : CharZeroIntermediateFieldCondition_2 G) (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (Φ : Polynomial ℤ) (hw : E.FamImpl g w) (hu : Bounded g u)
    (hΦ : Φ.Monic) (hdegImpl : Φ.natDegree ≤ g) (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g)
    (hPolynomialMembership_2 : Polynomial.aeval u Φ ∈ evalEqZero_4 w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (detLogIff w u ω).IsPrime) :
    ∃ c : Polynomial ℤ, Polynomial.aeval (aeval w u) c = 0 ∧ ∀ (k : Type) [Field k] (ω : k),
      ((G^[10] g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → Polynomial.aeval ω (Polynomial.derivative c) ≠ 0 := by
  classical
  have hPolynomialIdentity_34 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact hPolynomialMembership_2
  have hint : IsIntegral ℤ (aeval w u) := ⟨Φ, hΦ, hPolynomialIdentity_34⟩
  have hex : ∃ m, Polynomial.aeval (aeval w u) (Polynomial.derivative^[m] Φ) ≠ 0 :=
    ⟨Φ.natDegree, polynomialNeZero_19 Φ hΦ _⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0] at hspec
    exact hspec hPolynomialIdentity_34
  refine ⟨Polynomial.derivative^[Nat.find hex - 1] Φ, ?_, ?_⟩
  · by_contra hNeInProof
    have := Nat.find_min' hex hNeInProof
    omega
  have hderImpl : Polynomial.derivative (Polynomial.derivative^[Nat.find hex - 1] Φ) =
      Polynomial.derivative^[Nat.find hex] Φ := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
  rw [hderImpl]
  set D := Polynomial.derivative^[Nat.find hex] Φ with hD
  have hPolynomialNeFindSpec : Polynomial.aeval (aeval w u) D ≠ 0 := Nat.find_spec hex
  have hAevalDistinct_57 : ∀ x : Unit → ℂ, ∃ j, aeval x (![mvPolynomialInProof_953 Φ, mvPolynomialInProof_953 D] j) ≠ 0 := by
    intro x
    by_cases hx : Polynomial.aeval (x ()) Φ = 0
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, aevalEqPolynomial_24]
      exact polynomialNeZero_17 hint (aevalInProof_26 w u Φ hΦ hPolynomialMembership_2 hC ℂ (x ()) hx) D hPolynomialNeFindSpec
    · exact ⟨0, by simpa [aevalEqPolynomial_24] using hx⟩
  have hBoundedDegreeIdentity_10 : Bounded (3 * (g * g + g) + 3) (mvPolynomialInProof_953 Φ) :=
    (boundedDegree_2 Unit Unit _ _ (mvPolynomialInProof_953 Φ) 0).1 (by omega)
      (boundedDegreeMvPolynomial_70 Φ (g * g + g) (by omega)
        fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have algebraMapInProof_157 : Bounded (3 * (g * g + g) + 3) (mvPolynomialInProof_953 D) :=
    (boundedDegree_2 Unit Unit _ _ (mvPolynomialInProof_953 D) 0).1 (by omega)
      (boundedDegreeMvPolynomial_70 D (g * g + g) ((Polynomial.natDegree_iterate_derivative _ _).trans (by omega))
        fun i => polynomialLePow_6 Φ g _ i hdegImpl hcoeff)
  have hmem := hL.2.2.2.1 (3 * (g * g + g) + 3) Unit (Fin 2) ![mvPolynomialInProof_953 Φ, mvPolynomialInProof_953 D]
    (by simp) (by intro j; fin_cases j; exacts [hBoundedDegreeIdentity_10, algebraMapInProof_157]) hAevalDistinct_57
  intro k _ ω hfactImpl hfactInProof hz
  have hle : Ideal.span (Set.range ![mvPolynomialInProof_953 Φ, mvPolynomialInProof_953 D]) ≤
      RingHom.ker (aeval (fun _ : Unit => ω) : MvPolynomial Unit ℤ →ₐ[ℤ] k) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    fin_cases j <;> simp [aevalEqPolynomial_24, hfactInProof, hz]
  have h0 : (((G (3 * (g * g + g) + 3))! : ℕ) : k) = 0 := by
    have := (RingHom.mem_ker).1 (hle hmem)
    simpa using this
  apply hfactImpl
  have hs : G (3 * (g * g + g) + 3) ≤ G^[10] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 (addLePow_222 hG g)
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hs
  rw [hq, Nat.cast_mul, h0, zero_mul]

end Arithmetic.EffectiveAlgebra.NumInvSelfTheory
