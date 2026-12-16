module
public import P.DiophantineApplications.PowerSeriesAtPoints.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial Corollaries.Curves IntermediateField

namespace IdealIsPrimeCondition_2

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

def mvPolynomialFractionRing (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem algebraMapEqAeval_29 (p : k[X]) : algebraMap k⟮t⟯ K (mvPolynomialFractionRing t p) = aeval t p := by
  rw [mvPolynomialFractionRing, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

theorem aevalEqEval_73 (P : k[X][X]) :
    aeval y (P.map (mvPolynomialFractionRing t)) = P.eval₂ (aeval t).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext algebraMapEqAeval_29

theorem injectiveInProof_49 (ht : Transcendental k t) : Function.Injective (mvPolynomialFractionRing (k := k) t) := by
  intro p q h
  have := congrArg (algebraMap k⟮t⟯ K) h
  rw [algebraMapEqAeval_29, algebraMapEqAeval_29] at this
  exact (transcendental_iff_injective.mp ht) this

theorem mvPolynomialNeZero (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h =>
  hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

theorem instFiniteDimensionalFractionRing (hM : IsModel G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem intermediateFieldEqTop (hM : IsModel G t y) : adjoin k⟮t⟯ {y} = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union]
  exact hM.adjoin_eq

theorem isIntegralEqNatDegree (hM : IsModel G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := instFiniteDimensionalFractionRing hM
  rw [hM.natDegree_eq, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮t⟯ y),
    intermediateFieldEqTop hM, IntermediateField.finrank_top']

theorem pEqZero_4 (hM : IsModel G t y) {P : k[X][X]} (hP : P.natDegree < G.natDegree)
    (h0 : P.eval₂ (aeval t).toRingHom y = 0) : P = 0 := by
  have := instFiniteDimensionalFractionRing hM
  have hinj := injectiveInProof_49 hM.transcendental
  have h1 : aeval y (P.map (mvPolynomialFractionRing t)) = 0 := by rw [aevalEqEval_73]; exact h0
  by_contra hNeInProof
  have hne' : P.map (mvPolynomialFractionRing t) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hNeInProof
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h1) hne'
  rw [isIntegralEqNatDegree hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem aevalIdentity_49 (p : k⟮t⟯[X]) :
    ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧ P.map (mvPolynomialFractionRing t) = C (mvPolynomialFractionRing t b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, b₁, hb₁, h₁⟩ := hp
    obtain ⟨P₂, b₂, hb₂, h₂⟩ := hq
    refine ⟨P₁ * C b₂ + P₂ * C b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h₁, h₂, map_mul]
    ring
  | monomial m a =>
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : K)).mp a.2
    have hs : aeval t s ≠ 0 := by
      intro h
      apply ha
      have : (a : K) = 0 := by rw [hrs, h, div_zero]
      exact_mod_cast this
    refine ⟨monomial m r, s, ?_, ?_⟩
    · rintro rfl
      simp at hs
    · rw [Polynomial.map_monomial, C_mul_monomial]
      congr 1
      apply (algebraMap k⟮t⟯ K).injective
      rw [map_mul, algebraMapEqAeval_29, algebraMapEqAeval_29, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem bNeNatDegree (hM : IsModel G t y) (x : K) : ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧
    P.natDegree < G.natDegree ∧ P.eval₂ (aeval t).toRingHom y = aeval t b * x := by
  have := instFiniteDimensionalFractionRing hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := injectiveInProof_49 hM.transcendental
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    show x ∈ adjoin k⟮t⟯ {y}
    rw [intermediateFieldEqTop hM]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hm : (minpoly k⟮t⟯ y).Monic := minpoly.monic hint
  have hm1 : minpoly k⟮t⟯ y ≠ 1 := by
    intro h
    have := isIntegralEqNatDegree hM
    rw [h, natDegree_one] at this
    exact hM.natDegree_pos.ne this
  obtain ⟨P, b, hb, hP⟩ := aevalIdentity_49 (p %ₘ minpoly k⟮t⟯ y)
  have hb' : mvPolynomialFractionRing t b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨P, b, hb, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hb', ← isIntegralEqNatDegree hM]
    exact natDegree_modByMonic_lt _ hm hm1
  · rw [← aevalEqEval_73, hP, map_mul, aeval_C, aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _),
      algebraMapEqAeval_29]
    rfl

theorem pNeCoeff (hM : IsModel G t y) {H : k[X][X]} (hH : H.eval₂ (aeval t).toRingHom y = 0) :
    ∃ (E : k[X]) (Q : k[X][X]), E ≠ 0 ∧ C E * H = G * Q := by
  have := instFiniteDimensionalFractionRing hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := injectiveInProof_49 hM.transcendental
  set c := (G.map (mvPolynomialFractionRing t)).leadingCoeff with hc
  have hG : G.map (mvPolynomialFractionRing t) = C c * minpoly k⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (minpoly.dvd _ _ (by rw [aevalEqEval_73]; exact hM.root))
      (by rw [natDegree_map_eq_of_injective hinj, isIntegralEqNatDegree hM])
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt hM.natDegree_pos
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y (p := H.map (mvPolynomialFractionRing t)) (by rw [aevalEqEval_73]; exact hH)
  obtain ⟨Q, E, hE, hQ⟩ := aevalIdentity_49 (C c⁻¹ * q)
  refine ⟨E, Q, hE, ?_⟩
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hQ, hq, hG]
  have : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  linear_combination (-(C (mvPolynomialFractionRing t E) * minpoly k⟮t⟯ y * q)) * this

end Model


section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

def evalDistinct_2 (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range (r + 1), C (C (μ.coeff i)) * P ^ i * C b ^ (r - i)

theorem evalDistinctEqNatDegree (f : R →+* S) (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) :
    (evalDistinct_2 μ P b r).map (mapRingHom f) = evalDistinct_2 (μ.map f) (P.map (mapRingHom f)) (b.map f) r := by
  simp [evalDistinct_2, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

def matrixInProof_156 (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) : R :=
  (P.coeff j).coeff i * b.coeff i₀ - (P.coeff 0).coeff i₀ * ((C b).coeff j).coeff i

theorem matrixIdentity_655 (f : R →+* S) (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) :
    matrixInProof_156 (P.map (mapRingHom f)) (b.map f) j i i₀ = f (matrixInProof_156 P b j i i₀) := by
  simp only [matrixInProof_156, coeff_map, coeff_C, coe_mapRingHom, map_sub, map_mul]
  split_ifs <;> simp [coeff_map]

theorem matrixEqZero_74 (c : R) (b : R[X]) (j i i₀ : ℕ) : matrixInProof_156 (C (C c * b)) b j i i₀ = 0 := by
  simp only [matrixInProof_156, coeff_C]
  split_ifs <;> simp
  ring

def awayInProof_4 {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → R) : R[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1), C (C (c p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem mapRingHomIdentity_34 {n : ℕ} (f : R →+* S) (c : Fin (n + 1) × Fin (n + 1) → R) :
    (awayInProof_4 c).map (mapRingHom f) = awayInProof_4 (fun p => f (c p)) := by
  simp [awayInProof_4, Polynomial.map_sum]

theorem supportEqG {n : ℕ} {G : R[X][X]} (hG : G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n) :
    awayInProof_4 (supportInProof n G) = G := by
  ext j i
  have htermImpl : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((C (C (supportInProof n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) : R[X][X]).coeff j).coeff i =
        if (p.2 : ℕ) = j ∧ (p.1 : ℕ) = i then (G.coeff j).coeff i else 0 := by
    intro p
    rw [coeff_mul_X_pow', ← C_mul, coeff_C]
    by_cases h2 : (p.2 : ℕ) = j
    · subst h2
      simp only [le_refl, ite_true, Nat.sub_self, C_mul_X_pow_eq_monomial, coeff_monomial, true_and, supportInProof]
      split_ifs with h1 <;> simp_all
    · have hNeInProof : ¬ ((p.2 : ℕ) = j ∧ (p.1 : ℕ) = i) := fun h => h2 h.1
      simp only [hNeInProof, ite_false]
      split_ifs with h3 h4
      · exact absurd (by omega) h2
      · simp
      · rfl
  simp only [awayInProof_4, finsetSum_coeff, htermImpl]
  by_cases hj : j ≤ n
  · by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single (⟨⟨i, by omega⟩, ⟨j, by omega⟩⟩ : Fin (n + 1) × Fin (n + 1))]
      · simp
      · rintro ⟨a, b⟩ _ hNeInProof
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hNeInProof
      · simp
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt ((hG.2 j).trans_lt (by omega))]
      rintro ⟨a, b⟩ _
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      have := a.isLt
      omega
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt (by omega)), coeff_zero]
    rintro ⟨a, b⟩ _
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    have := b.isLt
    omega

def biUnionSupport [DecidableEq R] (P : R[X][X]) : Finset R := P.support.biUnion fun j => (P.coeff j).coeffs

theorem algebraMapMembership_18 [DecidableEq R] {P : R[X][X]} {j i : ℕ} (h : (P.coeff j).coeff i ≠ 0) :
    (P.coeff j).coeff i ∈ biUnionSupport P := by
  refine Finset.mem_biUnion.mpr ⟨j, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

theorem zNeZero_6 [DecidableEq R] {P : R[X][X]} {z : R} (hz : z ∈ biUnionSupport P) : z ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hj
  exact mem_support_iff.mp hi

theorem exists_liftImpl (f : R →+* S) (p : S[X]) (h : ∀ i, p.coeff i ∈ Set.range f) : ∃ q : R[X], q.map f = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr h)

theorem mapRingHomEqT (f : R →+* S) (P : S[X][X]) (h : ∀ j i, (P.coeff j).coeff i ∈ Set.range f) :
    ∃ Q : R[X][X], Q.map (mapRingHom f) = P :=
  exists_liftImpl (mapRingHom f) P fun j => by
    obtain ⟨q, hq⟩ := exists_liftImpl f (P.coeff j) (h j)
    exact ⟨q, hq⟩

theorem valueNeZero_611 [Nontrivial S] (f : R →+* S) {p : R[X]} {m : ℕ} (h : IsUnit (p.coeff m)) :
    p.map f ≠ 0 := fun h0 => (h.map f).ne_zero (by rw [← coeff_map, h0, coeff_zero])

end Algebra

section mulInverseCancel
variable {A k : Type} [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]

def mvPolynomialInProof_80 (S : Finset k) : A :=
  ∏ z ∈ S, ((IsLocalization.sec (nonZeroDivisors A) z).1 * (IsLocalization.sec (nonZeroDivisors A) z).2)

theorem mvPolynomialInProof_943 {S : Finset k} (hS : ∀ z ∈ S, z ≠ 0) : mvPolynomialInProof_80 (A := A) S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_ (nonZeroDivisors.coe_ne_zero _)
  intro h0
  have := IsLocalization.sec_spec (nonZeroDivisors A) z
  rw [h0, map_zero] at this
  have hs : algebraMap A k (IsLocalization.sec (nonZeroDivisors A) z).2 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsLocalization.sec (nonZeroDivisors A) z).2.prop
  exact mul_ne_zero (hS z hz) hs this

variable (S : Finset k) (hS : ∀ z ∈ S, z ≠ 0) (R : Type) [CommRing R] [Algebra A R]
  [IsLocalization.Away (mvPolynomialInProof_80 (A := A) S) R] (h : IsUnit (algebraMap A k (mvPolynomialInProof_80 S)))
include hS

theorem injectiveGtCommute : Function.Injective (IsLocalization.Away.lift (mvPolynomialInProof_80 S) h : R →+* k) := by
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (mvPolynomialInProof_943 hS))).eq_iff,
    (IsFractionRing.injective A k).eq_iff]

omit hS in
theorem isUnitEqZ {z : k} (hz : z ∈ S) :
    ∃ u : R, IsUnit u ∧ IsLocalization.Away.lift (mvPolynomialInProof_80 S) h u = z := by
  set a := (IsLocalization.sec (nonZeroDivisors A) z).1
  set s := (IsLocalization.sec (nonZeroDivisors A) z).2
  have hdvd : a * (s : A) ∣ mvPolynomialInProof_80 S := Finset.dvd_prod_of_mem _ hz
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := R) (mvPolynomialInProof_80 (A := A) S)
  have ha : IsUnit (algebraMap A R a) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_right a _).trans hdvd)) hunit
  have hs : IsUnit (algebraMap A R s) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_left _ a).trans hdvd)) hunit
  refine ⟨algebraMap A R a * ↑hs.unit⁻¹, ha.mul (Units.isUnit _), ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← IsLocalization.sec_spec (nonZeroDivisors A) z, mul_inv_cancel_right₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop

theorem isUnitInProof_121 {u : R} (hu : IsLocalization.Away.lift (mvPolynomialInProof_80 S) h u ∈ S) : IsUnit u := by
  obtain ⟨v, hvImpl, hvu⟩ := isUnitEqZ S R h hu
  rwa [← injectiveGtCommute S hS R h hvu]

end mulInverseCancel

theorem evalDistinctEqEval_2 {k K : Type} [Field k] [Field K] [Algebra k K] (μ : k[X]) (P : k[X][X]) (b : k[X]) {r : ℕ}
    (hr : μ.natDegree ≤ r) {t y x : K} (hx : P.eval₂ (aeval t).toRingHom y = aeval t b * x) :
    (evalDistinct_2 μ P b r).eval₂ (aeval t).toRingHom y = aeval t b ^ r * aeval x μ := by
  rw [aeval_eq_sum_range' (n := r + 1) (by omega) x, Finset.mul_sum]
  simp only [evalDistinct_2, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, r = i + m := ⟨r - i, by simp at hi; omega⟩
  rw [Nat.add_sub_cancel_left, Algebra.smul_def]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  ring

theorem matrixNeZero_54 {k : Type} [Field k] {P : k[X][X]} {b : k[X]} (hb : b ≠ 0)
    (h : ∀ c, P ≠ C (C c * b)) : ∃ j i, matrixInProof_156 P b j i b.natDegree ≠ 0 := by
  by_contra hallImpl
  push Not at hallImpl
  have hi₀ : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  apply h ((P.coeff 0).coeff b.natDegree / b.coeff b.natDegree)
  ext j i
  have key := hallImpl j i
  rw [matrixInProof_156, sub_eq_zero] at key
  have hC : ∀ c : k, (C (C c * b)).coeff j = C c * (C b).coeff j := by
    intro c
    simp only [coeff_C]
    split_ifs <;> simp
  rw [hC, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact key

end IdealIsPrimeCondition_2

open IdealIsPrimeCondition_2 in
theorem hxnotIsAlgebraic : IdealIsPrimeCondition_2 := by
  classical
  intro n ℘ _ K _ _ t y hM hnc
  obtain ⟨x, hIsAlgebraicEqIsIntegral, hxnotImpl⟩ : ∃ x : K, IsAlgebraic (AlgebraicClosureFractionRingCarrier ℘) x ∧ ∀ c, algebraMap _ K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, instFiniteDimensionalFractionRing hM⟩, hcon⟩
  obtain ⟨μ, hμ0, hAevalNeLeftNeZeroOfMul⟩ := hIsAlgebraicEqIsIntegral
  obtain ⟨P, b, hb0Impl, hPdeg, hPx⟩ := bNeNatDegree hM x
  obtain ⟨E, Q, hE0, hGt_9⟩ := pNeCoeff hM (H := evalDistinct_2 μ P b μ.natDegree)
    (by rw [evalDistinctEqEval_2 μ P b le_rfl hPx, hAevalNeLeftNeZeroOfMul, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply hxnotImpl c
    have hb' := mvPolynomialNeZero hM.transcendental hb0Impl
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := matrixNeZero_54 hb0Impl hPb
  set G₀ := algebraMapIdeal_2 ℘ with hG₀
  set d := G₀.natDegree
  have hlc : (G₀.coeff d).coeff (G₀.coeff d).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hM.natDegree_pos))
  set S : Finset (AlgebraicClosureFractionRingCarrier ℘) := biUnionSupport P ∪ biUnionSupport (C b) ∪ biUnionSupport (C μ) ∪ biUnionSupport (C E) ∪
    biUnionSupport Q ∪ {matrixInProof_156 P b j i b.natDegree, (G₀.coeff d).coeff (G₀.coeff d).natDegree} with consInProof_35
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    simp only [consInProof_35, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((((h | h) | h) | h) | h) | h | h)
    all_goals first
      | exact zNeZero_6 h
      | (subst h; assumption)
  have rEqZero := mvPolynomialInProof_943 (A := MvPolynomialCarrier_4 n ⧸ ℘) hS
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S)
  refine ⟨f, fun hGt_42 => rEqZero ?_, ?_⟩
  · rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hGt_42
  have hIsUnitEqBy_8 : IsUnit (algebraMap (MvPolynomialCarrier_4 n ⧸ ℘) (AlgebraicClosureFractionRingCarrier ℘) (mvPolynomialInProof_80 S)) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr rEqZero).isUnit
  have hInjectiveEqIsFractionRing := injectiveGtCommute S hS (Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S)) hIsUnitEqBy_8
  have hrange := fun {z : AlgebraicClosureFractionRingCarrier ℘} (hz : z ∈ S) =>
    isUnitEqZ S (Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S)) hIsUnitEqBy_8 hz
  have hU := fun {u : Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S)} (hu : _ ∈ S) =>
    isUnitInProof_121 S hS (Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S)) hIsUnitEqBy_8 (u := u) hu
  have hIsLocalizationIdentity := IsLocalization.Away.lift_eq (S := Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S))
    (mvPolynomialInProof_80 S) hIsUnitEqBy_8
  set ι := IsLocalization.Away.lift (S := Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S))
    (mvPolynomialInProof_80 S) hIsUnitEqBy_8
  have hr2Impl : ∀ T : (AlgebraicClosureFractionRingCarrier ℘)[X][X], biUnionSupport T ⊆ S → ∀ j i, (T.coeff j).coeff i ∈ Set.range ι := by
    intro T hT j i
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · obtain ⟨u, -, hu⟩ := hrange (hT (algebraMapMembership_18 h0))
      exact ⟨u, hu⟩
  have hr1 : ∀ p : (AlgebraicClosureFractionRingCarrier ℘)[X], biUnionSupport (C p) ⊆ S → ∀ i, p.coeff i ∈ Set.range ι := by
    intro p hp i
    simpa using hr2Impl (C p) hp 0 i
  have hAway_8 : biUnionSupport P ⊆ S := fun z hz => by simp [consInProof_35, hz]
  have hAway_3 : biUnionSupport (C b) ⊆ S := fun z hz => by simp [consInProof_35, hz]
  have hAway_2 : biUnionSupport (C μ) ⊆ S := fun z hz => by simp [consInProof_35, hz]
  have hAway_7 : biUnionSupport (C E) ⊆ S := fun z hz => by simp [consInProof_35, hz]
  have hAway_6 : biUnionSupport Q ⊆ S := fun z hz => by simp [consInProof_35, hz]
  obtain ⟨P', hP'⟩ := mapRingHomEqT ι P (hr2Impl P hAway_8)
  obtain ⟨Q', hQ'⟩ := mapRingHomEqT ι Q (hr2Impl Q hAway_6)
  obtain ⟨b', hb'⟩ := exists_liftImpl ι b (hr1 b hAway_3)
  obtain ⟨μ', hμ'⟩ := exists_liftImpl ι μ (hr1 μ hAway_2)
  obtain ⟨E', hEImpl⟩ := exists_liftImpl ι E (hr1 E hAway_7)
  obtain ⟨G', hLocalizationAway⟩ : ∃ G' : (Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S))[X][X],
      G' = awayInProof_4 (fun p => algebraMap (MvPolynomialCarrier_4 n ⧸ ℘) _ (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) := ⟨_, rfl⟩
  have hG' : G'.map (mapRingHom ι) = G₀ := by
    rw [hLocalizationAway, mapRingHomIdentity_34, hG₀, algebraMapIdeal_2, awayInProof_4]
    simp only [hIsLocalizationIdentity]
  have hInjectiveIdentity_23 : Function.Injective (Polynomial.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hInjectiveEqIsFractionRing)
  have hidImpl : C E' * evalDistinct_2 μ' P' b' μ.natDegree = G' * Q' := by
    apply hInjectiveIdentity_23
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, evalDistinctEqNatDegree, coe_mapRingHom, hEImpl, hμ', hP', hb', hG', hQ',
      hGt_9]
  have hUp : ∀ (p' : (Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S))[X]) (p : (AlgebraicClosureFractionRingCarrier ℘)[X]),
      p'.map ι = p → p ≠ 0 → biUnionSupport (C p) ⊆ S → IsUnit (p'.coeff p.natDegree) := by
    rintro p' p rfl hp hsub
    apply hU
    rw [← coeff_map]
    have hmem := algebraMapMembership_18 (P := C (p'.map ι)) (j := 0) (i := (p'.map ι).natDegree)
      (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
    rw [coeff_C_zero] at hmem
    exact hsub hmem
  have hSupportSupLeMul := hUp E' E hEImpl hE0 hAway_7
  have hbUImpl := hUp b' b hb' hb0Impl hAway_3
  have hμU := hUp μ' μ hμ' hμ0 hAway_2
  have hwUImpl : IsUnit (matrixInProof_156 P' b' j i b.natDegree) := by
    apply hU
    rw [← matrixIdentity_655, hP', hb']
    simp [consInProof_35]
  have hIsUnitEqBy_28 : IsUnit ((G'.coeff d).coeff (G₀.coeff d).natDegree) := by
    apply hU
    rw [show ι ((G'.coeff d).coeff (G₀.coeff d).natDegree) =
      ((G'.map (mapRingHom ι)).coeff d).coeff (G₀.coeff d).natDegree by simp [coeff_map], hG']
    simp [consInProof_35]
  intro F _ _ K' _ _ G t' y' hPolynomialMembership hM' hdegImpl hstr
  let φ : MvPolynomialCarrier_4 n ⧸ ℘ →+* F :=
    Ideal.Quotient.lift ℘ (MvPolynomial.aeval (supportInProof n G)).toRingHom (fun p hp => hstr.1 p hp)
  have hφ : ∀ p, φ (Ideal.Quotient.mk ℘ p) = MvPolynomial.aeval (supportInProof n G) p := fun p => rfl
  have hValueNeZero_30 : IsUnit (φ (mvPolynomialInProof_80 S)) := by
    rw [← hf, hφ]
    exact hstr.2.isUnit
  have hpEq := IsLocalization.Away.lift_eq (S := Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S))
    (mvPolynomialInProof_80 S) hValueNeZero_30
  set ψ := IsLocalization.Away.lift (S := Localization.Away (mvPolynomialInProof_80 (A := MvPolynomialCarrier_4 n ⧸ ℘) S))
    (mvPolynomialInProof_80 S) hValueNeZero_30
  have hDetEqMatrix_2 : G'.map (mapRingHom ψ) = G := by
    rw [hLocalizationAway, mapRingHomIdentity_34]
    conv_rhs => rw [← supportEqG (G := G) hdegImpl]
    congr 1
    funext p
    rw [hpEq, hφ, MvPolynomial.aeval_X]
  have differentiableAtInProof_33 : G.coeff d ≠ 0 := by
    intro h0
    apply (hIsUnitEqBy_28.map ψ).ne_zero
    rw [← coeff_map, ← coe_mapRingHom, ← coeff_map, hDetEqMatrix_2, h0, coeff_zero]
  have hEvalDistinctIdentity : C (E'.map ψ) * evalDistinct_2 (μ'.map ψ) (P'.map (mapRingHom ψ)) (b'.map ψ) μ.natDegree =
      G * Q'.map (mapRingHom ψ) := by
    have := congrArg (Polynomial.map (mapRingHom ψ)) hidImpl
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, evalDistinctEqNatDegree, hDetEqMatrix_2, coe_mapRingHom] at this
  have hHEIdentity_2 := valueNeZero_611 ψ hSupportSupLeMul
  have hHbIdentity := valueNeZero_611 ψ hbUImpl
  have hMapRingHom_2 := valueNeZero_611 ψ hμU
  have logHeightLeFinrank := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') hEvalDistinctIdentity
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at logHeightLeFinrank
  have hbt := mvPolynomialNeZero hM'.transcendental hHbIdentity
  set x' := (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map ψ)
  have hx' : (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map ψ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have hMinpolyIdentity_10 : (μ'.map ψ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective hInjectiveEqIsFractionRing])
  rw [evalDistinctEqEval_2 _ _ _ hMinpolyIdentity_10 hx'] at logHeightLeFinrank
  have oneLeExpExp : aeval x' (μ'.map ψ) = 0 := by
    rcases mul_eq_zero.mp logHeightLeFinrank with h | h
    · exact absurd h (mvPolynomialNeZero hM'.transcendental hHEIdentity_2)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := hPolynomialMembership.2 x' ⟨μ'.map ψ, hMapRingHom_2, oneLeExpExp⟩
  have hzeroImpl : P'.map (mapRingHom ψ) - C (C c * b'.map ψ) = 0 := by
    apply pEqZero_4 hM'
    · calc (P'.map (mapRingHom ψ) - C (C c * b'.map ψ)).natDegree
          ≤ max (P'.map (mapRingHom ψ)).natDegree (C (C c * b'.map ψ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom ψ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective (Polynomial.map_injective _ hInjectiveEqIsFractionRing)]
        _ < d := hPdeg
        _ ≤ G.natDegree := le_natDegree_of_ne_zero differentiableAtInProof_33
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  apply (hwUImpl.map ψ).ne_zero
  rw [← matrixIdentity_655, sub_eq_zero.mp hzeroImpl, matrixEqZero_74]

end Arithmetic.CurveFunctionFields
