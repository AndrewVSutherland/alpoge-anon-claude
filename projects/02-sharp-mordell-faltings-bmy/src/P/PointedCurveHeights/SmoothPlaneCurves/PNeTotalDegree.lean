import P.PointedCurveHeights.SmoothPlaneCurves.ToFunMapOne
import P.PointedCurveHeights.SmoothPlaneCurves.RangeAeval
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomialIff

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DomainOrderTopSingleLeTheory_2

open Arithmetic.MilnorWood.PlaneCurves Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory

variable {R : Type} [CommRing R]

private lemma algebraMapEqHahnSeries (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma withTopLeOrderTop {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma withTopLeAeval {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMapEqHahnSeries]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


def pNeTotalDegree : SubfieldWittVectorCondition R →ₐ[R] SubfieldWittVectorCondition R := aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 2]

lemma monomialIdentity_10 (m : Fin 3 →₀ ℕ) (c : R) :
    pNeTotalDegree (monomial m c) = monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) c := by
  rw [pNeTotalDegree, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  simp [Finsupp.prod_single_index, mul_comm, mul_left_comm, mul_assoc]

lemma supportFilterEqCoeff (F : SubfieldWittVectorCondition R) (i k : ℕ) :
    supportFilter_2 F i k = (pNeTotalDegree F).coeff (Finsupp.single 0 i + Finsupp.single 2 k) := by
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, monomialIdentity_10, coeff_sum, coeff_monomial, supportFilter_2]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h2⟩
    rw [h0, h2]
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩

lemma supportFilterIdentity_6 (F F' : SubfieldWittVectorCondition R) (i k : ℕ) : supportFilter_2 (F + F') i k = supportFilter_2 F i k + supportFilter_2 F' i k := by
  simp [supportFilterEqCoeff]

lemma supportFilterIdentity_4 (F F' : SubfieldWittVectorCondition R) (i k : ℕ) : supportFilter_2 (F - F') i k = supportFilter_2 F i k - supportFilter_2 F' i k := by
  simp [supportFilterEqCoeff]

lemma supportFilterIdentity_2 (a : R) (F : SubfieldWittVectorCondition R) (i k : ℕ) : supportFilter_2 (C a * F) i k = a * supportFilter_2 F i k := by
  simp [supportFilterEqCoeff]

lemma supportFilterIdentity {ι : Type} (s : Finset ι) (F : ι → SubfieldWittVectorCondition R) (i k : ℕ) :
    supportFilter_2 (∑ x ∈ s, F x) i k = ∑ x ∈ s, supportFilter_2 (F x) i k := by
  simp [supportFilterEqCoeff, coeff_sum]

lemma supportFilterIdentity_3 (p : ℕ) (F : SubfieldWittVectorCondition R) (i k : ℕ) :
    supportFilter_2 (MvPolynomial.X 0 ^ p * F) i k = if p ≤ i then supportFilter_2 F (i - p) k else 0 := by
  rw [supportFilterEqCoeff, map_mul, map_pow, pNeTotalDegree, aeval_X]
  simp only [Matrix.cons_val_zero]
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : p ≤ i
  · rw [if_pos, if_pos h, one_mul, supportFilterEqCoeff]
    · congr 1
      ext a
      fin_cases a <;> simp [Finsupp.single_apply]
    · intro a
      fin_cases a <;> simp [Finsupp.single_apply, h]
  · rw [if_neg, if_neg h]
    intro hle
    have := hle 0
    simp at this
    exact h this

lemma supportFilterEqZero_2 {H : SubfieldWittVectorCondition R} {n : ℕ} (hH : H.IsHomogeneous n) {i k : ℕ}
    (h : n < i + k) : supportFilter_2 H i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, h0, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := hH (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma degreeOfStrictBound {F : SubfieldWittVectorCondition R} {δ : ℕ} (h : degreeOf 2 F < δ) (p : ℕ) :
    degreeOf 2 (MvPolynomial.X 0 ^ p * F) < δ := by
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X_pow_of_ne p (by decide : (2 : Fin 3) ≠ 0), zero_add]
  exact h

lemma aevalEqZero_138 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) :
    aeval X G = 0 := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  exact hρ.1

lemma valuePos_91 [Nontrivial R] {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) :
    0 < δ := by
  by_contra h
  have hδ : δ = 0 := by omega
  have hG := hP.1
  rw [hδ, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
  have h1 := hP.2.2.1
  rw [hδ, Finsupp.single_zero] at h1
  have h0 := aevalEqZero_138 hP
  rw [hG, h1, map_one, map_one] at h0
  exact one_ne_zero h0

lemma sNeFractionalIdeal {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hδ : 0 < δ)
    (A : SubfieldWittVectorCondition R) : ∃ A0Impl : SubfieldWittVectorCondition R, degreeOf 2 A0Impl < δ ∧ aeval X A0Impl = aeval X A := by
  obtain ⟨Q, A0Impl, -, hdegImpl, hA⟩ := StepProofs.SubmoduleFieldSubmoduleOfCarrier.FinSuccEquivCoeffIsHomogeneousTheory.isHomogeneousEqAdd hδ hP.1 hP.2.2.1
    (aevalIdentityIsHomogeneous (F := A) le_rfl)
  refine ⟨A0Impl, hdegImpl, ?_⟩
  rw [← aevalIdentity_38 hP.2.2.2.2.1 A.totalDegree A, hA, map_add, map_mul,
    aevalEqZero_138 hP, zero_mul, zero_add]

lemma isHomogeneousEqAeval_2 {δ n : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X)
    (hδ : 0 < δ) {H : SubfieldWittVectorCondition R} (hH : H.IsHomogeneous n) :
    ∃ H0 : SubfieldWittVectorCondition R, H0.IsHomogeneous n ∧ degreeOf 2 H0 < δ ∧ aeval X H0 = aeval X H := by
  obtain ⟨Q, H0, hH0, hdegImpl, hA⟩ := StepProofs.SubmoduleFieldSubmoduleOfCarrier.FinSuccEquivCoeffIsHomogeneousTheory.isHomogeneousEqAdd hδ hP.1 hP.2.2.1 hH
  refine ⟨H0, hH0, hdegImpl, ?_⟩
  rw [hA, map_add, map_mul, aevalEqZero_138 hP, zero_mul, zero_add]

lemma supportFilterEqZero_3 {D : Type} [CommRing D] [IsDomain D] (hK : FamCardCondition) {δ : ℕ}
    {G : SubfieldWittVectorCondition D} {X : Fin 3 → D⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {F : SubfieldWittVectorCondition D} (hF : degreeOf 2 F < δ)
    {M n : ℕ} {a b : D⸨X⸩} (ha : a ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range) {H : SubfieldWittVectorCondition D}
    (hH : H.IsHomogeneous n) (hb : b * X 0 ^ n = aeval X H) (h : (a + b) * X 0 ^ M = aeval X F)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hJLeM : j ≤ M) : supportFilter_2 F (M - j) k = 0 := by
  have hδ := valuePos_91 hP
  obtain ⟨A, hA⟩ := ha
  have hA' : aeval X A = a := hA
  subst hA'
  obtain ⟨A0Impl, hOrderTop_10, hA0Impl⟩ := sNeFractionalIdeal hP hδ A
  obtain ⟨H0, hH0, hOrderTop_7, hOrderTop_11⟩ := isHomogeneousEqAeval_2 hP hδ hH
  set Φ := MvPolynomial.X 0 ^ n * F - MvPolynomial.X 0 ^ (M + n) * A0Impl - MvPolynomial.X 0 ^ M * H0 with depInProof_147
  have hΦ : aeval X Φ = 0 := by
    simp only [depInProof_147, map_sub, map_mul, map_pow, aeval_X, hA0Impl, hOrderTop_11, ← h, ← hb]
    ring
  have hdegImpl : degreeOf 2 Φ < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (degreeOfStrictBound hF _) (degreeOfStrictBound hOrderTop_10 _))) (degreeOfStrictBound hOrderTop_7 _))
  have := supportFilterEqZero hK hP hdegImpl hΦ (M - j + n) k
  rw [depInProof_147, supportFilterIdentity_4, supportFilterIdentity_4, supportFilterIdentity_3, supportFilterIdentity_3, supportFilterIdentity_3,
    if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
  split_ifs at this with hM
  · rw [supportFilterEqZero_2 hH0 (by omega : n < M - j + n - M + k)] at this
    simpa using this
  · simpa using this


private lemma withTopLeOrderTop_3 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma withTopLeOrderTop_2 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma aevalIdentity_189 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : SubfieldWittVectorCondition R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have hordImpl : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := withTopLeOrderTop (withTopLeOrderTop_2 hP) (n + 1)
    have h2 := withTopLeAeval (withTopLeOrderTop_3 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) hordImpl)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def hahnSeriesSingle_2 (X : Fin 3 → D⸨X⸩) (E : ℕ → SubfieldWittVectorCondition D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma powEqAeval_5 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → SubfieldWittVectorCondition D)
    (n : ℕ) : hahnSeriesSingle_2 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [hahnSeriesSingle_2, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma coeffIdentity_155 {δ : ℕ} {G : SubfieldWittVectorCondition D} {X : Fin 3 → D⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X)
    {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (n m : ℕ) :
    (hahnSeriesSingle_2 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [hahnSeriesSingle_2, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [aevalIdentity_189 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma powMemAeval {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (n : ℕ) :
    hahnSeriesSingle_2 X E n * X 2 ^ (n + 1) ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : hahnSeriesSingle_2 X E n * X 2 ^ (n + 1) = w := by
    rw [hahnSeriesSingle_2, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw

theorem sumEqZero_22 (hB : IsHomogeneousEvalCondition_3) (hK : FamCardCondition) {δ : ℕ} {G : SubfieldWittVectorCondition D} {X : Fin 3 → D⸨X⸩}
    (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (c : ℕ →₀ D) {y : D⸨X⸩}
    (hy : y ∈ funcGtCardIdentity X) (hc : ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    (c.sum fun n a => a • genusInProof_4 δ E n) = 0 := by
  have hδ := valuePos_91 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  have hreg : RelIndexCondition X y := (((hB δ D G hP.1).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, minpolyInProof_4⟩, ⟨N', H', hHImpl, hHH_4⟩⟩ :=
    (StepProofs.SubmoduleFieldSubmoduleOfCarrier.CMulEqSmulOfPowerSeriesCTheory.mvPolynomialIff_6 (by rw [hs]; simp) (by rw [h1]; simp)
      (hz 0 le_rfl) y).mp hreg
  set L := c.support.sup id + δ + N + N' + 1 with hL
  have hOneLeLog_2 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * hahnSeriesSingle_2 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hOverEqArithmetic : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← powEqAeval_5 hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := hOneLeLog_2 n hn; omega, pow_add]
    ring
  have hWcImpl : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, algebraMapEqHahnSeries, HahnSeries.coeff_single_mul, sub_zero,
      coeffIdentity_155 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  set v := y - W with hvImpl
  have hv0Impl : ∀ i < 0, v.coeff i = 0 := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
    rw [hvImpl, HahnSeries.coeff_sub, hc, hWcImpl, sub_self]
  have hAevalEqMvPolynomial_2 : ∀ i, X i ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hvs : v * X 0 ^ L ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := by
    rw [hvImpl, sub_mul, hOverEqArithmetic]
    refine Subalgebra.sub_mem _ ?_ ⟨F, rfl⟩
    rw [show L = N + (L - N) by omega, pow_add, ← mul_assoc, minpolyInProof_4]
    exact Subalgebra.mul_mem _ ⟨H, rfl⟩ (Subalgebra.pow_mem _ (hAevalEqMvPolynomial_2 0) _)
  have hValuationEqOne_3 : v * X 2 ^ L ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := by
    rw [hvImpl, sub_mul]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [show L = N' + (L - N') by omega, pow_add, ← mul_assoc, hHH_4]
      exact Subalgebra.mul_mem _ ⟨H', rfl⟩ (Subalgebra.pow_mem _ (hAevalEqMvPolynomial_2 2) _)
    · rw [hW, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := hOneLeLog_2 n hn; omega, pow_add,
        ← mul_assoc (hahnSeriesSingle_2 X E n)]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
        (powMemAeval hs hE n) (Subalgebra.pow_mem _ (hAevalEqMvPolynomial_2 2) _))
  obtain ⟨hAlgebraMapEqBy_2, ⟨u, hu, heuImpl⟩, ⟨w, hw, hIsIntegralIdentity_3⟩, ⟨t, ht, het⟩⟩ := hE (L - 1)
  rw [show L - 1 + 1 = L by omega] at heuImpl hIsIntegralIdentity_3
  have hvSImpl := StepProofs.SubmoduleFieldSubmoduleOfCarrier.OrderTopNegOrderTopSingleLeTheory.rangeAeval hs h1 hz le_rfl ⟨E (L - 1), rfl⟩
    ⟨u, hu, heuImpl⟩ ⟨w, hw, hIsIntegralIdentity_3⟩ ⟨t, ht, het⟩ hv0Impl hvs hValuationEqOne_3
  have coreInProof_96 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : SubfieldWittVectorCondition D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degreeOfStrictBound (hE n).1 _)
  have hsum : (-v + y) * X 0 ^ L = aeval X F := by rw [← hOverEqArithmetic, hvImpl]; ring
  have hvan := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hjL : j ≤ L) =>
    supportFilterEqZero_3 hK hP coreInProof_96 (Subalgebra.neg_mem _ hvSImpl) hH minpolyInProof_4 hsum hj hjk hjL
  funext ι
  obtain ⟨⟨k, j⟩, hkj⟩ := mvPolynomialLeCard δ ι
  have hmem := (mvPolynomialLeCard δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
  have key : supportFilter_2 F (L - (mvPolynomialLeCard δ ι).1.2) (mvPolynomialLeCard δ ι).1.1 =
      ∑ n ∈ c.support, (c n • genusInProof_4 δ E n) ι := by
    rw [hF, supportFilterIdentity]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := hOneLeLog_2 n hn
    rw [supportFilterIdentity_2, supportFilterIdentity_3, Pi.smul_apply, smul_eq_mul, genusInProof_4]
    congr 1
    by_cases hjn : (mvPolynomialLeCard δ ι).1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key]
  exact hvan hmem.2.1 hmem.2.2 (by omega)

end Domain

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DomainOrderTopSingleLeTheory_2
