module
public import P.DiophantineApplications.SuperellipticHeights.LiftConditionCondition
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ModEqZeroIsUnitIffDegreeEqZeroTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section FilterCondition
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def NatDegreeCoeffCondition_10 (n : ℕ) (h : ℝ) (p : F[X]) : Prop := p.natDegree ≤ n ∧ ∀ j, ht (p.coeff j) ≤ h

def NatDegreeCoeffCondition_12 (F : Type) [Field F] [NumberField F] [Algebra F K] (x : K) {M : ℕ}
    (b : Fin M → K) (n : ℕ) (h : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin M → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ h) ∧
    f = ∑ l, ∑ i, aeval x (c l i) * b l * v i

theorem NatDegreeCoeffCondition_10.mono {n n' : ℕ} {h h' : ℝ} {p : F[X]} (hp : NatDegreeCoeffCondition_10 n h p)
    (hn : n ≤ n') (hh : h ≤ h') : NatDegreeCoeffCondition_10 n' h' p :=
  ⟨hp.1.trans hn, fun j => (hp.2 j).trans hh⟩

theorem corollariesCurves_23 {n : ℕ} {h : ℝ} (hh : 0 ≤ h) : NatDegreeCoeffCondition_10 n h (0 : F[X]) :=
  ⟨by simp, fun j => by simpa using hh⟩

theorem coeffC_3 {n : ℕ} {h : ℝ} {a : F} (ha : ht a ≤ h) (hh : 0 ≤ h) :
    NatDegreeCoeffCondition_10 n h (C a) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact ha
  · simpa using hh

theorem natDegreeNegCoeffNeg_2 {n : ℕ} {h : ℝ} {p : F[X]} (hp : NatDegreeCoeffCondition_10 n h p) :
    NatDegreeCoeffCondition_10 n h (-p) :=
  ⟨by rw [natDegree_neg]; exact hp.1, fun j => by rw [coeff_neg, unfoldLogHeightEq_2]; exact hp.2 j⟩

theorem sumLeLog_4 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (ht (y i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [addLeLog_2 (y a) (∑ i ∈ s, y i)]

theorem sumLeCard_43 {ι : Type} (s : Finset ι) (y : ι → F) {c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hy : ∀ i ∈ s, ht (y i) ≤ c * A) :
    ht (∑ i ∈ s, y i) ≤ ((s.card * (c + 1) : ℕ) : ℝ) * A := by
  have differentiableOnEqExp : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine (sumLeLog_4 s y).trans ?_
  calc ∑ i ∈ s, (ht (y i) + Real.log 2) ≤ ∑ _i ∈ s, ((c : ℝ) * A + A) :=
        Finset.sum_le_sum fun i hi => by linarith [hy i hi]
    _ = ((s.card * (c + 1) : ℕ) : ℝ) * A := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem cardMembership_18 {ι : Type} (s : Finset ι) (p : ι → F[X]) {n c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hp : ∀ i ∈ s, NatDegreeCoeffCondition_10 n (c * A) (p i)) :
    NatDegreeCoeffCondition_10 n (((s.card * (c + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le s p fun i hi => (hp i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  exact sumLeCard_43 s _ hA fun i hi => (hp i hi).2 j

theorem logNatDegreeSubLe {p p' : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : NatDegreeCoeffCondition_10 n (c * A) p) (hp' : NatDegreeCoeffCondition_10 n (c * A) p') :
    NatDegreeCoeffCondition_10 n (((2 * (c + 1) : ℕ) : ℝ) * A) (p - p') := by
  have differentiableOnEqExp : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine ⟨(natDegree_sub_le p p').trans (max_le hp.1 hp'.1), fun j => ?_⟩
  rw [coeff_sub]
  have := subLeLog (p.coeff j) (p'.coeff j)
  have h1 := hp.2 j
  have h2 := hp'.2 j
  push_cast
  nlinarith

theorem natDegreeMulLeAddLeAdd {p p' : F[X]} {n n' c c' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : NatDegreeCoeffCondition_10 n (c * A) p) (hp' : NatDegreeCoeffCondition_10 n' (c' * A) p') :
    NatDegreeCoeffCondition_10 (n + n') ((((n + n' + 1) * (c + c' + 1) : ℕ) : ℝ) * A) (p * p') := by
  have hA0Impl : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1), fun j => ?_⟩
  by_cases hj : n + n' < j
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1) |>.trans_lt hj), valueEqZero_19]
    positivity
  rw [not_lt] at hj
  rw [coeff_mul]
  refine (sumLeCard_43 _ _ (c := c + c') hA fun x _ => ?_).trans ?_
  · refine (mulLeAdd_2 _ _).trans ?_
    have := hp.2 x.1
    have := hp'.2 x.2
    push_cast
    linarith
  · rw [Finset.Nat.card_antidiagonal]
    gcongr

theorem derivativeInProof_15 {p : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : NatDegreeCoeffCondition_10 n (c * A) p) : NatDegreeCoeffCondition_10 n (((n * (c + 1) : ℕ) : ℝ) * A) (derivative p) := by
  have hA0Impl : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_derivative_le p |>.trans (Nat.sub_le _ _ |>.trans hp.1), fun j => ?_⟩
  rw [coeff_derivative]
  by_cases hj : n < j + 1
  · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hj), zero_mul, valueEqZero_19]
    positivity
  rw [not_lt] at hj
  have hsum : p.coeff (j + 1) * ((j : F) + 1) = ∑ _i ∈ Finset.range (j + 1), p.coeff (j + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hsum]
  refine (sumLeCard_43 _ _ hA fun _ _ => hp.2 (j + 1)).trans ?_
  rw [Finset.card_range]
  gcongr



omit [NumberField F] in
theorem aevalNeZero_4 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {Q : F[X]} (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  classical
  intro h
  have := hb (fun a => if a = ⟨0, hM⟩ then Q else 0) (by simp [apply_ite (aeval x), h])
    ⟨0, hM⟩
  simp only [↓reduceIte] at this
  exact hQ this

omit [NumberField F] in
theorem aevalIdentity_649 (x : K) {M : ℕ} (b : Fin M → K) {ι : Type} [Fintype ι]
    (v : ι → K) (Q : F[X]) (E : ι → Fin M → Fin M → F[X])
    (hEqImpl : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (C' : Fin M → ι → F[X]) :
    aeval x Q * ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ a, aeval x (∑ l, ∑ i, C' l i * E i l a) * b a := by
  have h1 : ∀ l i, aeval x Q * (aeval x (C' l i) * b l * v i) =
      ∑ a, aeval x (C' l i * E i l a) * b a := by
    intro l i
    rw [show aeval x Q * (aeval x (C' l i) * b l * v i) =
      aeval x (C' l i) * (aeval x Q * (b l * v i)) by ring, hEqImpl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  simp_rw [Finset.mul_sum, h1, map_sum, Finset.sum_mul]
  calc ∑ l, ∑ i, ∑ a, aeval x (C' l i * E i l a) * b a
      = ∑ l, ∑ a, ∑ i, aeval x (C' l i * E i l a) * b a :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [NumberField F] in
theorem idealIffSubmodule (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0)
    {ι : Type} [Fintype ι] (v : ι → K) (f : K) (Q : F[X]) (hQx : aeval x Q ≠ 0)
    (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X])
    (hEqImpl : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (hAevalIdentity_18 : aeval x Q * f = ∑ a, aeval x (R a) * b a) (C' : Fin M → ι → F[X]) :
    f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i ↔ ∀ a, ∑ l, ∑ i, C' l i * E i l a = R a := by
  rw [← mul_right_inj' hQx, hAevalIdentity_18, aevalIdentity_649 x b v Q E hEqImpl C']
  constructor
  · intro h a
    have h0 : ∑ a, aeval x (R a - ∑ l, ∑ i, C' l i * E i l a) * b a = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    exact (sub_eq_zero.mp (hb _ h0 a)).symm
  · intro h
    simp only [h]

omit [NumberField F] in
theorem natDegreeEqAeval_4 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (hvImpl : v i₀ = 1) (f : K)
    (Q : F[X]) (hAevalGtElim : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n : ℕ)
    (hQ : Q.natDegree ≤ n) (hE : ∀ i l a, (E i l a).natDegree ≤ n)
    (hR : ∀ a, (R a).natDegree ≤ n)
    (hEqImpl : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (hAevalIdentity_18 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    ∃ C' : Fin M → ι → F[X], (∀ l i, (C' l i).natDegree ≤ 2 * n) ∧
      f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
  classical
  classical
  obtain ⟨C0, hC0Impl⟩ := hf
  have hQx := aevalNeZero_4 x b hb hM hAevalGtElim
  set U : Fin M → ι → F[X] := fun l i => C0 l i / Q with hU
  set ratFuncSubmodule : Fin M → ι → F[X] := fun l i => C0 l i % Q with isLtInProof_6
  set W : Fin M → F[X] := fun a => ∑ l, ∑ i, U l i * E i l a with hW
  set C' : Fin M → ι → F[X] := fun l i => ratFuncSubmodule l i + if i = i₀ then W l else 0 with hC'
  have h1 : ∑ l, ∑ i, aeval x (C0 l i) * b l * v i = ∑ l, ∑ i, aeval x (ratFuncSubmodule l i) * b l * v i +
      aeval x Q * ∑ l, ∑ i, aeval x (U l i) * b l * v i := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← EuclideanDomain.div_add_mod (C0 l i) Q]
    simp only [hU, isLtInProof_6, map_add, map_mul]
    ring
  rw [aevalIdentity_649 x b v Q E hEqImpl U] at h1
  have h2 : ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ l, ∑ i, aeval x (ratFuncSubmodule l i) * b l * v i + ∑ a, aeval x (W a) * b a := by
    simp only [hC', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval x), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hvImpl, mul_one]
  have hFEqAeval : f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
    rw [h2, hC0Impl, h1]
  refine ⟨C', fun l i => ?_, hFEqAeval⟩
  have hNatDegreeEqBy_16 : ∀ l i, (ratFuncSubmodule l i).natDegree ≤ n := by
    intro l i
    by_cases hNatDegreeLeN_2 : Q.natDegree = 0
    · have hunit : IsUnit Q := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hAevalGtElim, hNatDegreeLeN_2]
        rfl
      simp only [isLtInProof_6, EuclideanDomain.mod_eq_zero.mpr (hunit.dvd), natDegree_zero, zero_le]
    · exact (Polynomial.natDegree_mod_lt _ hNatDegreeLeN_2).le.trans hQ
  by_cases hi : i = i₀
  swap
  · simp only [hC', hi, ite_false, add_zero]
    exact (hNatDegreeEqBy_16 l i).trans (by omega)
  subst hi
  have aevalEqEvalEval := (idealIffSubmodule x b hb v f Q hQx E R hEqImpl hAevalIdentity_18 C').1 hFEqAeval l
  have hE0 : ∀ l' a, E i l' a = if a = l' then Q else 0 := by
    intro l' a
    have h0 : ∑ a, aeval x (E i l' a - if a = l' then Q else 0) * b a = 0 := by
      have := hEqImpl i l'
      rw [hvImpl, mul_one] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← this, apply_ite (aeval x), ite_mul,
        zero_mul, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    exact sub_eq_zero.mp (hb _ h0 a)
  have hsplit : ∀ l', ∑ i', C' l' i' * E i' l' l =
      C' l' i * E i l' l + ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l := by
    intro l'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [hsplit, Finset.sum_add_distrib, hE0, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at aevalEqEvalEval
  have placeInProof_29 := eq_sub_of_add_eq aevalEqEvalEval
  have hdvd : C' l i ∣ R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l :=
    ⟨Q, placeInProof_29.symm⟩
  by_cases hz : R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l = 0
  · rw [hz] at placeInProof_29
    rcases mul_eq_zero.mp placeInProof_29 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · exact absurd h hAevalGtElim
  refine (Polynomial.natDegree_le_of_dvd hdvd hz).trans ?_
  refine (natDegree_sub_le _ _).trans (max_le ((hR l).trans (by omega)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun l' _ => natDegree_sum_le_of_forall_le _ _
    fun i' hi' => ?_
  have hi'' : i' ≠ i := Finset.ne_of_mem_erase hi'
  refine (natDegree_mul_le).trans ?_
  simp only [hC', hi'', ite_false, add_zero]
  have := hNatDegreeEqBy_16 l' i'
  have := hE i' l' l
  omega

omit [NumberField F] in
theorem coeffIdentity_128 {M N : ℕ} {ι : Type} [Fintype ι]
    (E : ι → Fin M → Fin M → F[X]) (z : Fin M × ι × Fin N → F) (a : Fin M) (e : ℕ) :
    (∑ l, ∑ i, (∑ j : Fin N, C (z (l, i, j)) * X ^ (j : ℕ)) * E i l a).coeff e =
      ∑ s : Fin M × ι × Fin N, (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 a).coeff e * z s := by
  simp only [Finset.sum_mul, finsetSum_coeff, Fintype.sum_prod_type, mul_assoc, coeff_C_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [NumberField F] in
theorem pEqCoeff_2 {N : ℕ} (p : F[X]) (hp : p.natDegree < N) :
    p = ∑ j : Fin N, C (p.coeff j) * X ^ (j : ℕ) := by
  conv_lhs => rw [p.as_sum_range' N hp]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) N]
  simp only [C_mul_X_pow_eq_monomial]

omit [NumberField F] in
theorem natDegreeLeSub_4 {N : ℕ} (w : Fin N → F) :
    (∑ j : Fin N, C (w j) * X ^ (j : ℕ)).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)

theorem coeffLeB_4 {N : ℕ} (w : Fin N → F) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, ht (w j) ≤ B) (k : ℕ) :
    ht ((∑ j : Fin N, C (w j) * X ^ (j : ℕ)).coeff k) ≤ B := by
  classical
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simpa using hw _
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  · rw [Finset.sum_eq_zero]
    · simpa using hB
    · intro j _
      rw [ite_eq_right_iff]
      intro h
      have := j.2
      omega

theorem submoduleIdentity_47 (hS : NumberFieldMatrixCondition_22) (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (hvImpl : v i₀ = 1) (f : K)
    (Q : F[X]) (hAevalGtElim : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n c : ℕ) (A : ℝ)
    (hA : 1 ≤ A) (hQ : NatDegreeCoeffCondition_10 n (c * A) Q) (hE : ∀ i l a, NatDegreeCoeffCondition_10 n (c * A) (E i l a))
    (hR : ∀ a, NatDegreeCoeffCondition_10 n (c * A) (R a))
    (hEqImpl : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (hAevalIdentity_18 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    NatDegreeCoeffCondition_12 F x b (2 * n)
      ((((M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) ^
        (M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) : ℕ) : ℝ) * (1 + c * A)) v f := by
  classical
  have hQx := aevalNeZero_4 x b hb hM hAevalGtElim
  obtain ⟨C', hdegImpl, hC'⟩ := natDegreeEqAeval_4 x b hb hM v i₀ hvImpl f Q hAevalGtElim E R n hQ.1
    (fun i l a => (hE i l a).1) (fun a => (hR a).1) hEqImpl hAevalIdentity_18 hf
  have aevalEqEvalEval := (idealIffSubmodule x b hb v f Q hQx E R hEqImpl hAevalIdentity_18 C').1 hC'
  have hCIdentity_3 : Fintype.card (Fin M × Fin (3 * n + 1)) = M * (3 * n + 1) := by simp
  have hcJ : Fintype.card (Fin M × ι × Fin (2 * n + 1)) = M * Fintype.card ι * (2 * n + 1) := by
    simp [mul_assoc]
  set equivRefl := Fintype.equivFinOfCardEq hCIdentity_3
  set finiteIndexInProof_19 := Fintype.equivFinOfCardEq hcJ
  let matrixCard_11 : Matrix (Fin (M * (3 * n + 1))) (Fin (M * Fintype.card ι * (2 * n + 1))) F :=
    Matrix.of fun r s => (X ^ ((finiteIndexInProof_19.symm s).2.2 : ℕ) *
      E (finiteIndexInProof_19.symm s).2.1 (finiteIndexInProof_19.symm s).1 (equivRefl.symm r).1).coeff (equivRefl.symm r).2
  let equivReflCoeff : Fin (M * (3 * n + 1)) → F := fun r => (R (equivRefl.symm r).1).coeff (equivRefl.symm r).2
  have hmul : ∀ (w : Fin M × ι × Fin (2 * n + 1) → F) r,
      matrixCard_11.mulVec (fun s => w (finiteIndexInProof_19.symm s)) r = (∑ l, ∑ i, (∑ j : Fin (2 * n + 1),
        C (w (l, i, j)) * X ^ (j : ℕ)) * E i l (equivRefl.symm r).1).coeff (equivRefl.symm r).2 := by
    intro w r
    rw [coeffIdentity_128]
    simp only [Matrix.mulVec, dotProduct, matrixCard_11, Matrix.of_apply]
    exact Equiv.sum_comp finiteIndexInProof_19.symm
      (fun s => (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 (equivRefl.symm r).1).coeff (equivRefl.symm r).2 * w s)
  have hCoeffIdentity_60 : ∀ l i, ∑ j : Fin (2 * n + 1), C ((C' l i).coeff j) * X ^ (j : ℕ) = C' l i :=
    fun l i => (pEqCoeff_2 _ (by have := hdegImpl l i; omega)).symm
  have hMulVecIdentity_3 : ∃ w, matrixCard_11.mulVec w = equivReflCoeff := by
    refine ⟨fun s => (C' (finiteIndexInProof_19.symm s).1 (finiteIndexInProof_19.symm s).2.1).coeff (finiteIndexInProof_19.symm s).2.2, funext fun r => ?_⟩
    have := hmul (fun s => (C' s.1 s.2.1).coeff s.2.2) r
    simp only [hCoeffIdentity_60, aevalEqEvalEval] at this
    exact this
  have hNormLeX : ∀ r s, ht (matrixCard_11 r s) ≤ c * A := by
    intro r s
    simp only [matrixCard_11, Matrix.of_apply, coeff_X_pow_mul']
    split_ifs
    · exact (hE _ _ _).2 _
    · rw [valueEqZero_19]; positivity
  have hMulIdentity_443 : ∀ r, ht (equivReflCoeff r) ≤ c * A := fun r => (hR _).2 _
  obtain ⟨w, hw, derivationInProof_133⟩ := hS F _ _ matrixCard_11 equivReflCoeff (c * A) (by positivity) hNormLeX hMulIdentity_443 hMulVecIdentity_3
  set z : Fin M × ι × Fin (2 * n + 1) → F := fun s => w (finiteIndexInProof_19 s) with hz
  have hzw : (fun s => z (finiteIndexInProof_19.symm s)) = w := funext fun s => by simp [z]
  have hPdeg : ∀ l i, (∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ)).natDegree ≤ 2 * n :=
    fun l i => (natDegreeLeSub_4 _).trans (by omega)
  refine ⟨fun l i => ∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ),
    fun l i => ⟨hPdeg l i, fun k => ?_⟩, ?_⟩
  · refine coeffLeB_4 _ (by positivity) (fun j => ?_) k
    refine (derivationInProof_133 _).trans (le_of_eq ?_)
    push_cast
    ring
  · rw [idealIffSubmodule x b hb v f Q hQx E R hEqImpl hAevalIdentity_18]
    intro a
    ext k
    by_cases hk : k < 3 * n + 1
    · have := congrFun hw (equivRefl (a, ⟨k, hk⟩))
      rw [← hzw, hmul] at this
      simpa [equivReflCoeff] using this
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · have := (hR a).1
        omega
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
            (add_le_add (hPdeg l i) (hE i l a).1)) ?_
        omega

end FilterCondition

end Corollaries.Curves.ModEqZeroIsUnitIffDegreeEqZeroTheory
