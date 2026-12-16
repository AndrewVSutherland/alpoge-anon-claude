import P.FixedDegreeWittMethod.WittCoordinateIdeals.Index

noncomputable section

namespace Arithmetic.FixedDegree

open MvPolynomial
open scoped Pointwise

variable {A ι : Type} [CommRing A]

private def idealMvPolynomial_40 (n : ℕ) : Ideal (MvPolynomial ι A) where
  carrier := {p | ∀ a ∈ p.support, n ≤ a.degree}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    classical
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hp a h, hq a h]
  smul_mem' := by
    intro r p hp a ha
    classical
    obtain ⟨b, -, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul r p ha)
    rw [map_add]
    exact (hp d hd).trans (Nat.le_add_left _ _)

private theorem pMembership_15 (p : MvPolynomial ι A) : p ∈ idealMvPolynomial_40 0 :=
  fun _ _ => Nat.zero_le _

private theorem idealBound_25 {m n : ℕ} (h : m ≤ n) :
    (idealMvPolynomial_40 n : Ideal (MvPolynomial ι A)) ≤ idealMvPolynomial_40 m :=
  fun _ hp a ha => h.trans (hp a ha)

private theorem mulMemAdd_22 {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ idealMvPolynomial_40 m)
    (hq : q ∈ idealMvPolynomial_40 n) : p * q ∈ idealMvPolynomial_40 (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)

private theorem mvPolynomialMembership_31 (j : ι) : (X j : MvPolynomial ι A) ∈ idealMvPolynomial_40 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha

private theorem coeffEqZero_51 {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ idealMvPolynomial_40 n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)

private theorem mulMemAdd_13 {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ idealMvPolynomial_40 β) (hx' : x' ∈ idealMvPolynomial_40 α) (hx : x - x' ∈ idealMvPolynomial_40 (n + α - 1))
    (hy' : y - y' ∈ idealMvPolynomial_40 (n + β - 1)) : x * y - x' * y' ∈ idealMvPolynomial_40 (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (idealBound_25 ?_ (mulMemAdd_22 hx hy))
    (idealBound_25 ?_ (mulMemAdd_22 hx' hy')) <;> omega

private theorem powMembership_42 {x : MvPolynomial ι A} (hx : x ∈ idealMvPolynomial_40 1) (e : ℕ) :
    x ^ e ∈ idealMvPolynomial_40 e := by
  induction e with
  | zero => exact pMembership_15 _
  | succ e ih => rw [pow_succ]; exact mulMemAdd_22 ih hx

private theorem powMemDep_3 {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ idealMvPolynomial_40 1)
    (hy : y ∈ idealMvPolynomial_40 1) (hxy : x - y ∈ idealMvPolynomial_40 n) (e : ℕ) :
    x ^ e - y ^ e ∈ idealMvPolynomial_40 (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact mulMemAdd_13 (α := e) (β := 1) hx (powMembership_42 hy e) ih (by simpa using hxy)

private theorem prodMemSupport {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ idealMvPolynomial_40 1)
    (hvImpl : ∀ i, v i ∈ idealMvPolynomial_40 1) (huv : ∀ i, u i - v i ∈ idealMvPolynomial_40 n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ idealMvPolynomial_40 (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ idealMvPolynomial_40 (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using pMembership_15 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨mulMemAdd_22 (powMembership_42 (hu i) _) ih.1,
      mulMemAdd_13 ih.1 (powMembership_42 (hvImpl i) _) (powMemDep_3 (hu i) (hvImpl i) (huv i) _)
        ih.2⟩

private theorem aevalEqSupport_7 (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]

private theorem aevalMembership_12 {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ idealMvPolynomial_40 1)
    {p : MvPolynomial ι A} (hp : p ∈ idealMvPolynomial_40 k) : aeval u p ∈ idealMvPolynomial_40 k := by
  rw [aevalEqSupport_7]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (prodMemSupport (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact idealBound_25 (hp a ha) this

private theorem aevalMemDep_2 {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ idealMvPolynomial_40 1) (hvImpl : ∀ i, v i ∈ idealMvPolynomial_40 1) (huv : ∀ i, u i - v i ∈ idealMvPolynomial_40 n)
    {p : MvPolynomial ι A} (hp : p ∈ idealMvPolynomial_40 k) :
    aeval u p - aeval v p ∈ idealMvPolynomial_40 (n + k - 1) := by
  rw [aevalEqSupport_7, aevalEqSupport_7, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (idealBound_25 ?_ (prodMemSupport hu hvImpl huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega

private theorem aevalIdentity_52 (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

section Matrix

variable [Fintype ι]

private def mvPolynomialInProof_595 (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j

private theorem mvPolynomialIdentity_212 (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    mvPolynomialInProof_595 M (mvPolynomialInProof_595 N y) i = mvPolynomialInProof_595 (M * N) y i := by
  simp only [mvPolynomialInProof_595, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

private theorem mvPolynomialIdentity_312 [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    mvPolynomialInProof_595 1 y i = y i := by
  simp [mvPolynomialInProof_595, Matrix.one_apply]

private theorem mvPolynomialIdentity_296 (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    mvPolynomialInProof_595 M y i - mvPolynomialInProof_595 M z i = mvPolynomialInProof_595 M (fun j => y j - z j) i := by
  simp [mvPolynomialInProof_595, mul_sub, Finset.sum_sub_distrib]

private theorem mvPolynomialMemI {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : mvPolynomialInProof_595 M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)

private theorem aevalEqMvPolynomial_6 (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (mvPolynomialInProof_595 M X i) = mvPolynomialInProof_595 M g i := by
  simp [mvPolynomialInProof_595, algebraMap_eq]

private theorem mvPolynomialIdentity_300 (M : Matrix ι ι A) (i j : ι) :
    (mvPolynomialInProof_595 M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [mvPolynomialInProof_595, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem mvPolynomialEqZero_51 (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (mvPolynomialInProof_595 M X i).coeff a = 0 := by
  classical
  simp only [mvPolynomialInProof_595, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]

private def matrixInProof_432 (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)

private def mvPolynomialInProof_631 (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - mvPolynomialInProof_595 (matrixInProof_432 h) X i

private theorem mvPolynomialIdentity_295 (h : ι → MvPolynomial ι A) (i : ι) :
    h i = mvPolynomialInProof_595 (matrixInProof_432 h) X i + mvPolynomialInProof_631 h i := by
  simp [mvPolynomialInProof_631]

private theorem mvPolynomialMembership_44 {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    mvPolynomialInProof_631 h i ∈ idealMvPolynomial_40 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [mvPolynomialInProof_631, coeff_sub, h0, mvPolynomialEqZero_51 _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [mvPolynomialInProof_631, coeff_sub, mvPolynomialIdentity_300, matrixInProof_432, Matrix.of_apply, sub_self]

end Matrix

private def CoeffDegreeCondition_2 (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ idealMvPolynomial_40 k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)

private theorem addLeMax_8 {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have e3Impl : 3 * c * d = 3 * (c * d) := by ring
  have e4 : 2 * c * k = 2 * (c * k) := by ring
  have e5 : 3 * c * e = 3 * (c * e) := by ring
  have e6 : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, e3Impl, e4, e5, e6]
  omega

private theorem addLeMul_21 {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega

private theorem stepEqRead {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega

section Bounds

variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul

private theorem CoeffDegreeCondition_2.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : CoeffDegreeCondition_2 Φ c k f)
    (hg : CoeffDegreeCondition_2 Φ c l g) : CoeffDegreeCondition_2 Φ c (k + l) (f * g) := by
  refine ⟨mulMemAdd_22 hf.1 hg.1, fun a => ?_⟩
  classical
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ∈ f.support
  swap
  · rw [notMem_support_iff.1 hx1, zero_mul]; exact zero_mem _
  by_cases hx2 : x.2 ∈ g.support
  swap
  · rw [notMem_support_iff.1 hx2, mul_zero]; exact zero_mem _
  have hd : x.1.degree + x.2.degree = a.degree := by rw [← hx, map_add]
  have := hmul _ _ _ _ (hf.2 x.1) (hg.2 x.2)
  rwa [← addLeMax_8 (hf.1 _ hx1) (hg.1 _ hx2), hd] at this

include h1 in
private theorem CoeffDegreeCondition_2.prodMemCard_2 {u : ι → MvPolynomial ι A}
    (hu : ∀ i, CoeffDegreeCondition_2 Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    CoeffDegreeCondition_2 Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have honeImpl : CoeffDegreeCondition_2 Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨pMembership_15 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have hpowImpl : ∀ i n, CoeffDegreeCondition_2 Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using honeImpl
    | succ n ih => rw [pow_succ]; exact CoeffDegreeCondition_2.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using honeImpl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact CoeffDegreeCondition_2.mul hmul (hpowImpl i _) ih

variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)

omit hmul in
include h0 hc in
private theorem mvPolynomialMembership_29 (j : ι) (b : ι →₀ ℕ) : (mvPolynomialInProof_631 h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (mvPolynomialInProof_631 h j).support
  · have := mvPolynomialMembership_44 h0 j b hb
    rw [mvPolynomialInProof_631, coeff_sub, mvPolynomialEqZero_51 _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _

include hmono h1 h0 hc in
private theorem aevalMemDegree_2 {g : ι → MvPolynomial ι A}
    (hg : ∀ i, CoeffDegreeCondition_2 Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (mvPolynomialInProof_631 h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [aevalEqSupport_7, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := mvPolynomialMembership_44 h0 j b hb
    have hP := CoeffDegreeCondition_2.prodMemCard_2 h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (addLeMul_21 hb2 (hP.1 a ha))
        (hmul _ _ _ _ (mvPolynomialMembership_29 h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _

private def mvPolynomialInProof_668 (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  mvPolynomialInProof_595 B (fun j => X j - aeval g (mvPolynomialInProof_631 h j)) i

include hmono h1 h0 hc in
private theorem mvPolynomialInProof_541 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, CoeffDegreeCondition_2 Φ c 1 (g i)) (i : ι) :
    CoeffDegreeCondition_2 Φ c 1 (mvPolynomialInProof_668 h B g i) := by
  have hordImpl : mvPolynomialInProof_668 h B g i ∈ idealMvPolynomial_40 1 :=
    mvPolynomialMemI B (fun j => sub_mem (mvPolynomialMembership_31 j) (idealBound_25 (by norm_num)
      (aevalMembership_12 (fun l => (hg l).1) (mvPolynomialMembership_44 h0 j)))) i
  refine ⟨hordImpl, fun a => ?_⟩
  by_cases ha : a ∈ (mvPolynomialInProof_668 h B g i).support
  · have hd := hordImpl a ha
    rw [mvPolynomialInProof_668, mvPolynomialInProof_595, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (stepEqRead hd)
      (hmul _ _ _ _ (hB i j) (aevalMemDegree_2 hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _

include hmono h1 h0 hc in
private theorem cardIdentity_70 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, CoeffDegreeCondition_2 Φ c 1 ((mvPolynomialInProof_668 h B)^[n] 0 i)) ∧
      ∀ i, (mvPolynomialInProof_668 h B)^[n + 1] 0 i - (mvPolynomialInProof_668 h B)^[n] 0 i ∈ idealMvPolynomial_40 (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, CoeffDegreeCondition_2 Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (mvPolynomialInProof_541 hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (mvPolynomialInProof_668 h B)^[n + 1] 0 = mvPolynomialInProof_668 h B ((mvPolynomialInProof_668 h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (mvPolynomialInProof_668 h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := mvPolynomialInProof_541 hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [mvPolynomialInProof_668, mvPolynomialInProof_668, mvPolynomialIdentity_296]
    refine mvPolynomialMemI B (fun j => ?_) i
    have := aevalMemDep_2 (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (mvPolynomialMembership_44 h0 j)
    have e : X j - aeval (mvPolynomialInProof_668 h B s) (mvPolynomialInProof_631 h j) - (X j - aeval s (mvPolynomialInProof_631 h j)) =
        -(aeval (mvPolynomialInProof_668 h B s) (mvPolynomialInProof_631 h j) - aeval s (mvPolynomialInProof_631 h j)) := by ring
    rw [e]
    exact neg_mem (idealBound_25 (by omega) this)

end Bounds

private theorem mvPolynomialMembership_51 [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (hAlgebraMapIdentity_8 : B * matrixInProof_432 h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, CoeffDegreeCondition_2 Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ idealMvPolynomial_40 (t + 1)) ∧
      ∀ i, g i - mvPolynomialInProof_595 B X i ∈ idealMvPolynomial_40 2 := by
  have hlowerEq : matrixInProof_432 h * B = 1 := mul_eq_one_comm.1 hAlgebraMapIdentity_8
  obtain ⟨hbs, hdiff⟩ := cardIdentity_70 hmono h1 hmul h0 hc hB t
  refine ⟨(mvPolynomialInProof_668 h B)^[t + 1] 0, (cardIdentity_70 hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (mvPolynomialInProof_668 h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := mvPolynomialInProof_541 hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hlinImpl : mvPolynomialInProof_595 (matrixInProof_432 h) (mvPolynomialInProof_668 h B s) i = X i - aeval s (mvPolynomialInProof_631 h i) := by
      rw [show mvPolynomialInProof_668 h B s = mvPolynomialInProof_595 B (fun j => X j - aeval s (mvPolynomialInProof_631 h j)) from rfl,
        mvPolynomialIdentity_212, hlowerEq, mvPolynomialIdentity_312]
    rw [mvPolynomialIdentity_295 h i, map_add, aevalEqMvPolynomial_6, hlinImpl]
    have := aevalMemDep_2 (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (mvPolynomialMembership_44 h0 i)
    have e : X i - aeval s (mvPolynomialInProof_631 h i) + aeval (mvPolynomialInProof_668 h B s) (mvPolynomialInProof_631 h i) - X i =
        aeval (mvPolynomialInProof_668 h B s) (mvPolynomialInProof_631 h i) - aeval s (mvPolynomialInProof_631 h i) := by ring
    rw [e]
    exact idealBound_25 (by omega) this
  · rw [mvPolynomialInProof_668, mvPolynomialIdentity_296]
    refine mvPolynomialMemI B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (aevalMembership_12 (fun l => (hbs l).1) (mvPolynomialMembership_44 h0 j))

theorem hmonoCoeff : AddSubgroupMvPolynomialCondition := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB hAlgebraMapIdentity_8
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have hDivLeOneIdentity : B * matrixInProof_432 h = 1 := hAlgebraMapIdentity_8
  obtain ⟨g, hgb, hMulEqOne_3, hGEqPolynomial⟩ := mvPolynomialMembership_51 Φ c t h B hmono h1 hmul h0 hc hB hDivLeOneIdentity
  have hMatrixIdentity_74 : matrixInProof_432 g = B := by
    ext i j
    have := coeffEqZero_51 (hGEqPolynomial i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, mvPolynomialIdentity_300, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => coeffEqZero_51 (hgb i).1 (by simp)
  obtain ⟨k, hkbImpl, hgk, -⟩ := mvPolynomialMembership_51 (fun _ => (⊤ : AddSubgroup A)) 0 t g (matrixInProof_432 h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [hMatrixIdentity_74]; exact mul_eq_one_comm.1 hDivLeOneIdentity)
  have hg1 : ∀ i, g i ∈ idealMvPolynomial_40 1 := fun i => (hgb i).1
  have hk1Impl : ∀ i, k i ∈ idealMvPolynomial_40 1 := fun i => (hkbImpl i).1
  have hh1Impl : ∀ i, h i ∈ idealMvPolynomial_40 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ idealMvPolynomial_40 (t + 1) := by
    intro i
    have hAevalEqAevalMembership : ∀ j, aeval k (g j) ∈ idealMvPolynomial_40 1 := fun j => aevalMembership_12 hk1Impl (hg1 j)
    have e1 := aevalMemDep_2 hAevalEqAevalMembership mvPolynomialMembership_31 hgk (hh1Impl i)
    rw [aeval_X_left_apply, ← aevalIdentity_52] at e1
    have e2 := aevalMembership_12 hk1Impl (hMulEqOne_3 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => hMulEqOne_3 i a ha, fun a ha => ?_⟩⟩
  have e3Impl := aevalMemDep_2 hh1Impl hk1Impl hhk (hg1 i)
  have := add_mem e3Impl (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ idealMvPolynomial_40 (t + 1)) a ha

end Arithmetic.FixedDegree
