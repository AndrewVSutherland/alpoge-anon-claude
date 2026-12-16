module
public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def natDegreeIdentity (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem rangeIdentity_13 (D : ℕ) (q : k[X]) (x y : A) :
    natDegreeIdentity D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  simp only [natDegreeIdentity, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem formEqSym (D : ℕ) (p q : k[X]) (x y : A) : natDegreeIdentity D (p + q) x y = natDegreeIdentity D p x y + natDegreeIdentity D q x y := by
  simp [natDegreeIdentity, homogenize_add]

theorem subIdentity_80 (D : ℕ) (p q : k[X]) (x y : A) : natDegreeIdentity D (p - q) x y = natDegreeIdentity D p x y - natDegreeIdentity D q x y := by
  simp [natDegreeIdentity, homogenize_sub]

theorem mulEqAlgebraMap (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    natDegreeIdentity D (C c * q) x y = algebraMap k A c * natDegreeIdentity D q x y := by simp [natDegreeIdentity, homogenize_C_mul]

theorem fromBlocksIdentity_3 {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    natDegreeIdentity D (∑ i ∈ s, q i) x y = ∑ i ∈ s, natDegreeIdentity D (q i) x y := by simp [natDegreeIdentity, homogenize_finsetSum]

theorem valueEqZero_91 (D : ℕ) (x y : A) : natDegreeIdentity D (1 : k[X]) x y = y ^ D := by simp [natDegreeIdentity, homogenize_one]

theorem mulIdentity_68 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    natDegreeIdentity (D + E) (p * q) x y = natDegreeIdentity D p x y * natDegreeIdentity E q x y := by
  rw [natDegreeIdentity, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem natDegreeLeN_4 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem keyMvPolynomial_2 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    natDegreeIdentity n (L ^ n) x y = natDegreeIdentity 1 L x y ^ n := by
  induction n with
  | zero => simp [valueEqZero_91]
  | succ n ih => rw [pow_succ, mulIdentity_68 (natDegreeLeN_4 hL n) hL, ih, pow_succ]

theorem addEqAlgebraMap (a b : k) (x y : A) :
    natDegreeIdentity 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [rangeIdentity_13, Finset.sum_range_succ, coeff_C, coeff_X]
  ring

theorem mulEqPow_13 (D : ℕ) (q : k[X]) (c x y : A) : natDegreeIdentity D q (c * x) (c * y) = c ^ D * natDegreeIdentity D q x y := by
  rw [rangeIdentity_13, rangeIdentity_13, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (Finset.mem_range_succ_iff.mp hi)]
  ring

theorem qIdentity_4 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : natDegreeIdentity D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem evalIdentity_272 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : natDegreeIdentity D q v 1 = q.eval v := by
  rw [natDegreeIdentity, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem coeffIdentity_141 (D : ℕ) (q : k[X]) : natDegreeIdentity D q (1 : k) 0 = q.coeff D := by
  rw [rangeIdentity_13, Finset.sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ => .inr (by omega)

theorem natDegreeBound_4 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (natDegreeIdentity D q L L').natDegree ≤ D := by
  rw [rangeIdentity_13]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Polynomial.algebraMap_eq, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (add_le_add (natDegreeLeN_4 hL i) (natDegreeLeN_4 hL' _)).trans
    (Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)).le

theorem rangeIdentitySumCongrEq (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    natDegreeIdentity D (natDegreeIdentity D q L L') x y = natDegreeIdentity D q (natDegreeIdentity 1 L x y) (natDegreeIdentity 1 L' x y) := by
  rw [rangeIdentity_13 D q L L', fromBlocksIdentity_3, rangeIdentity_13]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := mulIdentity_68 (natDegreeLeN_4 hL i) (natDegreeLeN_4 hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at hm
  rw [Polynomial.algebraMap_eq, mul_assoc, mulEqAlgebraMap, hm, keyMvPolynomial_2 hL, keyMvPolynomial_2 hL', mul_assoc]

def pxImpl (s : OnePoint k) : k := s.elim 1 id
def pyImpl (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := natDegreeIdentity D q (pxImpl s) (pyImpl s)
def natDegreeNeEval (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem natDegreeBound_3 (f g : k[X]) : f.natDegree ≤ maxNatDegree f g := le_max_left _ _

theorem natDegreeBound_2 (f g : k[X]) : g.natDegree ≤ maxNatDegree f g := le_max_right _ _

theorem onePointEqCoeff (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := coeffIdentity_141 D q

theorem evalIdentity_13 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := evalIdentity_272 hq v

theorem natDegreeLeOne (s : OnePoint k) : (natDegreeNeEval s).natDegree ≤ 1 := by
  cases s with | infty => simp [natDegreeNeEval] | coe v => exact natDegree_X_sub_C_le (r := v)

theorem valueNeZero_37 (s : OnePoint k) : natDegreeNeEval s ≠ 0 := by
  cases s with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v

theorem valueEqZero_292 (s : OnePoint k) : val 1 (natDegreeNeEval s) s = 0 := by
  cases s with
  | infty => rw [onePointEqCoeff]; simp [natDegreeNeEval, coeff_one]
  | coe v => rw [evalIdentity_13 (natDegreeLeOne _)]; simp [natDegreeNeEval]

theorem lEqMul {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * natDegreeNeEval s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [onePointEqCoeff, natDegreeNeEval]⟩
  | coe v =>
    rw [evalIdentity_13 hL] at h; simp at h
    refine ⟨a, ?_⟩
    rw [show b = -(a * v) by linear_combination h]
    simp [natDegreeNeEval]
    ring

theorem isCoprimeInProof_4 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (natDegreeNeEval s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [evalIdentity_13 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem elimVAddIdentity_2 (l : OnePoint k) (f g : k[X]) : elimVAdd l f g = natDegreeIdentity 1 (natDegreeNeEval l) g f := by
  cases l with
  | infty => show f = natDegreeIdentity 1 (1 : k[X]) g f; rw [valueEqZero_91, pow_one]
  | coe v =>
    rw [show natDegreeNeEval (v : OnePoint k) = C 1 * X + C (-v) by simp [natDegreeNeEval, sub_eq_add_neg], addEqAlgebraMap]
    show g - C v * f = _; simp [Polynomial.algebraMap_eq]; ring

theorem matrixIdentityIdentity_3 (f g : k[X]) (s : OnePoint k) :
    onePoint_4 f g s = matrixIdentity_3 (val (maxNatDegree f g) f s) (val (maxNatDegree f g) g s) := by
  cases s with
  | infty => rw [onePointEqCoeff, onePointEqCoeff]; rfl
  | coe v => rw [evalIdentity_13 (natDegreeBound_3 f g), evalIdentity_13 (natDegreeBound_2 f g)]; rfl

theorem vAddIffNatDegree {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ vAdd b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = natDegreeNeEval b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h => ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem vAddIdentity_12 (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    vAdd b D (C c * q) = vAdd b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  cases b with
  | infty => show D - (C c * q).natDegree = D - q.natDegree; rw [natDegree_C_mul hc]
  | coe v =>
    show rootMultiplicity v (C c * q) = rootMultiplicity v q
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq), rootMultiplicity_C, zero_add]

private theorem leadingCoeffEqZeroLeadingCoeff {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (maxNatDegree f g) = 0)
    (hg : g.coeff (maxNatDegree f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [maxNatDegree, hgd] using hg
  exact not_isUnit_zero (isCoprime_zero_left.mp h)

theorem inftyPushNe {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (maxNatDegree f g) f s ≠ 0 ∨ val (maxNatDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [onePointEqCoeff, onePointEqCoeff]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact leadingCoeffEqZeroLeadingCoeff h e hc.1 hc.2
    · have e' : maxNatDegree g f = maxNatDegree f g := max_comm _ _
      exact leadingCoeffEqZeroLeadingCoeff h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [evalIdentity_13 (natDegreeBound_3 f g), evalIdentity_13 (natDegreeBound_2 f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

theorem dIdentity_4 {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : maxNatDegree f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [onePointEqCoeff] at h <;> simp [maxNatDegree, le_natDegree_of_ne_zero h]

private theorem matrixIdentityEqOnePoint_2 (y : k) : matrixIdentity_3 0 y = OnePoint.infty := by simp [matrixIdentity_3]
private theorem matrixIdentityEqOnePoint {x : k} (hx : x ≠ 0) (y : k) : matrixIdentity_3 x y = ((y / x : k) : OnePoint k) := by
  simp [matrixIdentity_3, hx]

theorem aevalAevalIdentity_2 {c : k} (hc : c ≠ 0) (x y : k) : matrixIdentity_3 (c * x) (c * y) = matrixIdentity_3 x y := by
  by_cases hx : x = 0 <;> simp [matrixIdentity_3, hx, hc, mul_div_mul_left]

theorem cNeMatrixIdentity {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * pxImpl (matrixIdentity_3 x y) ∧ x = c * pyImpl (matrixIdentity_3 x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [matrixIdentityEqOnePoint_2]
    exact ⟨y, by simpa using h, (mul_one y).symm, (mul_zero y).symm⟩
  · rw [matrixIdentityEqOnePoint hx]; exact ⟨x, hx, (mul_div_cancel₀ y hx).symm, (mul_one x).symm⟩

end ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory
