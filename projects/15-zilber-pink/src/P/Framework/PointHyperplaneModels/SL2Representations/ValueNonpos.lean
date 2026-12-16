module
public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

variable {k : Type} [Field k]

@[simp] theorem elimVAddEqF (f g : k[X]) : elimVAdd OnePoint.infty f g = f := rfl
@[simp] theorem elimVAddEqMul (v : k) (f g : k[X]) : elimVAdd (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem vAddEqNatDegree (D : ℕ) (q : k[X]) : vAdd OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem vAddEqMultiplicity (v : k) (D : ℕ) (q : k[X]) :
    vAdd (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem natDegreeBound_3 (f g : k[X]) : f.natDegree ≤ maxNatDegree f g := le_max_left _ _
theorem natDegreeBound_2 (f g : k[X]) : g.natDegree ≤ maxNatDegree f g := le_max_right _ _

theorem natDegreeBound_5 (l : OnePoint k) (f g : k[X]) :
    (elimVAdd l f g).natDegree ≤ maxNatDegree f g := by
  cases l with
  | infty => exact natDegreeBound_3 f g
  | coe v =>
    exact (natDegree_sub_le _ _).trans
      (max_le (natDegreeBound_2 f g)
        ((natDegree_C_mul_le v f).trans (natDegreeBound_3 f g)))

private theorem rootMultiplicityLeNatDegree {q : k[X]} (S : Finset k) :
    ∑ x ∈ S, rootMultiplicity x q ≤ q.natDegree := by
  classical
  calc ∑ x ∈ S, rootMultiplicity x q = ∑ x ∈ S, q.roots.count x := by simp [count_roots]
    _ ≤ ∑ x ∈ S ∪ q.roots.toFinset, q.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card q.roots := Multiset.sum_count_eq_card fun x hx => by simp [hx]
    _ ≤ q.natDegree := card_roots' q

theorem vAddLeD {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, vAdd v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  have hN : N ⊆ insert OnePoint.infty (S.map e) := by
    intro v hvImpl
    cases v with
    | infty => exact Finset.mem_insert_self _ _
    | coe x => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (by simpa [S] using hvImpl))
  calc ∑ v ∈ N, vAdd v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), vAdd v D q :=
        Finset.sum_le_sum_of_subset hN
    _ = (D - q.natDegree) + ∑ x ∈ S, rootMultiplicity x q := by
        rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
        rfl
    _ ≤ (D - q.natDegree) + q.natDegree := Nat.add_le_add_left (rootMultiplicityLeNatDegree S) _
    _ = D := Nat.sub_add_cancel hD

theorem vAddLeD_2 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    vAdd v D q ≤ D := by
  simpa using vAddLeD hq hD {v}

theorem rootMultiplicityIdentity {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem vAddIdentity_3 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    vAdd v (n * D) (q ^ n) = n * vAdd v D q := by
  cases v with
  | infty =>
    show n * D - (q ^ n).natDegree = n * (D - q.natDegree)
    rw [natDegree_pow, mul_tsub]
  | coe x => exact rootMultiplicityIdentity hq x n

theorem powEqMul_12 (f g : k[X]) (n : ℕ) : maxNatDegree (f ^ n) (g ^ n) = n * maxNatDegree f g := by
  unfold maxNatDegree
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

theorem valueEqZero_142 {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : elimVAdd l f g = 0) :
    maxNatDegree f g = 0 := by
  cases l with
  | infty =>
    have hf : f = 0 := hl
    subst hf
    have hg := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
    simp [maxNatDegree, hg]
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.mp hl
    subst hg
    have hf := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have hvf := natDegree_C_mul_le v f
    unfold maxNatDegree
    omega

theorem lIdentity_5 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : elimVAdd l f g = 0) (hl' : elimVAdd l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l with
  | infty =>
    cases l' with
    | infty => rfl
    | coe w => exact absurd hl' (hinf w hl)
  | coe v =>
    cases l' with
    | infty => exact absurd hl (hinf v hl')
    | coe w =>
      have hvImpl : g - C v * f = 0 := hl
      have hw : g - C w * f = 0 := hl'
      have hf : f ≠ 0 := fun hf => hinf v hf hvImpl
      have hC : C v * f = C w * f := by linear_combination hw - hvImpl
      rw [C_inj.mp (mul_right_cancel₀ hf hC)]

theorem stepBoundEqMin (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : elimVAdd l f g ≠ 0) :
    stepBoundInProof_2 a b l f g = min (a : ℤ) (2 * vAdd b (maxNatDegree f g) (elimVAdd l f g) - a) := by
  simp only [stepBoundInProof_2, hl, ↓reduceIte]

theorem stepBoundLeA (a : ℕ) (b l : OnePoint k) (f g : k[X]) : stepBoundInProof_2 a b l f g ≤ a := by
  unfold stepBoundInProof_2
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem cardBound_52 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : maxNatDegree f g = 0) : matrixIdentityOnePoint (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have htermImpl : ∀ v ∈ N,
      stepBoundInProof_2 a v v f g ≤ -a + if elimVAdd v f g = 0 then 2 * (a : ℤ) else 0 := by
    intro v _
    by_cases h0 : elimVAdd v f g = 0
    · simp only [h0, ↓reduceIte]
      linarith [stepBoundLeA a v v f g]
    · simp only [h0, ↓reduceIte]
      rw [stepBoundEqMin a v v h0, hD]
      have h00Impl : vAdd v 0 (elimVAdd v f g) = 0 :=
        Nat.le_zero.mp (vAddLeD_2 h0 ((natDegreeBound_5 v f g).trans hD.le) v)
      rw [h00Impl]
      simp
  have honeImpl : (N.filter fun v => elimVAdd v f g = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      lIdentity_5 h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsum := Finset.sum_le_sum htermImpl
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hone' : ((N.filter fun v => elimVAdd v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast honeImpl
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hMatrixBound : matrixIdentityOnePoint (fun _ => a) N f g = ∑ v ∈ N, stepBoundInProof_2 a v v f g := by
    simp [matrixIdentityOnePoint, stepBoundOnePoint, hD]
  rw [hMatrixBound]
  nlinarith

theorem minIdentity_2 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : maxNatDegree f g ≠ 0) :
    matrixIdentityOnePoint (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * vAdd v (maxNatDegree f g) (elimVAdd v f g) - a) - 2 * maxNatDegree f g := by
  unfold matrixIdentityOnePoint stepBoundOnePoint
  congr 1
  exact Finset.sum_congr rfl fun v _ =>
    stepBoundEqMin a v v fun h0 => hD (valueEqZero_142 h h0)

theorem vAddBound {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) (v : OnePoint k) :
    vAdd v (maxNatDegree f g) (elimVAdd v f g) ≤ maxNatDegree f g :=
  vAddLeD_2 (fun h0 => hD (valueEqZero_142 h h0)) (natDegreeBound_5 v f g) v

theorem cardBound_92 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : maxNatDegree f g ≠ 0) :
    matrixIdentityOnePoint (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * maxNatDegree f g - a) - 2 * maxNatDegree f g := by
  rw [minIdentity_2 a N h hD]
  have hsum : ∑ v ∈ N, min (a : ℤ) (2 * vAdd v (maxNatDegree f g) (elimVAdd v f g) - a) ≤
      ∑ v ∈ N, min (a : ℤ) (2 * maxNatDegree f g - a) :=
    Finset.sum_le_sum fun v _ =>
      min_le_min le_rfl (by
        have := vAddBound h hD v
        omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem valueNonpos_7 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : matrixIdentityOnePoint (fun _ => a) N f g ≤ 0 := by
  by_cases hD : maxNatDegree f g = 0
  · simpa [h2] using cardBound_52 a N h hD
  · have ht := cardBound_92 a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    linarith [min_le_left (a : ℤ) (2 * maxNatDegree f g - a), min_le_right (a : ℤ) (2 * maxNatDegree f g - a)]

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
