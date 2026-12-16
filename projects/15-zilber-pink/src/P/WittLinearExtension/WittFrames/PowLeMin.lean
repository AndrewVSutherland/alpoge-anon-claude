module
public import P.Framework.PointHyperplaneModels.SL2Representations.SubMembership
public import P.Framework.PointHyperplaneModels.SL2Representations.ZModGtSubMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ComplexCarrier
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

section Field
variable {k : Type} [Field k]

theorem onePointEqV {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (hvImpl : elimVAdd v f g = 0 ∨ vAdd v (maxNatDegree f g) (elimVAdd v f g) ≠ 0) : onePoint_4 f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (maxNatDegree f g) = 0 := by
      rcases hvImpl with hvImpl | hvImpl
      · simp only [OnePointInftyTheory.elimVAddEqF] at hvImpl
        simp [hvImpl]
      · simp only [OnePointInftyTheory.elimVAddEqF, OnePointInftyTheory.vAddEqNatDegree] at hvImpl
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [onePoint_4, matrixIdentity_3, hf]
  | coe v =>
    have oneLeExpExp : g.eval v - v * f.eval v = 0 := by
      rcases hvImpl with hvImpl | hvImpl
      · simp only [OnePointInftyTheory.elimVAddEqMul] at hvImpl
        have := congrArg (Polynomial.eval v) hvImpl
        simpa using this
      · simp only [OnePointInftyTheory.elimVAddEqMul, OnePointInftyTheory.vAddEqMultiplicity] at hvImpl
        have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hvImpl)).2
        simpa [IsRoot] using hr
    have hf : f.eval v ≠ 0 := by
      intro rEqZero
      have hg0 : g.eval v = 0 := by rw [rEqZero, mul_zero, sub_zero] at oneLeExpExp; exact oneLeExpExp
      obtain ⟨u, w, huw⟩ := h
      have := congrArg (Polynomial.eval v) huw
      simp [rEqZero, hg0] at this
    have hg : g.eval v = v * f.eval v := sub_eq_zero.mp oneLeExpExp
    have hl : onePoint_4 f g (v : OnePoint k) = matrixIdentity_3 (f.eval v) (g.eval v) := rfl
    rw [hl, matrixIdentity_3, if_neg hf, hg, mul_div_assoc, div_self hf, mul_one]

theorem stepBoundIdentity_5 {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (hvImpl : onePoint_4 f g v ≠ v) : stepBoundInProof_2 a v v f g = -(a : ℤ) := by
  have h0 : elimVAdd v f g ≠ 0 := fun h0 => hvImpl (onePointEqV h (Or.inl h0))
  have h1 : vAdd v (maxNatDegree f g) (elimVAdd v f g) = 0 := by
    by_contra h1
    exact hvImpl (onePointEqV h (Or.inr h1))
  rw [OnePointInftyTheory.stepBoundEqMin a v v h0, h1]
  omega

open Classical in
theorem onePointIdentity_41 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    matrixIdentityOnePoint a N f g ≤ ∑ v ∈ N with onePoint_4 f g v = v, (a v : ℤ) - ∑ v ∈ N with onePoint_4 f g v ≠ v, (a v : ℤ) -
      2 * maxNatDegree f g := by
  unfold matrixIdentityOnePoint stepBoundOnePoint
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => onePoint_4 f g v = v)]
  have h1 : ∑ v ∈ N with onePoint_4 f g v = v, stepBoundInProof_2 (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with onePoint_4 f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => OnePointInftyTheory.stepBoundLeA _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ onePoint_4 f g v = v, stepBoundInProof_2 (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ onePoint_4 f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v hvImpl => stepBoundIdentity_5 h (a v) (Finset.mem_filter.mp hvImpl).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
theorem filterLeAdd (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => onePoint_4 f g v = v).card ≤ maxNatDegree f g + 1 := by
  set D := maxNatDegree f g with denInProof_12
  set q := g - f * X with hq
  have hq0Impl : q ≠ 0 := sub_ne_zero.mpr hX
  have hfDImpl := OnePointInftyTheory.natDegreeBound_3 f g
  have hDiscrEqOne := OnePointInftyTheory.natDegreeBound_2 f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := by
    intro M hM
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have coeffCondition_101 : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  have honeImpl : ∀ v ∈ N.filter fun v => onePoint_4 f g v = v, 1 ≤ vAdd v (D + 1) q := by
    intro v hvImpl
    have hfix := (Finset.mem_filter.mp hvImpl).2
    induction v using OnePoint.rec with
    | infty =>
      have hf : f.coeff D = 0 := by
        by_contra hf
        have hl : onePoint_4 f g OnePoint.infty = matrixIdentity_3 (f.coeff D) (g.coeff D) := rfl
        rw [hl, matrixIdentity_3, if_neg hf] at hfix
        exact OnePoint.coe_ne_infty _ hfix
      have hNatDegreeEqBy_18 : q.natDegree ≤ D := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro M hM
        obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with algebraMapInProof_159 | algebraMapInProof_159
        · rw [hcoeff M (by omega), ← algebraMapInProof_159, hf, neg_zero]
        · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
      rw [OnePointInftyTheory.vAddEqNatDegree]
      omega
    | coe v =>
      have hl : onePoint_4 f g (v : OnePoint k) = matrixIdentity_3 (f.eval v) (g.eval v) := rfl
      have hf : f.eval v ≠ 0 := by
        intro rEqZero
        rw [hl, matrixIdentity_3, if_pos rEqZero] at hfix
        exact OnePoint.coe_ne_infty _ hfix.symm
      rw [hl, matrixIdentity_3, if_neg hf, OnePoint.coe_eq_coe] at hfix
      have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
      rw [OnePointInftyTheory.vAddEqMultiplicity]
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.pos_iff_ne_zero.mp
      apply (rootMultiplicity_pos hq0Impl).mpr
      simp [hq, IsRoot, hg, mul_comm]
  calc (N.filter fun v => onePoint_4 f g v = v).card
      = ∑ v ∈ N.filter (fun v => onePoint_4 f g v = v), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ N.filter (fun v => onePoint_4 f g v = v), vAdd v (D + 1) q := Finset.sum_le_sum honeImpl
    _ ≤ D + 1 := OnePointInftyTheory.vAddLeD hq0Impl coeffCondition_101 _

theorem gNeMul {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g = 0) : g ≠ f * X := by
  rintro rfl
  have h1 : IsCoprime f (f * X ^ 1) := by rwa [pow_one]
  have := OnePointInftyTheory.powEqN h1
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem powEqExpand_4 (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

private theorem onePointIdentity_54 (f g : (ZMod p)[X]) (i : ℕ) : onePoint_4 (f ^ p ^ i) (g ^ p ^ i) = onePoint_4 f g := by
  rw [powEqExpand_4, powEqExpand_4, ExpandEvenTheory.expandIdentity]

private theorem oneBound_267 {f g : (ZMod p)[X]} (hW : wronskian f g ≠ 0) : 1 ≤ maxNatDegree f g := by
  have := OnePointInftyTheory.wronskianLeMul hW
  omega

theorem fEqIsCoprime {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ maxNatDegree f₀ g₀ ∧ maxNatDegree f g = p ^ r * maxNatDegree f₀ g₀ ∧ onePoint_4 f g = onePoint_4 f₀ g₀ ∧
      ∀ v, vAdd v (maxNatDegree f g) (elimVAdd v f g) = p ^ r * vAdd v (maxNatDegree f₀ g₀) (elimVAdd v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := OnePointInftyTheory.polynomialNeZero h hD
  have h1 := oneBound_267 hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, h1, OnePointInftyTheory.powEqMul_12 _ _ _, onePointIdentity_54 _ _ _, ?_⟩
  intro v
  exact OnePointInftyTheory.vAddIdentity_9 h₀ (by omega) r v

private theorem elimVAddNeZero_3 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0)
    (v : OnePoint (ZMod p)) : elimVAdd v f g ≠ 0 :=
  fun hl => hD (OnePointInftyTheory.valueEqZero_142 h hl)

theorem powLeCard_14 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    matrixIdentityOnePoint a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have h1 := oneBound_267 hW
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have hdegImpl := OnePointInftyTheory.powEqMul_12 f₀ g₀ (p ^ r)
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : maxNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [hdegImpl]; exact (Nat.mul_pos hpr (by omega)).ne'
  have nhdsInProof := OnePointInftyTheory.vAddLeCard hW N
  have htermImpl : ∀ v ∈ N, stepBoundInProof_2 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ((p ^ r : ℕ) : ℤ) * (vAdd v (maxNatDegree f₀ g₀) (elimVAdd v f₀ g₀) : ℤ) := by
    intro v _
    simp only [id]
    rw [OnePointInftyTheory.stepBoundEqMin _ _ _ (elimVAddNeZero_3 hFG hD v),
      OnePointInftyTheory.vAddIdentity_9 h (by omega) r v]
    push_cast
    rcases le_total (a v : ℤ) ((p : ℤ) ^ r * (vAdd v (maxNatDegree f₀ g₀) (elimVAdd v f₀ g₀) : ℤ)) with hc | hc
    · exact (min_le_left _ _).trans hc
    · exact (min_le_right _ _).trans (by linarith)
  unfold matrixIdentityOnePoint stepBoundOnePoint
  have hsum := Finset.sum_le_sum htermImpl
  rw [← Finset.mul_sum] at hsum
  have hHUIdentity : (∑ v ∈ N, (vAdd v (maxNatDegree f₀ g₀) (elimVAdd v f₀ g₀) : ℤ)) + 2 ≤ 2 * maxNatDegree f₀ g₀ + N.card := by
    exact_mod_cast nhdsInProof
  rw [hdegImpl]
  push_cast at hsum ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

theorem powLeSum_3 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    matrixIdentityOnePoint a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * maxNatDegree f₀ g₀ := by
  unfold matrixIdentityOnePoint stepBoundOnePoint
  rw [OnePointInftyTheory.powEqMul_12]
  have := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    OnePointInftyTheory.stepBoundLeA (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)
  push_cast
  linarith

theorem powLeMin_4 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : maxNatDegree f₀ g₀ = 1) :
    matrixIdentityOnePoint a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have hdegImpl : maxNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [OnePointInftyTheory.powEqMul_12, h1, mul_one]
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : maxNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [hdegImpl]; exact hpr.ne'
  unfold matrixIdentityOnePoint stepBoundOnePoint
  rw [hdegImpl]
  push_cast
  have htermImpl : ∀ v ∈ N, stepBoundInProof_2 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      min (a v : ℤ) (2 * (p : ℤ) ^ r - a v) := by
    intro v _
    simp only [id]
    rw [OnePointInftyTheory.stepBoundEqMin _ _ _ (elimVAddNeZero_3 hFG hD v)]
    have ho := OnePointInftyTheory.vAddBound hFG hD v
    rw [hdegImpl] at ho
    have ho' : (vAdd v (p ^ r) (elimVAdd v (f₀ ^ p ^ r) (g₀ ^ p ^ r)) : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast ho
    rw [hdegImpl]
    exact min_le_min le_rfl (by linarith)
  linarith [Finset.sum_le_sum htermImpl]

end Frobenius

end ZeroFreeHalfPlane.ComplexCarrier
