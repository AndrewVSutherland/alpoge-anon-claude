module
public import P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory

section SubmoduleUnivCondition
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem mulEqA_6 {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem mulIdentity_804 (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → matrixIdentityOnePoint a N f g = 2 * G ∨ matrixIdentityOnePoint a N f g ≤ -(2 * G) := by
  rw [← mulEqA_6 ha]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := sumIdentity_46 (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have cases := mulBoundInProof_33 (Set.injOn_id _) hG hs hs' hd hfg
  exact (em (f * y = g * x)).imp cases.1 cases.2

theorem valueNonneg_152 (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) : 0 ≤ matrixIdentityOnePoint a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := isMaxOrderIndexSetBound a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem isMaxOrderIndexSet (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < matrixIdentityOnePoint a N f g) : IsMaxOrderIndexSet a N f g := by
  obtain ⟨G, hG⟩ := mulIdentity_804 ha N
  have e := hG f g h
  exact ⟨h, fun f' g' h' => by have := hG f' g' h'; omega⟩

theorem mulIdentityInlLe (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) (h' : IsCoprime f' g') :
    onePoint_4 f g = onePoint_4 f' g' ∨ matrixIdentityOnePoint a N f' g' ≤ -matrixIdentityOnePoint a N f g := by
  by_cases hp' : 0 < matrixIdentityOnePoint a N f' g'
  · exact Or.inl (mulCommIsUnitIffEq h.1 h' (mulIdentity_183 ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := mulIdentity_804 ha N
  have e := hG f g h.1
  have e' := hG f' g' h'
  have := valueNonneg_152 ha h
  right
  omega

theorem resolveRightEq (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) (h' : IsCoprime f' g')
    (hp : 0 < matrixIdentityOnePoint a N f' g') : onePoint_4 f g = onePoint_4 f' g' :=
  (mulIdentityInlLe ha h h').resolve_right fun e => by
    have := valueNonneg_152 ha h
    omega

def sSupIsCoprime (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ matrixIdentityOnePoint a N f g = x}

theorem isGreatestCsSupEqEq (h : IsMaxOrderIndexSet a N f g) : sSupIsCoprime a N = matrixIdentityOnePoint a N f g := by
  rw [sSupIsCoprime]
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem haAbsLe {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |sSupIsCoprime a N - sSupIsCoprime a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := isMaxOrderIndexSetBound a ha N
  obtain ⟨f', g', h', -⟩ := isMaxOrderIndexSetBound a' ha' N
  rw [isGreatestCsSupEqEq h, isGreatestCsSupEqEq h', abs_le]
  have l1 := abs_le.1 (subSubSubCancelRightSumSubDistrib a a' N f g)
  have l2Impl := abs_le.1 (subSubSubCancelRightSumSubDistrib a a' N f' g')
  constructor <;> linarith [l1.1, l1.2, l2Impl.1, l2Impl.2, h.2 f' g' h'.1, h'.2 f g h.1]

theorem sumBound_36 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    matrixIdentityOnePoint a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, stepBoundInProof_2 (a v) (id v) (id v) f g ≤ a v := fun v _ => by
    unfold stepBoundInProof_2
    split_ifs <;> omega
  rw [matrixIdentityOnePoint, stepBoundOnePoint]
  linarith [Finset.sum_le_sum hc, Int.natCast_nonneg (maxNatDegree f g)]
end SubmoduleUnivCondition

section Expand
variable {k : Type} [Field k]

theorem expandEqMul_2 (q : ℕ) (f g : k[X]) : maxNatDegree (expand k q f) (expand k q g) = q * maxNatDegree f g := by
  simp only [maxNatDegree, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem expandIdentity_4 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    elimVAdd l (expand k q f) (expand k q g) = expand k q (elimVAdd l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

theorem rootMultiplicityIdentity_2 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_pow hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih, add_one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem vAddIdentity_22 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    vAdd b (p * D) (expand _ p q) = p * vAdd b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    rw [ZMod.expand_card, rootMultiplicityIdentity_2 c q (Fact.out : p.Prime).ne_zero]

theorem stepBoundIdentity_4 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    stepBoundInProof_2 (p * a) b l (expand _ p f) (expand _ p g) = p * stepBoundInProof_2 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold stepBoundInProof_2
  rw [expandIdentity_4, expandEqMul_2, vAddIdentity_22]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

theorem expandEqMul (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    matrixIdentityOnePoint (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * matrixIdentityOnePoint a N f g := by
  simp only [matrixIdentityOnePoint, stepBoundOnePoint, stepBoundIdentity_4, expandEqMul_2]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  ring

theorem expandIdentity_2 (f g : (ZMod p)[X]) : onePoint_4 (expand _ p f) (expand _ p g) = onePoint_4 f g := by
  funext s
  simp only [onePoint_4, expandEqMul_2, coeff_expand_mul' (Fact.out : p.Prime).pos, expand_eval, ZMod.pow_card]

theorem expandGt {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : NatDegreeElimVAddCondition n N b l D x y) :
    NatDegreeElimVAddCondition (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hx, hy, hvImpl⟩ := h
  refine ⟨?_, ?_, fun v hNMembership => ?_⟩
  · rw [natDegree_expand, mul_comm]
    gcongr
  · rw [natDegree_expand, mul_comm]
    gcongr
  rw [expandIdentity_4, expand_eq_zero hp, vAddIdentity_22]
  exact (hvImpl v hNMembership).imp id fun e => (mul_left_comm 2 p (n v)).trans_le (Nat.mul_le_mul_left p e)

theorem mulEqExpand {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    elimSplit (fun v => p * n v) N b = expand _ p (elimSplit n N b) := by
  rw [ZMod.expand_card, elimSplit, elimSplit, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases b v with _ | c
  · exact (one_pow p).symm
  · show (X - C c) ^ (2 * (p * n v)) = ((X - C c) ^ (2 * n v)) ^ p
    ring

theorem isMaxOrderIndexSetGtExpand {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsMaxOrderIndexSet a N f g) : IsMaxOrderIndexSet (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint (ZMod p) → ℕ, a = fun v => 2 * n v := ⟨_, (mulEqA_6 ha).symm⟩
  have h0 := valueNonneg_152 ha h
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := sumIdentity_46 n N id id (Set.injOn_id _)
  have hfg := mulBoundInProof_33 (Set.injOn_id _) hG hs hs' hd h.1
  rw [← matrixIdentityOnePoint] at hfg
  have hgeImpl : 2 * (G : ℤ) ≤ matrixIdentityOnePoint (fun v => 2 * n v) N f g := by
    by_cases e : f * y = g * x
    · exact (hfg.1 e).ge
    · linarith [hfg.2 e]
  have hw : (fun v => p * (2 * n v)) = fun v => 2 * (p * n v) := funext fun v => by ring
  have key := expandEqMul (fun v => 2 * n v) N f g
  have hs1 := expandGt hs
  have hs2Impl := expandGt hs'
  rw [mul_tsub, Finset.mul_sum] at hs1
  rw [mul_add, Finset.mul_sum] at hs2Impl
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' = elimSplit (fun v => p * n v) N id := by
    rw [mulEqExpand, ← hd, map_sub, map_mul, map_mul]
  have hG' : p * G ≤ ∑ v ∈ N, p * n v := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left p hG
  refine ⟨by rw [ZMod.expand_card, ZMod.expand_card]; exact h.1.pow, fun f' g' h' => ?_⟩
  have gp := mulBoundInProof_33 (Set.injOn_id _) hG' hs1 hs2Impl hd' h'
  rw [← matrixIdentityOnePoint] at gp
  rw [hw] at key ⊢
  rw [key]
  have := mul_le_mul_of_nonneg_left hgeImpl (Int.natCast_nonneg p)
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · push_cast [gp.1 e]
    linarith
  · linarith [gp.2 e, Int.natCast_nonneg (p * G), Int.natCast_mul p G]
end Expand

end ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory
