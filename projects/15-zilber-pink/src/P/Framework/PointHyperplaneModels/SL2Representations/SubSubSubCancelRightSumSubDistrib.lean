module

public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet
import P.Framework.PointHyperplaneModels.SL2Representations.NatDegreeMulOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

section Split
variable {k : Type} [Field k] {ι : Type}
open InjOnInftyTheory in
theorem sumIdentity_46 (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ NatDegreeElimVAddCondition n N b l (∑ v ∈ N, n v - G) x y ∧
      NatDegreeElimVAddCondition n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = elimSplit n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := submoduleEqLinearMap (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hs
  exact ⟨∑ v ∈ N, n v - D, x, y, x', y', by omega, mulIff_14.2 (by convert h using 1; omega),
    mulIff_14.2 (by convert h' using 1; omega), mulEqElimSplit n N b ▸ hd⟩
open InjOnInftyTheory in
theorem mulBoundInProof_33 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N)
    {G : ℕ} {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : NatDegreeElimVAddCondition n N b l (∑ v ∈ N, n v - G) x y)
    (h' : NatDegreeElimVAddCondition n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = elimSplit n N b)
    {f g : k[X]} (hfg : IsCoprime f g) :
    (f * y = g * x → stepBoundOnePoint (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → stepBoundOnePoint (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  have hs : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum ..).symm
  have h0 : x * y' - y * x' ≠ 0 := hd ▸ mulEqElimSplit n N b ▸ valueNeZero_86 _ N b
  rw [vAddIdentity_13]
  have s := mulIff_14.1 h; have s' := mulIff_14.1 h'
  exact ⟨fun e => by have := vAddEqD hb s s' (by omega) h0 hfg e; omega,
    fun e => by have := sumLeVAdd hb s e; omega⟩
private theorem mulBoundInProof_209 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → matrixIdentityOnePoint a N f g = 2 * G) ∧ (f * y ≠ g * x → matrixIdentityOnePoint a N f g ≤ -(2 * G)) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ :=
    sumIdentity_46 (fun v => a v / 2) N id id (Set.injOn_id _)
  have singleIdentity : (fun v => 2 * (a v / 2)) = a := funext fun v => Nat.two_mul_div_two_of_even (ha v)
  refine ⟨G, x, y, ?_, fun f g hfg => singleIdentity ▸ mulBoundInProof_33 (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! hxy
  exact InjOnInftyTheory.valueNeZero_86 (fun v => 2 * (a v / 2)) N id
    (by rw [InjOnInftyTheory.mulEqElimSplit, ← hd, hxy.1, hxy.2]; ring)
theorem isMaxOrderIndexSetBound (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsMaxOrderIndexSet a N f g ∧ 0 ≤ matrixIdentityOnePoint a N f g := by
  obtain ⟨G, x, y, -, hax⟩ := mulBoundInProof_209 ha N
  obtain ⟨f, g, hfg, e⟩ := InjOnInftyTheory.natDegreeEqAlgebraMap x y
  have hG := (hax f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [(hax f' g' h').1 e', hG]
  · have := (hax f' g' h').2 e'; omega
theorem mulIdentity_183 {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)}
    {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < matrixIdentityOnePoint a N f g)
    (hp' : 0 < matrixIdentityOnePoint a N f' g') : f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, hax⟩ := mulBoundInProof_209 ha N
  have e : f * y = g * x := by_contra fun e => by have := (hax _ _ h).2 e; omega
  have e' : f' * y = g' * x := by_contra fun e => by have := (hax _ _ h').2 e; omega
  rw [← sub_eq_zero]
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 (by linear_combination f' * e - f * e' :
      (f * g' - f' * g) * x = 0)).resolve_right hx
  · exact (mul_eq_zero.1 (by linear_combination g' * e - g * e' :
      (f * g' - f' * g) * y = 0)).resolve_right hy
theorem mulCommIsUnitIffEq {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : onePoint_4 f g = onePoint_4 f' g' := by
  obtain ⟨c, rfl, rfl⟩ :=
    InjOnInftyTheory.xEqMul h (by rw [e, mul_comm] : f * g' = g * f')
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f)
    (dvd_mul_right c g))
  exact (InjOnInftyTheory.mulIdentity_283 hu.ne_zero f g).symm
theorem subSubSubCancelRightSumSubDistrib (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |matrixIdentityOnePoint a N f g - matrixIdentityOnePoint a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  simp only [matrixIdentityOnePoint, stepBoundOnePoint, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => InjOnInftyTheory.stepBoundUnfold _ _ _ _ f g)
end Split

end ArithmeticProofFramework.ResidueGeometry
