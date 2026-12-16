module
public import P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
public import P.Framework.PointHyperplaneModels.SL2Representations.RangeCoeff

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem elimVAddIdentity (l : OnePoint k) (x y : k[X]) :
    elimVAdd (l.map φ) (x.map φ) (y.map φ) = (elimVAdd l x y).map φ := by
  cases l <;> simp [elimVAdd, Polynomial.map_sub]
theorem vAddIdentity_7 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    vAdd (b.map φ) D (q.map φ) = vAdd b D q := by
  cases b <;> simp [vAdd, ← eq_rootMultiplicity_map φ.injective]
theorem natDegreeMapLePolynomialGt {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : NatDegreeElimVAddCondition n N b l D x y) :
    NatDegreeElimVAddCondition n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun v hvImpl => ?_⟩
  rw [elimVAddIdentity, vAddIdentity_7, Polynomial.map_eq_zero]
  exact h.2.2 v hvImpl
theorem elimSplitIdentity (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    elimSplit n N (fun v => (b v).map φ) = (elimSplit n N b).map φ := by
  rw [elimSplit, elimSplit, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun v _ => by cases b v <;> simp
theorem mulBoundInProof_186 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaxOrderIndexSet (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    stepBoundOnePoint (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      matrixIdentityOnePoint (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    sumIdentity_46 n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f₀, g₀, h₀, h₀'⟩ := isMaxOrderIndexSetBound (fun v => 2 * n v) (fun v => even_two_mul _) N
  have hle := h.2 f₀ g₀ h₀.1
  have hk := mulBoundInProof_33 (Set.injOn_id _) hG hs hs' hd h.1
  have e1 : f * y = g * x → matrixIdentityOnePoint (fun v => 2 * n v) N f g = 2 * G := hk.1
  have e2 : f * y ≠ g * x → matrixIdentityOnePoint (fun v => 2 * n v) N f g ≤ -(2 * G) := hk.2
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = elimSplit n N (fun v => (id v).map φ) := by
    rw [elimSplitIdentity, ← hd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  have hk' := mulBoundInProof_33 hinj hG (natDegreeMapLePolynomialGt φ hs) (natDegreeMapLePolynomialGt φ hs') hd' h'
  have e3Impl : f' * y.map φ = g' * x.map φ →
      stepBoundOnePoint (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' = 2 * G := hk'.1
  have e4 : f' * y.map φ ≠ g' * x.map φ →
      stepBoundOnePoint (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ -(2 * G) := hk'.2
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := e1 e | have := e2 e
  all_goals first | have := e3Impl e' | have := e4 e'
  all_goals omega
theorem equivFinIdentity_3 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    stepBoundOnePoint (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = stepBoundOnePoint a N b l f g := by
  rw [stepBoundOnePoint, stepBoundOnePoint, Equiv.sum_comp N.equivFin.symm fun v : N => stepBoundInProof_2 (a v) (b v) (l v) f g,
    Finset.sum_coe_sort N fun v => stepBoundInProof_2 (a v) (b v) (l v) f g]
variable [DecidableEq k']
theorem onePointIdentity_20 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have : Finite k' := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite, hc a]
    linear_combination c * mul_inv_cancel₀ (hc a)
theorem isCoprimeIdentity {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsMaxOrderIndexSet (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      stepBoundOnePoint (fun v => 2 * n v) N b (fun v => v.map φ) F G = matrixIdentityOnePoint (fun v => 2 * n v) N f g ∧
      (∀ s, onePoint_4 F G (b s) = (onePoint_4 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        stepBoundOnePoint (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          matrixIdentityOnePoint (fun v => 2 * n v) N f g := by
  obtain ⟨hmapImpl, hvalImpl⟩ := onePointIdentity_22 φ (fun v => 2 * n v) N id id f g
  have hc : IsCoprime (f.map φ) (g.map φ) := by simpa using h.1.map (mapRingHom φ)
  obtain ⟨hcop, hMatrixBound, hlv⟩ :=
    isCoprimeEqRangeCoeff γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) hc
  refine ⟨_, _, hcop, ?_, fun s => by rw [hlv, hb]; exact hvalImpl s, fun F' G' hFG => ?_⟩
  · rw [hMatrixBound, show (fun v => γ • b v) = fun v : OnePoint k => v.map φ from funext hb]
    exact hmapImpl
  obtain ⟨hIsCoprimeEqPowLeft, hMatrixBound_10, -⟩ := isCoprimeEqRangeCoeff γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at hMatrixBound_10
  rw [← hMatrixBound_10]
  exact mulBoundInProof_186 φ h hIsCoprimeEqPowLeft

end ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
