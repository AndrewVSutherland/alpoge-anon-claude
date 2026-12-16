module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.DetEqUniv
import P.Framework.TensorValuations.LabelledTensors.ProdCoeSortLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → EuclideanPlane)

private theorem sumIdentity_204 (q : V → Fin m) (v : V) :
    nodeInProof_2 y (castSuccSucc q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h : ∀ u, ((castSuccSucc q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    intro u
    by_cases hu : u = v <;> simp [castSuccSucc, hu, add_smul]
  simp [nodeInProof_2, h, sum_sub_distrib]

private def kernelInProof (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem polynomialBound_51 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (labelledTensor (kernelInProof G) (nodeInProof_2 y)) ≤ ∑ t, F.val (labelledTensor (G t) y) := by
  have hr : IsRationalTensorRestriction (kernelInProof G)
      (integralInProof fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    IsRationalTensorRestriction.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.finrankBound hr _).trans ?_
  rw [F.toTensorValuation.integralInProof _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.valueNonnegNeIffLe (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.evalIdentity_10 (labelledTensor (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [nodeInProof_2, add_comm]

open Classical in
private def kernel (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : LeadInlCarrier V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (castSuccSucc q v, v) = r q a v then 1 else 0

private theorem locGtKernel :
    TensorFamilyValuation.Loc (fun s : LeadInlCarrier V m => nodeInProof_2 y s.1) (nodeInProof_2 y) (kernel r θ) := by
  classical
  refine (TensorFamilyValuation.Loc.mul (TensorFamilyValuation.Loc.inlMemInr univ fun s _ =>
    TensorFamilyValuation.ProdCoeSortCondition.detLog (p := nodeInProof_2 y s.1) ?_) (TensorFamilyValuation.Loc.inlMemInr univ fun q _ =>
    TensorFamilyValuation.ProdCoeSortCondition.detLog (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    have e : ∀ v, b (castSuccSucc q v, v) = b' (castSuccSucc q v, v) := fun v => hb _ (sumIdentity_204 y q v)
    simp only [e]

private theorem iffKernel (z : (V → Fin m) → A) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => diteEqRight r z x s.1 s.2) ↔
      (∀ s : LeadInlCarrier V m, w s.1 = x s) ∧ ∀ q v, w (castSuccSucc q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨diteEqRightEq r z x, fun q v => diteEqLeftEq r z x q v⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases h : ∃ q, castSuccSucc q v = t
    · obtain ⟨q, rfl⟩ := h
      rw [h2, diteEqLeftEq]
    · exact (h1 ⟨(t, v), h⟩).trans (diteEqRightEq r z x ⟨(t, v), h⟩).symm

private theorem detIdentityIdentity_15 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    detEqUniv r θ G = TensorFamilyValuation.detIdentity_4 (kernel r θ) (kernelInProof G) := by
  classical
  funext x
  have hk : ∀ w, kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => diteEqRight r z x s.1 s.2) then 1 else 0 := by
    intro w
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, iffKernel]
    split_ifs <;> simp_all
  simp only [TensorFamilyValuation.detIdentity_4, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [detEqUniv, kernelInProof]

theorem polynomialBound_6 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    (h : detEqUniv r θ G ≠ 0) :
    F.val (labelledTensor (detEqUniv r θ G) fun s => nodeInProof_2 y s.1) ≤ ∑ t, F.val (labelledTensor (G t) y) := by
  rw [detIdentityIdentity_15]
  exact (TensorFamilyValuation.polynomialBound_3 F.toTensorValuation (locGtKernel r θ y) _).trans
    (polynomialBound_51 y F G (valueNeZero_70 r θ h))

end ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
