module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ProtectedIntegral
public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import P.Framework.TensorValuations.LabelSpaceGeometry.Module

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {O : MemConstMaxMaxData} [Nonempty V]

theorem MemExpCondition.orderDualInProof {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, MemExpCondition O (S i) (T i)) : MemExpCondition O (∑ i, S i) (sumMemSubmodule T) :=
  OrderDual.comapIdentityHq hT h

theorem TensorValuation.distLeAdd.le' {P : Type} {F : TensorValuation P} (hF : F.distLeAdd O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : MemExpCondition O S T) (y : V → P) :
    F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.valueNonneg_3 _
  obtain ⟨q, hq, hI⟩ := cNeNatAbs S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.stepCondition _) hI (smul_ne_zero hq' hS) y

theorem MemExpCondition.expBound_12 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.distLeAdd O → F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) : MemExpCondition O S T := by
  inhabit V
  exact OrderDual.h0Push hT h0 h

end ArithmeticProofFramework
