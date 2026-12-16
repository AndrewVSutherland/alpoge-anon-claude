module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeGtAdd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def HequivCondition (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem prodIdentity_86 (T : FamImpl B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    tensorPower m (T.fderivEqMul u θ) = (T.finrankEqSubmodule m).fderivEqMul (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [ArithmeticProofFramework.tensorPower, FamImpl.fderivEqMul, FamImpl.finrankEqSubmodule, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Z) _ _ fun p => ?_
  simp only [Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem mulIdentity_566 (T : FamImpl B Z W V X) (m ν : ℕ)
    (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.finrankEqSubmodule (m * ν)).fderivEqMul (fun b z => (split m ν W).symm (u b (split m ν Z z)))
        (fun b z => θ b (split m ν Z z)) x =
      ((T.finrankEqSubmodule ν).finrankEqSubmodule m).fderivEqMul u θ fun v => split m ν (X v) (x v) := by
  simp only [FamImpl.fderivEqMul, FamImpl.finrankEqSubmodule]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => split m ν Z) _ _ fun z => ?_
  simp only [Equiv.piCongrRight_apply]
  congr 1
  rw [← Fintype.prod_prod_type']
  refine Eq.symm (Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_)
  exact congrArg (fun w => T _ w _) (funext fun b => congrArg
    (fun q : Fin m × Fin ν => u b (split m ν Z (z b)) q.1 q.2)
    (finProdFinEquiv.symm_apply_apply p).symm)

private theorem keyIdentity {J : Type} [Fintype J] [DecidableEq J] (T : FamImpl B Z W V X)
    (u : B → Z → W) (key : Z → J) (c : B → J → ℚ) : T.fderivEqMul u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.fderivEqMul u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [FamImpl.fderivEqMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single fun b => key (z b)]
  · simp
  · intro γ _ hγ
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hγ
    exact mul_eq_zero_of_right _
      (mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (ite_eq_right hb.symm)) _)
  · simp

private def ltSuccOfLeCardLeUniv [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem aLeB_9 {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => c * (Real.log (m + 1) / m)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul c
  refine sub_nonpos.1 (ge_of_tendsto h1 ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 hm)]
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : TensorValuation Q) {T : FamImpl B Z W V X}
  (y : V → Q)

private theorem polynomialLeS {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, HequivCondition θ →
    (T.finrankEqSubmodule m).fderivEqMul u θ ≠ 0 → F.val (labelledTensor ((T.finrankEqSubmodule m).fderivEqMul u θ) y) ≤ m * s) (u : B → Z → W)
    (θ : B → Z → ℚ) (h0 : T.fderivEqMul u θ ≠ 0) :
    F.val (labelledTensor (T.fderivEqMul u θ) y) ≤ s := by
  classical
  refine aLeB_9 (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have h1 := ArithmeticProofFramework.valueNeZero_8 h0 m
  rw [← F.pow]
  rw [prodIdentity_86, funext₂ fun b (z : Fin m → Z) =>
      ((prod_fiberwise univ z fun i => θ b (z i)).symm.trans (prod_congr rfl fun a _ =>
        (prod_congr rfl fun i hi => congrArg (θ b) (mem_filter.1 hi).2).trans (prod_const _)) :
        _ = ∏ a, θ b a ^ (ltSuccOfLeCardLeUniv z a : ℕ)),
    keyIdentity _ _ ltSuccOfLeCardLeUniv fun b k => ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.infinitePlaceLeLogHeight _ y (s := m * s) (fun γ hγ => ?_) h1).trans ?_
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    exact h m hm _ _ (fun _ _ => (ite_eq_or_eq _ _ _).symm) (smul_ne_zero_iff.1 hγ).2
  · push_cast [Fintype.card_fun, Fintype.card_fin, Real.log_pow]
    linarith

theorem polynomialLeMul {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, HequivCondition θ →
    (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0 → F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0) :
    F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) ≤ ν * s := by
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using logBound_158 F ((T.finrankEqSubmodule 0).fderivEqMul u θ) y
  refine polynomialLeS F y (fun m hm u' θ' hz hNeInProof => ?_) u θ h0
  have hZImpl := ProtectedCondition.of_isomorphic (fun v => split m ν (X v)) (mulIdentity_566 T m ν u' θ')
  rw [← F.congr hZImpl y]
  exact (h _ (Nat.mul_pos hm hν) _ _ (fun b z => hz b _) (hZImpl.2.finrankBound.lamNeZero hNeInProof)).trans_eq
    (by push_cast; ring)

end ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
