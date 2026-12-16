import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem consInProof_4 : InterConditionCenterInvariant := by
  intro hA Ω V V' _ _ _ _ _ L _ _ t ht τ ν S f p w α n hτ hS hDegreeIdentity_2 hp hstepImpl
  have ExpSpanBoundCondition := hA.mean L Ω t ht
  have idealInProof_7 := hA.degree L Ω t ht V V' V'
  have hle : ∀ i, S i ≤ S 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hS i]; exact inf_le_left.trans ih
  have detLogZMod : ∀ i, SubmoduleSpanCondition_2 τ (S i) := fun i => idealInProof_7.sub τ (S 0) (S i) hτ (hle i)
  have key : ∀ i < n, eNNRealLeBall p * w i ≤
      integralIdentity_2 (ν i) ((S i).map (f i)) + (integralIdentity_2 τ (S (i + 1)) - integralIdentity_2 τ (S i)) := by
    intro i hi
    have q := idealInProof_7.parEqShift τ (f i) (S i) (detLogZMod i)
    rw [← hS i] at q
    have d := (hA.degree L Ω t ht V' V' V').drop_eq (ν i) (fun b => adjoinRootMaximalIdeal (τ b) (f i) (S i)) ((S i).map (f i)) (hstepImpl i hi).1 q.1
    have hs : SubmoduleColIdentityCondition (w i • p) := SubmoduleColIdentityCondition.map₂ ExpSpanBoundCondition.both (fun x _ => w i * x) (by simp) hp hp
    have hm := ExpSpanBoundCondition.vInProof.mono ExpSpanBoundCondition.both hs d.1 fun b => by
      have := (hstepImpl i hi).2 b
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_comm (p b) (w i)]
    rw [ExpSpanBoundCondition.vInProof.smul _ _ hp, ← d.2, q.2] at hm
    linarith [mul_comm (eNNRealLeBall p) (w i)]
  have hsum : eNNRealLeBall p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, integralIdentity_2 (ν i) ((S i).map (f i)) + (integralIdentity_2 τ (S n) - integralIdentity_2 τ (S 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => integralIdentity_2 τ (S i)) n, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => key i (Finset.mem_range.1 hi)
  obtain ⟨N, r, e, he, -⟩ := hτ.2
  have : FiniteDimensional Ω (S 0) := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hr : finrank Ω (S n) ≤ finrank Ω (S 0) := Submodule.finrank_mono (hle n)
  have hr' : (finrank Ω (S n) : ℝ) ≤ finrank Ω (S 0) := by exact_mod_cast hr
  have hn0Impl : (0 : ℝ) ≤ finrank Ω (S n) := Nat.cast_nonneg _
  have h0 := hDegreeIdentity_2 (S n) (hle n)
  have h1 : α * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * finrank Ω (S 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  linarith

end Arithmetic.FunctionFieldCurves.SlopeInequality
