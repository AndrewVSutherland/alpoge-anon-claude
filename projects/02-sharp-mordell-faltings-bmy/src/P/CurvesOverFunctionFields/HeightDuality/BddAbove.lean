import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff
import P.CurvesOverFunctionFields.HeightDuality.FunPropFactorial

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal Classical

theorem bddAboveInProof_3 : ModelConditionCondition_10 := by
  intro G _ C SubringUnivCondition r l X w P hP N hN c hc he
  have co := w.toIsOpenIsOpenConnConnData
  let S : Set ℝ := {x | ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ SubringUnivCondition ∧ x = l A A / k ^ (r + 1)}
  have hb : BddAbove S := ⟨l P P, by
    rintro _ ⟨A, hA, k, hk, h, rfl⟩
    have h1 : k • P - A ∈ SubringUnivCondition := by convert co.hAddMembership _ h _ (co.succSuccNsmulMem (co.sub hN) k) using 1; module
    have h2 := w.mono A hA _ (co.lMembership hP hk) A hA _ (co.lMembership hP hk) h1 h1
    rwa [w.hom P hP P hP k k hk hk, ← pow_succ, ← div_le_iff₀' (by positivity)] at h2⟩
  have hX : l X X / c ^ (r + 1) ∈ S := ⟨X, w.mem, c, hc, he, rfl⟩
  have h0 : 0 < sSup S := (div_pos (w.pos X w.mem X w.mem) (by positivity)).trans_le (le_csSup hb hX)
  refine ⟨sSup S, h0, fun η hη => ?_, fun A hA B hB k hk h => ?_⟩
  · obtain ⟨_, ⟨A, hA, k, hk, h, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ⟨_, hX⟩ (sub_lt_self (sSup S) hη)
    exact ⟨A, hA, k, hk, h, (le_div_iff₀ (by positivity)).1 h1.le⟩
  by_contra! hvImpl
  obtain ⟨θ, h1, h2⟩ := exists_between hvImpl
  obtain ⟨n₀, h3⟩ := continuousInProof_105.mvPolynomialIffHyperfilter (f := fun x => sSup S * (k + c * x) ^ (r + 1)) (by fun_prop) (θ := θ) (by simpa)
  obtain ⟨n, hn, -, A', hA', h4, h5⟩ := w.integralIdentity A hA B hB θ (le_trans (by positivity) h1.le) h2 n₀
  obtain ⟨h6Impl, h7⟩ := h3 n hn
  have h8Impl := le_csSup hb ⟨A', hA', n * k + c, by omega,
    by convert co.hAddMembership _ (co.hAddMembership _ (co.succSuccNsmulMem h n) _ he) _ h4 using 1; module, rfl⟩
  have h9Impl : (k + c * (n : ℝ)⁻¹) = (n * k + c) / n := by field_simp
  rw [h9Impl, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos h6Impl _)] at h7
  rw [div_le_iff₀ (by positivity)] at h8Impl
  push_cast at h8Impl
  linarith

end Arithmetic.ModuliHeights.HeightDuality
