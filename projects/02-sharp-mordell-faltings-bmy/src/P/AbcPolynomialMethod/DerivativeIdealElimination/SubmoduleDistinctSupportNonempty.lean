import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

open MvPolynomial Finsupp ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

theorem submoduleDistinctSupportNonempty : FactorialConditionMonicCondition_6 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submoduleDistinct hP hP0
  have hExpLeN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupport.1 (submoduleLeAdd h1) a ha
    rw [depIffSupport_2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSubmodule hγ (grpOverMemSubmoduleDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submoduleMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Arithmetic.WittCoordinateVanishing
