import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AbsNonnegMono

set_option autoImplicit false
namespace PureShimuraBounds.ContainsSpecialLinearCardCondition_7
variable {R j k : ℕ} {f : ℝ → ℝ} {P : ℕ → Prop}
theorem natDegreeEqQ (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ p => ⟨ValInvImpTheory.up p.1 e, p.2⟩
theorem filterInProof_4 (h : ∃ c ≤ A j (A k R), P c) : ∃ c ≤ A (j + k) R, P c := ValInvImpTheory.addIdentity_4 ▸ h
variable (B : ContainsSpecialLinearImpl R)
include B
theorem p3Impl : PbImpl (A j R) fun _ => 3 := existsIsUnitFactorial_2 B (a := 3) (ValInvImpTheory.coeffEqSupport B (by decide))
theorem degreeOfEqMinpoly {a : ℝ} (h : |a| ≤ R) : PbImpl (A j R) fun _ => |a| := fun x p =>
  ((abs_abs a).trans_le h).trans ((le_abs_self _).trans (existsIsUnitFactorial_2 B (ValInvImpTheory.powIdentity_2 le_rfl) x p))
theorem powBoundInProof_76 (h : PbImpl (A j R) f) : ∃ a ≤ A (j + 1) R, ∀ x, 2 ≤ x → f x ≤ x ^ a := ⟨2 * A j R, ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl,
  fun x p => (le_abs_self _).trans ((h x (by linarith)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _))⟩
end PureShimuraBounds.ContainsSpecialLinearCardCondition_7
