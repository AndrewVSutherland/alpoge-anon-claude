import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2

set_option autoImplicit false
namespace PureShimuraBounds.N
variable {F : ℕ → ℕ} {α : Type} [AbsNatAbsMaxNoIndexClass α] {c : α} {j R a : ℕ} {x : ℝ}
theorem ackBound_28 (g : submoduleCompletion F) (b : ℕ) : ack 6 b ≤ F b :=
  (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (g.le b)
theorem aevalEqPolynomial_2 (g : submoduleCompletion F) : Sc F := ⟨g.mono, fun b => (factorialBound b).trans (ackBound_28 g b)⟩
theorem synthInstanceCheckSynthOrder (g : submoduleCompletion F) : CharZeroSubmoduleCondition F := ⟨ackBound_28 g⟩
set_option synthInstance.checkSynthOrder false in
instance [h : AnalyticOnNhdBallMapsToKroneckerData F 99 R c] : matrixInProof_2 (casesZero F) R c := ⟨h.le⟩
instance [Sc F] : Sc (casesZero F) := inferInstanceAs (Sc (valuationBound_10 F (98 + 1)))
theorem sBound_6 [Sc F] (R : ℕ) : F R ≤ casesZero F R := rBound_3 98 _
instance [Sc F] [s : CharZeroSubmoduleCondition F] : CharZeroSubmoduleCondition (casesZero F) := ⟨fun b => (s.le b).trans (sBound_6 b)⟩
theorem submoduleCompletion_2 (g : submoduleCompletion F) : submoduleCompletion (casesZero F) := have := aevalEqPolynomial_2 g; ⟨g.mono.iterate 99, fun R => (g.le R).trans (sBound_6 R)⟩
theorem submoduleCompletion_5 (g : submoduleCompletion F) : submoduleCompletion (mvPolynomialPolynomial F) := by
  have s := aevalEqPolynomial_2 g
  have m : ∀ {a b}, a ≤ b → ∀ R, F^[a] R ≤ F^[b] R := fun h => Function.monotone_iterate_of_id_le (rBound_3 (F := F) 1) h
  exact ⟨fun a b h => (monotoneInProof_5 _ h).trans (m (g.mono h) b), fun R => (g.le R).trans (m (Nat.one_le_two_pow.trans (s.le R)) R)⟩
theorem leRflSuccLe (a : ℕ) [h : matrixInProof_2 (casesZero F) R a] : a ≤ casesZero F R := Nat.cast_le.1 h.le
def Le (F : ℕ → ℕ) (j R a : ℕ) : Prop := a ≤ F^[j] R
def AbsOfNonnegLeRflCondition (F : ℕ → ℕ) (j R : ℕ) (x : ℝ) : Prop := |x| ≤ (F^[j] R : ℕ)
theorem Le.subringLinearMap [h : AnalyticOnNhdBallMapsToKroneckerData F j R a] : Le F j R a := Nat.cast_le.1 h.le
theorem AbsOfNonnegLeRflCondition.subringLinearMap [h : AnalyticOnNhdBallMapsToKroneckerData F j R x] : AbsOfNonnegLeRflCondition F j R x := h.le
theorem Le.dNotMemAdjoin (h : Le F j R a) : matrixInProof_2 (valuationBound_10 F j) R a := logBound_23 h
theorem AbsOfNonnegLeRflCondition.dNotMemAdjoin (h : AbsOfNonnegLeRflCondition F j R x) : matrixInProof_2 (valuationBound_10 F j) R x := ⟨h⟩
theorem containsSpecialLinear_10 (R : ℕ) : ContainsSpecialLinearImpl (R + 65536) := le_add_self

end PureShimuraBounds.N
