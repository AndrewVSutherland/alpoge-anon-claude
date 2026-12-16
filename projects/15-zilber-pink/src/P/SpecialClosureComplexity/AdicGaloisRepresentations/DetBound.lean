import P.SpecialClosureComplexity.HilbertFunctionBounds.CanonicalHeightsSubgroupZMod
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IsAlgebraicLeFullCondition

set_option autoImplicit false
namespace PureShimuraBounds.ValInvImpTheory
open PureShimura
variable {D : Dt} {R j k : ℕ} {z : ℂ}
theorem filterInProof_4 {P : ℕ → Prop} (h : ∃ c ≤ A j (A k R), P c) {i : ℕ} (e : j + k ≤ i := by decide) : ∃ c ≤ A i R, P c :=
  h.imp fun _ h => ⟨up (h.1.trans_eq addIdentity_4) e, h.2⟩
theorem natDegreeEqQ {P : ℕ → Prop} (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨up h.1 e, h.2⟩
theorem analyticAtInProof {P : ℕ → Prop} (h : ∃ c ≤ R, P c) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨powIdentity_2 h.1, h.2⟩
theorem coeffGtLePow {R' : ℕ} (h : IsAlgebraicSubringCondition R z) (e : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans e, fun i => (h.2.2.1 i).trans (by exact_mod_cast e), h.2.2.2⟩
theorem detBound_2 (B : ContainsSpecialLinearImpl R) (h : TotalDegreeCondition D R) : (isKillingDistinct D.L ℤ).det.natAbs ≤ A 6 R := (detLeFactorial_5 h.2).trans
  (evalGtIdentity B (traceEqZero B (powIdentity_2 h.1)) (finrankEqSubmodule B (evalGtIdentity B (powIdentity_2 h.1) (evalGtIdentity B (powIdentity_2 h.1) (evalGtIdentity B (powIdentity_2 le_rfl) (powIdentity_2 le_rfl)))) (powIdentity_2 h.1)))
end PureShimuraBounds.ValInvImpTheory
