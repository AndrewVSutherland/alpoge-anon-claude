import P.MilnorWoodMethod.BranchedCoverFunctions.EvalDistinctEqComapSubmodule

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace EventuallyBindEventuallyPureTheory

private theorem mvPolynomialIdentity_150 {n : ℕ} {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (L : Space (n + 1) × Space (n + 1))
    (s : Space 1) : MvPolynomial.eval s (U.aevalNeIdeal L).Δ = MvPolynomial.eval (L.1 + s 0 • L.2) U.Δ := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.aevalNeIdeal, MvPolynomial.aeval_eq_bind₁]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  simp [mul_comm]

private theorem uEqV_15 {n : ℕ} {X : Type} {U V : SpaceMvPolynomialIsCoveringMapOnData X n} (h₁ : U.Ω = V.Ω) (h₂ : U.p = V.p)
    (h₃ : ∀ z, MvPolynomial.eval z U.Δ = MvPolynomial.eval z V.Δ) : U = V := by
  cases U
  cases V
  simp only [SpaceMvPolynomialIsCoveringMapOnData.mk.injEq]
  exact ⟨h₁, h₂, MvPolynomial.funext h₃⟩

private theorem spaceEqZ (z : Space 1) : (0 : Space 1) + z 0 • (1 : Space 1) = z := by
  funext i
  simp [Subsingleton.elim i 0]

theorem cIdentity_25 (X : Type) (C : SpaceMvPolynomialIsCoveringMapOnData X 1) : C.aevalNeIdeal (0, 1) = C := by
  refine uEqV_15 ?_ ?_ fun z => ?_
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, (spaceEqZ (C.p x)).symm⟩⟩
  · funext x i
    exact congrArg (C.p x) (Subsingleton.elim _ _)
  · rw [mvPolynomialIdentity_150, spaceEqZ]

theorem sliceEqCons_2 {n : ℕ} (X : Type) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 2)) (a : Space (n + 2)) (L : Space (n + 1) × Space (n + 1)) :
    (U.slice a).aevalNeIdeal L =
      U.aevalNeIdeal (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2) := by
  refine uEqV_15 ?_ rfl fun z => ?_
  · ext x
    have e := addEqCons a L.1 L.2 (U.p x (Fin.last (n + 1)))
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (sliceIff U a x).1 h₁
      exact ⟨h₃, (h₄.symm.trans (congrArg (evalDistinctEqComapSubmodule a) h₂)).trans e⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : U.p x = evalDistinctEqComapSubmodule a (L.1 + U.p x (Fin.last (n + 1)) • L.2) := h₂.trans e.symm
      have h₄ : (U.slice a).p x = L.1 + U.p x (Fin.last (n + 1)) • L.2 :=
        (congrArg Fin.tail h₃).trans (tailEqZ _ _)
      exact ⟨(sliceIff U a x).2 ⟨h₁, by rw [h₄, ← h₃]⟩, h₄⟩
  · rw [mvPolynomialIdentity_150, mvPolynomialIdentity_150, mvPolynomialIdentity_41, addEqCons]
    rfl

end EventuallyBindEventuallyPureTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
