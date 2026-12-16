import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

open Set

namespace Arithmetic.MilnorWood.FormsL2Norm
open Hyperbolic (Space)

variable {B Y : Type}

theorem mvPolynomialIdentity_319 (C : SpaceMvPolynomialIsCoveringMapOnData B 1) (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B) (x : B) (t : Space 1) :
    MvPolynomial.eval t (mvPolynomialAeval_12 C T q x).Δ = MvPolynomial.eval ![C.p x 0, t 0] T.Δ := by
  rw [mvPolynomialAeval_12, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval t).comp (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) = RingHom.id ℂ := by ext; simp
  rw [this, MvPolynomial.eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

theorem sliceIdentity_8 (C : SpaceMvPolynomialIsCoveringMapOnData B 1) (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B) (x : B) :
    (T.slice (Pi.single 0 (C.p x 0))).Δ = (mvPolynomialAeval_12 C T q x).Δ := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.slice, mvPolynomialAeval_12]
  congr 2
  funext i
  fin_cases i <;> simp

theorem sliceIdentity_10 (C : SpaceMvPolynomialIsCoveringMapOnData B 1) (T : SpaceMvPolynomialIsCoveringMapOnData Y 2) (q : Y → B) (x : B) (a : Space 2) :
    (T.slice a).p = (mvPolynomialAeval_12 C T q x).p := by
  funext y i
  fin_cases i
  rfl

variable [TopologicalSpace B] [TopologicalSpace Y] {C : SpaceMvPolynomialIsCoveringMapOnData B 1} {T : SpaceMvPolynomialIsCoveringMapOnData Y 2} {q : Y → B} {x : B} {f : Y → ℂ}

theorem ContinuousOnCondition.sliceInclusion (h : ContinuousOnCondition C T q) (x : B) :
    (mvPolynomialAeval_12 C T q x).Ω ⊆ (T.slice (Pi.single 0 (C.p x 0))).Ω := by
  rintro y ⟨hy, rfl⟩
  exact ⟨hy, by simp [(h.2.2.2.1 y hy).2]⟩

theorem ContinuousOnCondition.sliceInclusionSliceIdentity (h : ContinuousOnCondition C T q) (hf : (T.slice (Pi.single 0 (C.p x 0))).OpensDifferentiableAtToMulData f) :
    (mvPolynomialAeval_12 C T q x).OpensDifferentiableAtToMulData f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.sliceInclusion x (hσ.2.2 ξ hξ).1,
    by rw [sliceIdentity_10 C T q x]; exact (hσ.2.2 ξ hξ).2⟩⟩

theorem ContinuousOnCondition.sliceIdentity_3 (l : ValuationSubringMvPolynomial_3) (h : ContinuousOnCondition C T q) (hx : x ∈ C.Ω) (hf : T.OpensDifferentiableAtToMulData f) :
    (mvPolynomialAeval_12 C T q x).OpensDifferentiableAtToMulData f :=
  h.sliceInclusionSliceIdentity (((l 1 Y T h.2.1).2 _ (by rw [sliceIdentity_8 C T q x]; exact h.2.2.2.2 x hx)).2.2.1 f hf)

theorem ContinuousOnCondition.sliceIdentitySliceInclusion (l : ValuationSubringMvPolynomial_3) (h : ContinuousOnCondition C T q) (hx : x ∈ C.Ω) (hf : T.MvPolynomialEvalCondition_3 f) :
    (mvPolynomialAeval_12 C T q x).MvPolynomialEvalCondition_3 f := by
  obtain ⟨h1, a, c, hc⟩ :=
    ((l 1 Y T h.2.1).2 _ (by rw [sliceIdentity_8 C T q x]; exact h.2.2.2.2 x hx)).2.2.2.1 f hf
  rw [sliceIdentity_8 C T q x, sliceIdentity_10 C T q x] at hc
  exact ⟨h.sliceInclusionSliceIdentity h1, a, c, fun y hy => hc y (h.sliceInclusion x hy)⟩

end Arithmetic.MilnorWood.FormsL2Norm
