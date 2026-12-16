import P.PureShimuraVarieties.RootsAndWeights.SumPriority

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset AckLeAckLtAckRightTheory Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [LstSubgroupCondition K α] [LstSubgroupCondition K β] [LstSubgroupCondition K γ] [LstSubgroupCondition K δ] [LstSubgroupCondition K E]

namespace valuationSubringInProof
open Complex
variable {α : Type} [LstSubgroupCondition ℝ α] {f : α → ℂ} {g g' : α → ℝ} [h : valuationSubringInProof ℝ s f i]
instance existsEncArr : valuationSubringInProof ℝ s (fun a => (f a).re) i := ⟨h.c, co h.h (0 : Fin 2)⟩
instance integrableGtNorm : valuationSubringInProof ℝ s (fun a => (f a).im) i := ⟨h.c, co h.h (1 : Fin 2)⟩
omit h in
theorem valuationSubringGtMax [h : valuationSubringInProof ℝ s g i] [h' : valuationSubringInProof ℝ s g' j] : valuationSubringInProof ℝ s (fun a => (⟨g a, g' a⟩ : ℂ)) (max i j) :=
  ⟨h.up.c, ofFnEqCoeff (Fin.forall_fin_two.2 ⟨h.up.h, h'.up.h⟩)⟩
omit h in
instance instValuationSubring_3 [h : valuationSubringInProof ℝ s g i] : valuationSubringInProof ℝ s (fun a => (g a : ℂ)) i := have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.c⟩; (valuationSubringGtMax (g' := fun _ => 0)).up
instance sumIdentity_13 : valuationSubringInProof ℝ s (fun a => star (f a)) (i + 1) := (valuationSubringGtMax (g := fun a => (f a).re) (g' := fun a => -(f a).im)).up
instance cjImpl : valuationSubringInProof ℝ s (fun a => starRingEnd ℂ (f a)) (i + 1) := sumIdentity_13
instance detIdentity : valuationSubringInProof ℝ s (fun a => normSq (f a)) (i + 2) :=
  (add (h := mul (h := existsEncArr) (h' := existsEncArr)) (h' := mul (h := integrableGtNorm) (h' := integrableGtNorm))).up.continuousAtGt fun _ => normSq_apply _
instance (priority := 1100) idealEqLog : valuationSubringInProof ℝ s (fun a => ‖f a‖ ^ 2) (i + 2) := detIdentity.continuousAtGt fun _ => (normSq_eq_norm_sq _).symm
omit h
instance instValuationSubring : valuationSubringInProof ℝ s Complex.re 0 := existsEncArr (h := id')
instance instValuationSubring_2 : valuationSubringInProof ℝ s Complex.im 0 := integrableGtNorm (h := id')
instance instValuationSubringOfReal : valuationSubringInProof ℝ s ofReal 0 := instValuationSubring_3 (h := id')
instance instValuationSubringStar : valuationSubringInProof ℝ s (star : ℂ → ℂ) 1 := sumIdentity_13 (h := id')
variable [Fintype σ] [Fintype τ]
instance instValuationSubringStar_2 {f : α → σ → ℂ} [h : MvPolynomialCarrier_3 ℝ s f i] : valuationSubringInProof ℝ s (fun a => star (f a)) (i + 1) :=
  ⟨h.p.up.c, fun y => (sumIdentity_13 (h := eNNRealIdentity (h := h.p))).h y.2⟩
instance addBound_2 {f : α → Matrix σ τ ℂ} [h : valuationSubringInProof ℝ s f i] : valuationSubringInProof ℝ s (fun a => (f a)ᴴ) (i + 1) :=
  algebraMapLeMul h.up.c fun x y => sumIdentity_13 (h := h.existsNeZeroInjective y x)
instance : MatrixSymCondition ℝ ℂ ℝ := ⟨fun h h' => (mul (h := instValuationSubring_3 (h := h)) (h' := h')).up.continuousAtGt fun _ => real_smul⟩
theorem fderivEqZero {β : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℝ β] [InrInlCondition α] [InrInlCondition β] {f : α → β} (h : valuationSubringInProof ℂ s f i) [mulIdentity s (contDiffAtEqFderiv ℝ α) j] : valuationSubringInProof ℝ s f (max i j + 1) :=
  casesZero (subgroupEquivEval s _ _) (P.fderivEqZero (s.factorialBoundIdentity _) h.up.c (subgroupEquivEval s _ _) h.up.h)
end valuationSubringInProof

end PureShimuraBounds.K
