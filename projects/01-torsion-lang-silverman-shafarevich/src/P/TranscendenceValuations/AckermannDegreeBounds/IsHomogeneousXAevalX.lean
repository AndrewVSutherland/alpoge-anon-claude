import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
set_option autoImplicit false

namespace SmallPointsDescent.G
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem hupImpl (a : τ → MvPolynomial ι AlgebraicClosureCarrier) (h : ∀ j, (a j).IsHomogeneous 1) : ∃ C : ℝ, ∀ z, affineHeightImpl (fun j => aeval z (a j)) ≤ affineHeightImpl z + C := by
  simpa only [Nat.cast_one, one_mul] using ProjectivizationRepTheory.aevalIdentity_28 a h
theorem hlowImpl {I : Ideal (MvPolynomial ι AlgebraicClosureCarrier)} (hom : Hom I) (e : τ → ι) (nd : ∀ x : ι → AlgebraicClosureCarrier, I ≤ colLeSpan AlgebraicClosureCarrier x → x ∘ e = 0 → x = 0) :
    ∃ C : ℝ, ∀ x : ι → AlgebraicClosureCarrier, I ≤ colLeSpan AlgebraicClosureCarrier x → affineHeightImpl x ≤ affineHeightImpl (x ∘ e) + C := by
  obtain ⟨t, G, h⟩ := UniformBoundedness.KillingFormToSubmoduleCondition.mvPolynomialMemIsHomogeneous hom (F := fun j => X (e j)) (δ := 1) (fun j => isHomogeneous_X AlgebraicClosureCarrier (e j)) fun x a b =>
    nd x (fun P p => a P p) (funext fun j => by simpa [UniformBoundedness.KillingFormToSubmoduleCondition.matrixInProof_44] using congrFun b j)
  obtain ⟨C₁, h₁⟩ := ProjectivizationRepTheory.aevalIdentity_28 (fun p : ι × τ => G p.1 p.2) fun p => (h p.1).2 p.2
  obtain ⟨C₂, h₂⟩ := hupImpl (fun i : ι => ∑ j, (X ((i, j), j) : MvPolynomial ((ι × τ) × τ) AlgebraicClosureCarrier)) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_X _ _
  refine ⟨C₁ + C₂, fun x a => ?_⟩
  have b := h₂ fun p => aeval x (G p.1.1 p.1.2) * (x ∘ e) p.2
  have c := affineHeightIdentity_4 x (t + 1)
  rw [show (fun i => x i ^ (t + 1)) = fun i => ∑ j, aeval x (G i j) * (x ∘ e) j from funext fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, Function.comp_apply] using RingHom.mem_ker.1 (a (h i).1)] at c
  simp only [map_sum, aeval_X] at b
  push_cast at c
  linarith [h₁ x, ProjectivizationRepTheory.KillingFormToSubmoduleCondition.affineHeightBound_2 (fun p : ι × τ => aeval x (G p.1 p.2)) (x ∘ e)]

end SmallPointsDescent.G
