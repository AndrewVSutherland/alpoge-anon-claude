import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic
import P.MilnorWoodMethod.LaurentPlaneModels.SubalgebraMetric

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

private theorem tagEqY_2 (cl : CardInjectiveSupportMonomialPrimes) {g : ℕ} {R : Type} [CommRing R] {C₀ : MvPolynomialPolynomialConstBallData R g}
    (ρ : R →+* ℂ) (hρ : Function.Surjective ρ) (hvImpl : (C₀.map ρ).IsAdmissibleImpl) {y : ℂ⸨X⸩} (hy : y ∈ (C₀.map ρ).ring) :
    ∃ y₀ ∈ C₀.ring, tagInProof ρ y₀ = y := by
  rw [(cl g ℂ _ hvImpl).1] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨C₀.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨z₀, hz, rfl⟩ := hz
    exact ⟨y₀ + z₀, add_mem hy hz, map_add _ _ _⟩
  | smul c y _ hy =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨c₀, rfl⟩ := hρ c
    exact ⟨c₀ • y₀, cardEqPow c₀ hy, tagIdentity_5 ρ c₀ y₀⟩

private theorem shiftEqAlgebraMap {g k : ℕ} {R : Type} [CommRing R] (C₀ : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* ℂ) (a : Fin k → R) :
    (shift C₀ k a).map ρ = shift (C₀.map ρ) k (fun j => ρ (a j)) := by
  rw [← tagIdentity_4, shift, map_add, map_sum]
  simp only [tagIdentity_5]
  rfl

theorem exists_liftImpl (cl : CardInjectiveSupportMonomialPrimes) (fa : MvPolynomialDenCondition) {g k : ℕ} {C : ℂ → MvPolynomialPolynomialConstBallData ℂ g} {r : ℝ} (hr : (0 : ℂ) ∈ ball 0 r)
    (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hvImpl : ∀ s ∈ ball (0 : ℂ) r, (C s).cardLeDistBound = (C 0).cardLeDistBound ∧ (C s).IsAdmissibleImpl) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (C₀ : MvPolynomialPolynomialConstBallData (subalgebraBall r) g) (φ₀ f₀ : (subalgebraBall r)⸨X⸩)
      (h₀ : Fin k → (subalgebraBall r)⸨X⸩), C₀.IsAdmissibleImpl ∧ φ₀ ∈ C₀.ring ∧ f₀ ∈ C₀.ring ∧ CoeffCondition_2 k φ₀ ∧ CoeffCondition_2 (k + 1) f₀ ∧
      (∀ i, h₀ i ∈ C₀.ring) ∧ (∀ p : ball (0 : ℂ) r, C₀.map (subalgebraMetric p) = C p ∧ φ₀.map (subalgebraMetric p) = shift (C p) k a ∧
        f₀.map (subalgebraMetric p) = (C p).f (k + 1)) ∧ ∀ i, (h₀ i).map (subalgebraMetric ⟨0, hr⟩) = (h i).1 := by
  have : Nonempty (ball (0 : ℂ) r) := ⟨⟨0, hr⟩⟩
  obtain ⟨C₀, hC₀, hmapImpl⟩ := fa g _ (subalgebraBall r) (C 0).cardLeDistBound (fun p : ball (0 : ℂ) r => C p)
    (fun p => (hvImpl p p.2).symm) fun j w => ⟨_, hd j w, fun _ => rfl⟩
  replace hmapImpl : ∀ p : ball (0 : ℂ) r, C₀.map (subalgebraMetric p) = C p := hmapImpl
  obtain ⟨-, -, -, hshift, -⟩ := cl g _ C₀ hC₀
  obtain ⟨hφ, hφ'⟩ := (hshift k hk _).2 ⟨fun j => algebraMap ℂ _ (a j), rfl⟩
  obtain ⟨hf, hf'⟩ := (hshift (k + 1) (by omega) (C₀.f (k + 1))).2 ⟨0, by simp [shift]⟩
  have hlift : ∀ i, ∃ y₀ ∈ C₀.ring, tagInProof (subalgebraMetric ⟨0, hr⟩) y₀ = (h i).1 := fun i =>
    tagEqY_2 cl _ (fun c => ⟨algebraMap ℂ _ c, rfl⟩) (hmapImpl _ ▸ (hvImpl 0 hr).2) (hmapImpl _ ▸ (h i).2)
  choose h₀ hmem hh₀ using hlift
  refine ⟨C₀, _, _, h₀, hC₀, hφ, hf, hφ', hf', hmem, fun p => ⟨hmapImpl p, ?_, ?_⟩, hh₀⟩
  · rw [shiftEqAlgebraMap, hmapImpl]
    rfl
  · rw [← hmapImpl]
    rfl

end Arithmetic.MilnorWood.PointedCurveAlgebra
