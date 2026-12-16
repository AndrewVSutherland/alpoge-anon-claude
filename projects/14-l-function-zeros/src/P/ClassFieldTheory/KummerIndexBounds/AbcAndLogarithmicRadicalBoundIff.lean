import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.SurjectiveEqMultiplicative

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition.ArithmeticCarrier_7

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem abcAndLogarithmicRadicalBoundIff_2 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ ArtinReciprocity.NormIndex.subgroupInProof_20 K p 0 := by
  obtain ⟨φ, -, hkerImpl, -⟩ := ArtinReciprocity.NormIndex.LocalImpl.GalRestrictUnderTheory.surjectiveEqMultiplicative (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let LatticeSubmoduleCondition : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) LatticeSubmoduleCondition).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = LatticeSubmoduleCondition := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (hkerImpl x).1 h1 LatticeSubmoduleCondition

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition.ArithmeticCarrier_7
