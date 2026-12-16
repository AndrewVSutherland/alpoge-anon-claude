module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.IntermediateField
public import P.VarietiesOverNumberFields.PlacesAndVarieties.IntermediateFieldGen

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_34
open Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.Variety Arithmetic.V Module

variable {k : Type} [Field k] {V : Variety k}

variable [NumberField k]

theorem algebraicIndependentGt_5 (hE : NumberFieldEqnConditionCondition) (hD : NumberFieldDimCondition) (A : V.Divisor)
    (h : Algebra.IsAlgebraic (intermediateFieldInProof_29 A) V.K) :
    ∃ (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K),
      (∀ i, 0 < m i ∧ A.WittVectorMvPolynomialCondition (m i) (s i) ∧ A.WittVectorMvPolynomialCondition (m i) (s' i) ∧ s' i ≠ 0) ∧
        AlgebraicIndependent k fun i => s i / s' i := by
  obtain ⟨_, _, 𝒜, -, -⟩ := hE k V Empty Empty.elim
  have hτ := isTranscendenceBasisInProof_13 hD 𝒜
  let S : Set V.K :=
    {f | ∃ m, 0 < m ∧ ∃ s s', A.WittVectorMvPolynomialCondition m s ∧ A.WittVectorMvPolynomialCondition m s' ∧ s' ≠ 0 ∧ f = s / s'}
  have hK : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  obtain ⟨u, hPMemS, hu⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.mp (hτ.cardinalMk_eq hu)
  choose m hm s s' hs hs' h0 he using fun i => hPMemS (e i).2
  refine ⟨m, s, s', fun i => ⟨hm i, hs i, hs' i, h0 i⟩, ?_⟩
  have hfunImpl : (fun i => s i / s' i) = ((↑) : u → V.K) ∘ e := funext fun i => (he i).symm
  rw [hfunImpl]
  exact hu.1.comp e e.injective

end Arithmetic.CompleteVarieties.ArithmeticCondition_34
