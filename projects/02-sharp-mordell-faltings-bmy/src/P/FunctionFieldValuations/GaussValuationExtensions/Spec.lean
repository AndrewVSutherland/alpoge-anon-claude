import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
open AlgebraicFunctionFields.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
  {Q : Fin m → valuationSubringInProof K L}

theorem injOnGt_2 (V : OrderEmbOfFinCondition L W) (s : Set (valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier)) :
    Set.InjOn (fun P : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier => (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W)) s := fun _ _ _ _ h => by simpa using h

def spec (ν : ValuationSubringTranscendentalPair W f Q) (V : OrderEmbOfFinCondition L W) : Finset (valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier) :=
  (ν.N ∪ Finset.univ.image ν.logLeLogHeight).preimage (fun P => (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W)) (injOnGt_2 V _)

theorem specIffRange (ν : ValuationSubringTranscendentalPair W f Q) {V : OrderEmbOfFinCondition L W} {P : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier} :
    P ∈ spec ν V ↔ ⟨V, P⟩ ∈ ν.N ∨ ⟨V, P⟩ ∈ Set.range ν.logLeLogHeight := by
  rw [spec, Finset.mem_preimage]
  simp

theorem specBound (ν : ValuationSubringTranscendentalPair W f Q) (V : OrderEmbOfFinCondition L W) : ((spec ν V).card : ℤ) ≤ ν.formallySmoothIsLocalRing V := by
  have h1 : (spec ν V).card ≤ ((ν.N ∪ Finset.univ.image ν.logLeLogHeight).filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => ⟨V, P⟩) (fun P hP => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨Finset.mem_preimage.1 (Finset.mem_coe.1 hP), trivial⟩) (injOnGt_2 V _)
  have h2 : ((ν.N ∪ Finset.univ.image ν.logLeLogHeight).filter fun b => b.1 = V).card ≤
      (ν.N.filter fun b => b.1 = V).card + (Finset.univ.filter fun j => (ν.logLeLogHeight j).1 = V).card := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.filter_image]
    exact Finset.card_image_le
  simp only [ValuationSubringTranscendentalPair.formallySmoothIsLocalRing, ValuationSubringTranscendentalPair.rangeBound]
  omega

end Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
