module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubring
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MidCells
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CastHomSurjectiveCastHom
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.IsOpenMemTarget
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MvPolynomial

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubring_3 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a s : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → MeasurableBddAboveCarrier.subringInProof_3 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨k₁, c₁, hallImpl⟩ := localResolutionDataSubring_2 (L := L) k
  obtain ⟨k₂, c₂, hend⟩ := midCells (L := L) 0 k₁
  obtain ⟨k₃, c₃, hSphereMembership⟩ := IsGaloisTopTheory.mvPolynomialInProof_4 (L := L) k₂
  obtain ⟨c₄, valuationAlgebraMap_5⟩ := IsGaloisTopTheory.isOpenMemTarget (L := L) k₂
  obtain ⟨diagonalInProof_6, hframe⟩ := IsGaloisTopTheory.fieldIdentity (L := L)
  obtain ⟨c₆, elimSym_2⟩ := IsGaloisTopTheory.topBound_2 (L := L)
  refine ⟨k₃, max c₁ (max c₂ (max c₃ (max c₄ (max diagonalInProof_6 c₆)))), ?_⟩
  intro E hE m r a s hm realInProof_34 hmn ha hs hr hle flagInProof
  have h₁ : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have h₂ : E.SubringLamCondition c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : E.SubringLamCondition c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₄ : E.SubringLamCondition c₄ := hE.mono ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have h₅ : E.SubringLamCondition diagonalInProof_6 := hE.mono (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h₆ : E.SubringLamCondition c₆ := hE.mono (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  refine hallImpl E h₁ m r a hm realInProof_34 hmn ha hr ?_
  intro hCardBound_12
  obtain ⟨D, D₁, D₂, A₁, A₂, W, Ê, H₁, H₂, hU, hA₁, hA₂, hDist_5, hDist_6, hD, hWD, hLeMaxRight, hLeMaxRight_2, hLeMaxRight_4, hLeMaxRight_3, hIndepIdentity_12,
    hframeInProof_2⟩ := hframe E h₅ m r a hm realInProof_34 hmn ha hr hCardBound_12
  have hfsImpl : E.MatrixPosCardBitsData m s E.top := (elimSym_2 E h₆ m r s hm realInProof_34 hmn hs hr hCardBound_12).1
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (0 : ℕ) := by simp
  exact hend E h₂ m r a (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) Ê H₁ H₂ A₁ A₂
    (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D) hcard hm realInProof_34 hmn ha hr (fun _ => hfsImpl) hU hA₁ hA₂ hDist_5 hDist_6
    (valuationAlgebraMap_5 E h₄ m r a s hm realInProof_34 hmn ha hs hr hCardBound_12 D W hWD)
    (hSphereMembership E h₃ m r a s hm realInProof_34 hmn ha hs hr hle flagInProof hCardBound_12 D D₁ A₁ W hD hLeMaxRight hA₁ hLeMaxRight_4 hIndepIdentity_12)
    (hSphereMembership E h₃ m r a s hm realInProof_34 hmn ha hs hr hle flagInProof hCardBound_12 D D₂ A₂ W hD hLeMaxRight_2 hA₂ hLeMaxRight_3 hframeInProof_2) hCardBound_12

end ArtinLSeries.LocalResolutionData

end
