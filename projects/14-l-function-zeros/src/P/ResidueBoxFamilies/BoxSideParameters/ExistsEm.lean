module
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem existsEm {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ em : ℝ}
    (I : NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ em) {D' R' o' ν' U' δ' loInProof Λ' em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ loInProof)
    (hΛ : Λ ≤ Λ') (he : em ≤ em') :
    ∃ I' : NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D' R' o' ν' lo U' δ' loInProof S Λ' em', I'.y = I.y := by
  refine
    ⟨{ hAddBound_3 := I.hAddBound_3
       hLe_24 := I.hLe_24
       hValueEqZero_3 := I.hValueEqZero_3
       hSubringIdentityIdentity := I.hSubringIdentityIdentity
       y := I.y
       rat := FamilyOperations.rationalPoint I.rat hR hD ho
       filterLeB := I.filterLeB.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => FamilyOperations.actInProof (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := FamilyOperations.hXValueNonneg I.mod hΛ he
       hPowLeQ := I.hPowLeQ }, rfl⟩
  intro Q _ hQ differentiableOnEqExp J
  exact FamilyOperations.actInProof (I.abv Q hQ (fun α => ⟨(differentiableOnEqExp α).1, (differentiableOnEqExp α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ArtinLSeries.RampProfiles.NSideTheory
