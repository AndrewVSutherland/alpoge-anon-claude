module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.GaloisReductionEstimates.RationalPointHeights.MonoSubsetUnionLeft

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem isRatLeAlgebraMap_2 {h : SubmoduleMaskElimMaskData L} {algebraMapInProof : ℝ} {m0 : ℕ} (hL : ModelCondition h algebraMapInProof m0) {ι : Type} [Fintype ι]
    (ℓ : ι → h.W.M.F × h.W.M.F) {R B o δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (logHeightLeNum : ∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B)
    (hpr : ∀ i, radius (polynomialIff (ℓ i).1) ≤ o ∧ radius (polynomialIff (ℓ i).2) ≤ o) :
    ∃ (hMap_8 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset MixedAlphabetIndex), ∀ i,
      (RenamingDisjointCondition I₀ (hMap_8 i).1 ∧ RenamingDisjointCondition I₀ (hMap_8 i).2) ∧
      (h.IsRat (hMap_8 i).1 (algebraMapInProof * R) (B + algebraMapInProof * R * Real.log (2 * R / δ)) ∧
        h.IsRat (hMap_8 i).2 (algebraMapInProof * R) (B + algebraMapInProof * R * Real.log (2 * R / δ))) ∧
      (dist (hMap_8 i).1 (ℓ i).1 ≤ algebraMapInProof * o + δ ∧ dist (hMap_8 i).2 (ℓ i).2 ≤ algebraMapInProof * o + δ) ∧
      (radius (polynomialIff (hMap_8 i).1) ≤ δ ∧ radius (polynomialIff (hMap_8 i).2) ≤ δ) := by
  classical
  have hc : 0 ≤ algebraMapInProof := by linarith [hL.hundred]
  have hrec : ∀ y : h.W.M.F, h.IsRat y R B → radius (polynomialIff y) ≤ o →
      ∃ (y' : h.W.M.F) (I : Finset MixedAlphabetIndex), RenamingDisjointCondition I y' ∧
        h.IsRat y' (algebraMapInProof * R) (B + algebraMapInProof * R * Real.log (2 * R / δ)) ∧
        dist y' y ≤ algebraMapInProof * o + δ ∧ radius (polynomialIff y') ≤ δ := by
    intro y hy ho
    obtain ⟨I, hI⟩ := Ext.RangeStepCondition.monoSubsetUnionLeft hy.fin
    obtain ⟨y', J, -, hJImpl, hr, hd, hp, -⟩ := hL.algebraMapInProof_18 y R B δ I ∅ hy hI hR hδ hδ1
    have hm : algebraMapInProof * radius (polynomialIff y) ≤ algebraMapInProof * o := mul_le_mul_of_nonneg_left ho hc
    exact ⟨y', I ∪ J, hJImpl, hr, by linarith, hp⟩
  choose f₁ I₁ h₁ using fun i => hrec (ℓ i).1 (logHeightLeNum i).1 (hpr i).1
  choose f₂ I₂ h₂ using fun i => hrec (ℓ i).2 (logHeightLeNum i).2 (hpr i).2
  refine ⟨fun i => (f₁ i, f₂ i), Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i), fun i => ?_⟩
  have s₁ : I₁ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hn⟩
  have s₂ : I₂ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hn⟩
  exact ⟨⟨(h₁ i).1.mono s₁, (h₂ i).1.mono s₂⟩, ⟨(h₁ i).2.1, (h₂ i).2.1⟩,
    ⟨(h₁ i).2.2.1, (h₂ i).2.2.1⟩, ⟨(h₁ i).2.2.2, (h₂ i).2.2.2⟩⟩

end ArtinLSeries.PlaceApproximation
