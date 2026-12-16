module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowGt
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.MulLeTop
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.TopLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TopIsGaloisTheory

theorem mulLeTop_8 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (mvPolynomialGt_2 naturalInProof_52 : ι → ℕ) [∀ i, NeZero (mvPolynomialGt_2 i)]
      [∀ i, NeZero (naturalInProof_52 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i))
      (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ mvPolynomialGt_2 i) → (∀ i, E.P ^ r ∣ naturalInProof_52 i) → (∀ i, naturalInProof_52 i * E.Υ ≤ mvPolynomialGt_2 i) → (∀ i, mvPolynomialGt_2 i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      IsUniformLocal (pairVariables (fun ω i => IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω) (fun ω i => IsGaloisNeZeroTheory_3.computableGtSub (X i) (D i) ω)) ∧
      (∀ i, eventProbability (fun o => E.w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H)
          (fun l => IsGaloisNeZeroTheory_3.computableGtSub (X l) (D l)) i) o ≠
          1 * E.w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (IsGaloisNeZeroTheory_3.computableGtSub (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, expIdentity E.w.D (mvPolynomialGt_2 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ToNatOneValNatCastOfLtTheory.mulLeTop_2 (L := L) κ
  obtain ⟨c₂, h₂⟩ := PowLeCardPiTheory.topLePow_3 (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G mvPolynomialGt_2 naturalInProof_52 _ _ X D H hι hr hG hdetImpl hX hD coeffCondition_101 hqX hU
  exact ⟨CoeProdMapCoeIdTheory.powGt_28 E r G mvPolynomialGt_2 naturalInProof_52 X D H hr hdetImpl hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G mvPolynomialGt_2 naturalInProof_52 X D H hι hr hG hdetImpl hX hD coeffCondition_101 hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) mvPolynomialGt_2 hι hqX⟩

end TopIsGaloisTheory

end ArtinLSeries.LocalResolutionData

end
