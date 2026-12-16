module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.NestShrinkNestData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

open Classical in
theorem spanIdentity_66 {ν : Type} [Fintype ν] [DecidableEq ν] (P : Nat.Primes) (n : ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i))
    (E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o)
    (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0) :
    (boxSum Finset.univ fun γ => boxSum Finset.univ fun τ' =>
        if (γ, τ') ∈ inrInProof_2 then w.derivationInProof.coneImpl P n (a (γ, τ')) (E (γ, τ')) else 0) =
      boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (a i) (E i) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hHyx := ZeroFreeHalfPlane.evalAddMonoidHomZMod hE
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (ZeroFreeHalfPlane.cardZModGt hE)
      (x := fun i => spanRange (w.derivationInProof.sys P h7) n (a i) (E i))
      fun i => ⟨(ZeroFreeHalfPlane.Cone.spanRange_4 (w.derivationInProof.sys P h7) (ha i)).isCentered _ (hHyx i),
        (ZeroFreeHalfPlane.Cone.spanRange_4 (w.derivationInProof.sys P h7) (ha i)).eqv.aevalEqU (hHyx i)⟩
    have hDerivationIdentity_8 : (w.derivationInProof.core P).evalEqZero_2 0 = 0 := by
      have h := ZeroFreeHalfPlane.Core.spanIdentity_10 (w.derivationInProof.core P) (∅ : Finset Unit) (fun _ => 0)
      simpa [boxSum] using h
    have hif : ∀ i, (if i ∈ inrInProof_2 then w.derivationInProof.coneImpl P n (a i) (E i) else 0) =
        (w.derivationInProof.core P).evalEqZero_2 (spanRange (w.derivationInProof.sys P h7) n (a i) (E i)) := by
      intro i
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
      split_ifs with hi
      · rfl
      · rw [ha0 i hi, ZeroFreeHalfPlane.Cone.valueEqZero_37 (w.derivationInProof.sys P h7) (hHyx i), hDerivationIdentity_8]
    have hinImpl : (fun γ => boxSum Finset.univ fun τ' =>
        if (γ, τ') ∈ inrInProof_2 then w.derivationInProof.coneImpl P n (a (γ, τ')) (E (γ, τ')) else 0) =
        fun γ => (w.derivationInProof.core P).evalEqZero_2 (boxSum Finset.univ fun τ' => spanRange (w.derivationInProof.sys P h7) n (a (γ, τ')) (E (γ, τ'))) := by
      funext γ
      rw [ZeroFreeHalfPlane.Core.spanIdentity_10 (w.derivationInProof.core P)]
      exact spanIdentity fun τ' _ => hif (γ, τ')
    rw [hinImpl, ← ZeroFreeHalfPlane.Core.spanIdentity_10 (w.derivationInProof.core P)]
    have hr : (fun i => w.derivationInProof.coneImpl P n (a i) (E i)) =
        fun i => (w.derivationInProof.core P).evalEqZero_2 (spanRange (w.derivationInProof.sys P h7) n (a i) (E i)) := by
      funext i
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
    rw [hr, ← ZeroFreeHalfPlane.Core.spanIdentity_10 (w.derivationInProof.core P)]
    congr 1
    rw [← ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_37 hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  · have hz : ∀ i, w.derivationInProof.coneImpl P n (a i) (E i) = 0 := fun i => by
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_neg h7]
    simp only [hz, ite_self, ZeroFreeHalfPlane.spanEqZero_6]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.NestShrinkNestData
