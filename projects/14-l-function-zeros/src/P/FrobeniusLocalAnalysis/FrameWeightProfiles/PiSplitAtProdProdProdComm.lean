module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem liftInProof_4 (E : LocalResolutionData L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (detEqFromCols : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') (infinitePlaceInProof : ℕ) (hF : E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb) :
    IsUniformLocal (fun o => ((fun b => Xb b o), fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o)) ∧
    ∀ k : κ, IsDeterminedBy (X k) (pairVariables (Xb (detEqFromCols k)) (E.submoduleExpIdentity_10 detEqFromCols X Xb k)) ∧
      eventProbability (fun o => E.w.submoduleInProof_5 1 (X k) o ≠ E.w.submoduleInProof_5 1 (Xb (detEqFromCols k)) o + E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o) ≤
        E.sc.τ / 32 ∧
      ∀ r : ℕ, eventProbability (fun o => E.finrankBound r (X k) o ≠ E.finrankBound r (Xb (detEqFromCols k)) o + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o) ≤
        E.sc.τ / 32 := by
  obtain ⟨-, -, hU, -, -, -, -, -, -, hDLtQ, -, -⟩ := hF
  have hA : ∀ k o, E.submoduleExpIdentity_10 detEqFromCols X Xb k o =
      X k o + expIdentity_2 (E.w.linearIndependentMemSubmodule 1) q (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Xb (detEqFromCols k) o)) := fun _ _ => rfl
  refine ⟨?_, fun k => ?_⟩
  ·
    let s : (ι → expIdentity E.w.D q') → κ → expIdentity E.w.D q :=
      fun submoduleInProof_41 k => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) q (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) (submoduleInProof_41 (detEqFromCols k)))
    let e : (κ → expIdentity E.w.D q) × (ι → expIdentity E.w.D q') ≃ (ι → expIdentity E.w.D q') × (κ → expIdentity E.w.D q) :=
      { toFun := fun p => (p.2, p.1 + s p.2)
        invFun := fun p => (p.2 - s p.1, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact ExportDependsOnTheory.submoduleIndep hU e
  · have pairInProof_27 : IsUniformLocal (pairVariables (X k) (Xb (detEqFromCols k))) := by
      have h := ExportDependsOnTheory.submoduleIndep hU
        ((Equiv.prodCongr (Equiv.piSplitAt k fun _ => expIdentity E.w.D q)
          (Equiv.piSplitAt (detEqFromCols k) fun _ => expIdentity E.w.D q')).trans (Equiv.prodProdProdComm _ _ _ _))
      exact ExportDependsOnTheory.submoduleSubmoduleHA h
    have hB : ∀ c : expIdentity E.w.D q', univSup_2 (E.w.linearIndependentMemSubmodule 1) ((fun c => -lieLeNorm (E.w.linearIndependentMemSubmodule 1) c) c) ≤ q' := by
      intro c
      have h := univSupLtQ (E.w.linearIndependentMemSubmodule 1) c
      have he : univSup_2 (E.w.linearIndependentMemSubmodule 1) (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) c) = univSup_2 (E.w.linearIndependentMemSubmodule 1) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) c) := by
        unfold univSup_2; simp
      simp only [he]
      omega
    obtain ⟨-, hpr⟩ := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.infinitePlaceLeCard (X k) (Xb (detEqFromCols k)) pairInProof_27 (fun c => -lieLeNorm (E.w.linearIndependentMemSubmodule 1) c) hB
    have logHeightLeFinrank : eventProbability (fun o => E.w.submoduleInProof_5 1 (X k) o ≠ E.w.submoduleInProof_5 1 (Xb (detEqFromCols k)) o + E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o) =
        eventProbability (fun o => E.w.submoduleInProof_5 1 (E.w.submoduleSubfieldZMod 1 (X k) ((fun c => -lieLeNorm (E.w.linearIndependentMemSubmodule 1) c) ∘ Xb (detEqFromCols k))) o ≠
          E.w.submoduleInProof_5 1 (X k) o + (fun c => -lieLeNorm (E.w.linearIndependentMemSubmodule 1) c) (Xb (detEqFromCols k) o)) := by
      refine ExportDependsOnTheory.propextSubmoduleEq fun o => ?_
      change _ ≠ _ ↔ E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o ≠ _
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hbdImpl : (Fintype.card E.w.D : ℝ) * q' / q ≤ E.sc.τ / 32 := by
      rw [div_le_iff₀ hq0Impl]; linarith
    have hAddIdentity_63 := logHeightLeFinrank ▸ hpr.trans hbdImpl
    refine ⟨?_, hAddIdentity_63, fun r => ?_⟩
    · intro ω ω' h
      have h1 : Xb (detEqFromCols k) ω = Xb (detEqFromCols k) ω' := congrArg Prod.fst h
      have h2 : E.submoduleExpIdentity_10 detEqFromCols X Xb k ω = E.submoduleExpIdentity_10 detEqFromCols X Xb k ω' := congrArg Prod.snd h
      have key : ∀ o, X k o = E.submoduleExpIdentity_10 detEqFromCols X Xb k o - expIdentity_2 (E.w.linearIndependentMemSubmodule 1) q (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Xb (detEqFromCols k) o)) :=
        fun o => by rw [hA, add_sub_cancel_right]
      rw [key ω, key ω', h2, h1]
    · refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) hAddIdentity_63
      intro o h h'
      apply h
      show expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (E.w.submoduleInProof_5 1 (X k) o) =
        expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (E.w.submoduleInProof_5 1 (Xb (detEqFromCols k)) o) +
          expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o)
      rw [h', expIdentityIdentity]

end ArtinLSeries.IsGaloisProdCongrTheory

end
