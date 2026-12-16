module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.LeOfNotLtEvalAddMonoidHom
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityBound_5 : ∀ infinitePlaceInProof : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ r : ℕ, E.NumberFieldCloseLogHeightSetupData m r q' → ∀ k : κ, ∃ Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r),
      IsUniformLocal (fun o => (Ê o, (fun k' => E.submoduleExpIdentity_10 detEqFromCols X Xb k' o), fun b : {b : ι // b ≠ detEqFromCols k} => Xb b.1 o)) ∧
      eventProbability (fun o => Ê o ≠ E.finrankBound r (X k) o) ≤ E.sc.τ / 8 := by
  intro infinitePlaceInProof
  obtain ⟨c, hc⟩ := LocalResolutionData.expIdentityBound_3 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r hS k
  obtain ⟨hU, hV⟩ := liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF
  have hU' : IsUniformLocal (fun o => (Xb (detEqFromCols k) o, ((fun k' => E.submoduleExpIdentity_10 detEqFromCols X Xb k' o),
      fun b : {b : ι // b ≠ detEqFromCols k} => Xb b.1 o))) := by
    have h1 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hU
      ((Equiv.prodCongr (Equiv.piSplitAt (detEqFromCols k) fun _ : ι => expIdentity E.w.D q') (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
    exact h1
  obtain ⟨W, hWU, hW⟩ := hc E hE r q' (Xb (detEqFromCols k))
    (fun o => ((fun k' => E.submoduleExpIdentity_10 detEqFromCols X Xb k' o), fun b : {b : ι // b ≠ detEqFromCols k} => Xb b.1 o)) hU' hS.2.1
  let G : ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k} → expIdentity E.w.D q')) → expIdentity E.w.D (E.P ^ r) :=
    fun v => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (v.1 k))
  let e : expIdentity E.w.D (E.P ^ r) × ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k} → expIdentity E.w.D q')) ≃
      expIdentity E.w.D (E.P ^ r) × ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k} → expIdentity E.w.D q')) :=
    { toFun := fun p => (p.1 + G p.2, p.2)
      invFun := fun p => (p.1 - G p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun o => W o + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o, ?_, ?_⟩
  · exact ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hWU e
  · have hk := (hV k).2.2 r
    have h0 := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 fun o => W o ≠ E.finrankBound r (Xb (detEqFromCols k)) o
    have hle := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5 (A := fun o => W o + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o ≠ E.finrankBound r (X k) o)
      (B := fun o => W o ≠ E.finrankBound r (Xb (detEqFromCols k)) o)
      (C := fun o => E.finrankBound r (X k) o ≠ E.finrankBound r (Xb (detEqFromCols k)) o + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k) o)
      (fun o hB hC hA => by
        push_neg at hB hC
        exact hA (by rw [hB, hC]))
    linarith

end ArtinLSeries.IsGaloisProdCongrTheory

end
