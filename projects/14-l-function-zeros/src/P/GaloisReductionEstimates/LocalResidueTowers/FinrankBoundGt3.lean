module

public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.MeasureSubgroupEquivCondition

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D] (L : RedData S D)

theorem finrankBoundGt_3 : IsUniformLocal fun ω => (L.finrankBound S.r ω, L.V ω, L.A ω) := by
  have hdvd : S.P ^ S.r ∣ S.Ω := ⟨S.w, rfl⟩
  let g : ZMod S.Ω →+* ZMod (S.P ^ S.r) := ZMod.castHom hdvd (ZMod (S.P ^ S.r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let explicitBounds_11 : expIdentity D S.Ω →+ expIdentity D (S.P ^ S.r) := AddMonoidHom.compLeft g.toAddMonoidHom D
  have hDiscrEqOne : Function.Surjective explicitBounds_11 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : expIdentity D S.Ω × expIdentity D S.cardOnePoint × ((j : Fin S.r) → expIdentity D (S.N (j + 1))) × (Fin S.r → expIdentity D S.ForAllDataFrameCondition) →+
      expIdentity D (S.P ^ S.r) × expIdentity D S.cardOnePoint × ((j : Fin S.r) → expIdentity D (S.N (j + 1))) :=
    explicitBounds_11.prodMap ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _))
  have hf : Function.Surjective f := by
    rintro ⟨y, v, a⟩
    obtain ⟨x, hx⟩ := hDiscrEqOne y
    exact ⟨(x, v, a, 0), by simp [f, hx]⟩
  have h := IsUniformLocal.comp L.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hf)
  convert h using 1
  funext ω
  simp [f, explicitBounds_11, g, RedData.finrankBound]
  funext c
  show ((L.submoduleExpIdentity_2 ω c).val : ZMod (S.P ^ S.r)) = ZMod.cast (L.submoduleExpIdentity_2 ω c)
  rw [ZMod.cast_eq_val]

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.MeasureSubgroupEquivCondition
