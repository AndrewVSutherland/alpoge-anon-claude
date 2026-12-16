module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ShiftIntegrableOn
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem selIdentity_13 {ι : Type} (f : κ → ι) : selImpl O f = toidealMvPowerSeries (selImpl ℤ f) := by
  ext k i
  simp [selImpl, toidealMvPowerSeries, Matrix.map_apply, apply_ite]

theorem isoIdentity (U : B.isoInProof.toSubmoduleSystem.Sub Unit) : B.iso κ (U.pow κ) = (B.iso Unit U).pow κ := by
  rw [SubmoduleSystem.Sub.powEqENNReal, SubmoduleSystem.Sub.powEqENNReal, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, selIdentity_13, B.matrixSub_5]

section PlaceApproximation

variable {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ)

theorem isoBound_2 {Λ : B.T.Sub Unit} (t : Matrix κ' κ O) : B.iso κ' (((B.iso κ).symm (Λ.pow κ)).map t) ≤ Λ.pow κ' := by
  obtain ⟨U, rfl⟩ := (B.iso Unit).surjective Λ
  rw [← isoIdentity B (κ := κ), ← isoIdentity B (κ := κ'), OrderIso.symm_apply_apply, OrderIso.le_iff_le]
  exact SubmoduleSystem.Sub.arithmeticActionSumMemLe t U

theorem monotoneGtGrpOver : Monotone fun S : M.Sub κ => subInProof_104 h (B.grpOver S) := fun S S' hle =>
  infLeInfLeftClosedLe h (B.hGrpOverIdentity S).1.1 (B.hGrpOverIdentity S').1.1 (B.grpOver.monotone hle)

def subInProof_180 : M.Sub κ →o B.T.Sub κ := ⟨fun S => subInProof_104 h (B.grpOver S), monotoneGtGrpOver B h⟩

theorem artinLSeriesEq_12 (S : M.Sub κ) :
    (B.T.isTranscendenceBasisInProof Λ h).IsPure (subInProof_180 B h S) ∧ (B.T.isTranscendenceBasisInProof Λ h).localRank (subInProof_180 B h S) = FiniteMassSubmoduleSystem.rank S := by
  obtain ⟨h1, h2⟩ := closedEqValueNonneg h (B.hGrpOverIdentity S).1
  exact ⟨h1, h2.trans (B.hGrpOverIdentity S).2⟩

theorem directSumSubmodulesIdentity_26 (S : M.Sub κ) (S' : M.Sub κ') :
    subInProof_180 B h (S.directSum S' : M.Sub (κ ⊕ κ')) = (subInProof_180 B h S).directSum (subInProof_180 B h S') := by
  show subInProof_104 h (B.grpOver (S.directSum S')) = (subInProof_104 h (B.grpOver S)).directSum (subInProof_104 h (B.grpOver S'))
  rw [B.subInProof_17]
  exact directSumSubmodulesIdentity_23 h (B.hGrpOverIdentity S).1 (B.hGrpOverIdentity S').1

theorem comapSubmoduleEqIso (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    subInProof_180 B h (S ⊓ S'.comap (toF t)) = subInProof_180 B h S ⊓ B.iso κ (((B.iso κ').symm (subInProof_180 B h S')).comap t) := by
  show subInProof_104 h (B.grpOver (S ⊓ S'.comap (toF t))) =
    subInProof_104 h (B.grpOver S) ⊓ B.iso κ (((B.iso κ').symm (subInProof_104 h (B.grpOver S'))).comap t)
  have hC := (B.hGrpOverIdentity S).1.1
  have hC' := (B.hGrpOverIdentity S').1.1
  have sumBound : Λ.pow κ ≤ B.iso κ (((B.iso κ').symm (Λ.pow κ')).comap t) := by
    rw [← OrderIso.symm_apply_le, ← SubmoduleSystem.Sub.comapSubmoduleIff, OrderIso.le_symm_apply]
    exact isoBound_2 B t
  simp only [subInProof_104]
  rw [B.grpOverIdentity, B.matrixInProof_312 _ t _ hC _ hC']
  simp only [InfHomClass.map_inf, SubmoduleSystem.Sub.comapSubmoduleIdentity_3]
  apply le_antisymm
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans sumBound) (inf_le_right.trans inf_le_right))
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem isoLeToF (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (subInProof_180 B h S)).map t) ≤ subInProof_180 B h (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (subInProof_104 h (B.grpOver S))).map t) ≤ subInProof_104 h (B.grpOver (S.map (toF t)))
  have hC := (B.hGrpOverIdentity S).1.1
  refine le_inf ?_ ?_
  · refine le_trans ((B.iso κ').monotone (SubmoduleSystem.Sub.monoIdentity t ((B.iso κ).symm.monotone inf_le_left))) ?_
    exact isoBound_2 B t
  · refine le_trans ((B.iso κ').monotone (SubmoduleSystem.Sub.monoIdentity t ((B.iso κ).symm.monotone inf_le_right))) ?_
    rw [← B.powMembership_5 _ t _ hC]
    exact (B.T.monotoneInProof _ (B.matrixInProof_159 t _ hC) (B.hGrpOverIdentity _).1.1).mpr (B.toLinearMapIdentity t S)

end PlaceApproximation

def _root_.ZeroFreeHalfPlane.Field.PairCondition.isTranscendenceBasisInProof (B : PairCondition 𝔽 O M P 𝔓) (Λ : B.T.Sub Unit) (h : ElimInrCondition B.T Λ) :
    PairCondition 𝔽 O M P 𝔓 :=
  { B with
    T := B.T.isTranscendenceBasisInProof Λ h
    matrixInProof_271 := fun t => isoBound_2 B t
    grpOver := subInProof_180 B h
    hGrpOverIdentity := artinLSeriesEq_12 B h
    subInProof_17 := directSumSubmodulesIdentity_26 B h
    grpOverIdentity := comapSubmoduleEqIso B h
    toLinearMapIdentity := isoLeToF B h }

section Comp

variable (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem monotoneGtGrpOver_2 : Monotone fun S : M.Sub κ => B.grpOver (φ.app κ S) := fun _ _ hle =>
  B.grpOver.monotone (OrderHomClass.mono (φ.app κ) hle)

def subInProof_140 : M.Sub κ →o B.T.Sub κ := ⟨fun S => B.grpOver (φ.app κ S), monotoneGtGrpOver_2 B φ⟩

include hφ in
theorem artinLSeriesEq_16 (S : M.Sub κ) : B.T.IsPure (subInProof_140 B φ S) ∧ B.T.localRank (subInProof_140 B φ S) = FiniteMassSubmoduleSystem.rank S :=
  ⟨(B.hGrpOverIdentity _).1, (B.hGrpOverIdentity _).2.trans (hφ κ S)⟩

theorem directSumSubmodulesIdentity_25 (S : M.Sub κ) (S' : M.Sub κ') :
    subInProof_140 B φ (S.directSum S' : M.Sub (κ ⊕ κ')) = (subInProof_140 B φ S).directSum (subInProof_140 B φ S') := by
  show B.grpOver (φ.app _ (S.directSum S')) = (B.grpOver (φ.app κ S)).directSum (B.grpOver (φ.app κ' S'))
  rw [SubmoduleSystem.Hom.appIdentity_9]
  exact B.subInProof_17 _ _

theorem comapSubmoduleEqIso_2 (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    subInProof_140 B φ (S ⊓ S'.comap (toF t)) = subInProof_140 B φ S ⊓ B.iso κ (((B.iso κ').symm (subInProof_140 B φ S')).comap t) := by
  show B.grpOver (φ.app κ (S ⊓ S'.comap (toF t))) =
    B.grpOver (φ.app κ S) ⊓ B.iso κ (((B.iso κ').symm (B.grpOver (φ.app κ' S'))).comap t)
  rw [InfHomClass.map_inf, φ.app_comap]
  exact B.grpOverIdentity t _ _

theorem isoLeToF_2 (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (subInProof_140 B φ S)).map t) ≤ subInProof_140 B φ (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (B.grpOver (φ.app κ S))).map t) ≤ B.grpOver (φ.app κ' (S.map (toF t)))
  rw [φ.app_map]
  exact B.toLinearMapIdentity t _

end Comp

def _root_.ZeroFreeHalfPlane.Field.PairCondition.comp (B : PairCondition 𝔽 O M P 𝔓) (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) :
    PairCondition 𝔽 O M P 𝔓 :=
  { B with
    grpOver := subInProof_140 B φ
    hGrpOverIdentity := artinLSeriesEq_16 B φ hφ
    subInProof_17 := directSumSubmodulesIdentity_25 B φ
    grpOverIdentity := comapSubmoduleEqIso_2 B φ
    toLinearMapIdentity := isoLeToF_2 B φ }

variable (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem coneIdentity_80 (y : M.F) (hy : (Set.range y.step).Finite) :
    (B.comp φ hφ).surjectiveIffValuation.realizeFiltration y = B.surjectiveIffValuation.realizeFiltration (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y) := by
  have hs : (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y).step = φ.app Unit ∘ y.step :=
    funext fun a => FiniteMassSubmoduleSystem.coneEqApp _ _ y a
  have hy' : (Set.range (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y).step).Finite := by
    rw [hs, Set.range_comp]
    exact hy.image _
  have h1 := (B.comp φ hφ).surjectiveIffValuation.isLUB_realizeFiltration y hy
  have h2 := B.surjectiveIffValuation.isLUB_realizeFiltration _ hy'
  simp only [hs, Function.comp_apply] at h2
  exact L2Point.ext (Subtype.ext (h1.unique h2))

theorem coneIdentity_70 (y : M.F) :
    (B.comp φ hφ).surjectiveIffValuation.realizeFiltration y = B.surjectiveIffValuation.realizeFiltration (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y) := by
  have := Continuous.ext_on L2Filtration.dense_finiteRange (B.comp φ hφ).surjectiveIffValuation.continuous_realizeFiltration
    (B.surjectiveIffValuation.continuous_realizeFiltration.comp (ResidueGeometry.isometryCone_2 φ (fun A => hφ Unit A)).continuous)
    (fun y hy => coneIdentity_80 B φ hφ y hy)
  exact congrFun this y

theorem coneIdentity_86 (y : M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y.shiftByNegFirstMoment = (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y).shiftByNegFirstMoment := by
  apply L2Filtration.xEqY_3 dense_univ
  intro a _
  simp [L2Filtration.shiftByNegFirstMoment, ResidueGeometry.coneIdentity_5]

theorem coneIdentity_35 (y : M.F) : (B.comp φ hφ).surjectiveIffValuation.isUnitIffEval y = B.surjectiveIffValuation.isUnitIffEval (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y) := by
  show (B.comp φ hφ).surjectiveIffValuation.realizeFiltration y.shiftByNegFirstMoment = B.surjectiveIffValuation.realizeFiltration (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y).shiftByNegFirstMoment
  rw [coneIdentity_70, coneIdentity_86]

theorem coneIdentity_54 (y : M.F) (n : B.T.toLatticeSystem.X) :
    (B.comp φ hφ).surjectiveIffValuation.b y n = B.surjectiveIffValuation.b (FiniteMassSubmoduleSystem.mapFiltration φ (fun A => hφ Unit A) y) n := by
  simp only [GeometryPlace.b, coneIdentity_35, FiniteMassSubmoduleSystem.coneIdentity_2]
  rfl

end ArtinLSeries.PlaceApproximation
