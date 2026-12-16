module

public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.ProductApproximation.FamZMod3
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HindepSubtypeUnivEquivTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace DvdDivOfMulDvdHindepTheory

theorem equivIdentity_44 {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((Equiv.cast (congrArg ZMod h)).symm x).val = x.val := by
  subst h; rfl

end DvdDivOfMulDvdHindepTheory

theorem mvPolynomialGt_23 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {P : σ → MatrixInProof}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η P α))
    (ζ' : ∀ α, α ∈ (Finset.univ : Finset σ) → NeZeroFamZModCellData w sc (q' α) (ofApply h η P α))
    (hζ : ∀ α (hα : α ∈ (Finset.univ : Finset σ)), ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ' α hα))
    (Y : FamImpl w (∀ k : σ × Fin N, ZMod (isClosedLe N Finset.univ q q' k))) {R D o d ε' : ℝ}
    (hY : ∀ Z : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (isClosedLe N Finset.univ q q' k), IsUniformLocal Z →
      dist (Y.Y Z)
          (((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toFamImpl)
            (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toFamImpl)).comapSubmodule
            (zModCarrier_2 N Finset.univ q q') (bijectiveGt_2 N Finset.univ q q')).Y Z) ≤ d ∧
        w.IsHomogeneousSubalgebraCondition (Y.Y Z) R D o)
    (hd : d ≤ ε' * Real.sqrt (Fintype.card (σ × Fin N))) :
    Nonempty (mvPolynomialInProof_2 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => q' p.1) D R o ε') := by
  have hbq : ∀ k : σ × Fin N, isClosedLe N Finset.univ q q' k = q' k.1 := fun k => if_pos (Finset.mem_univ _)
  let e : (∀ k : σ × Fin N, ZMod (isClosedLe N Finset.univ q q' k)) ≃ (∀ k : σ × Fin N, ZMod (q' k.1)) :=
    Equiv.piCongrRight fun k => Equiv.cast (congrArg ZMod (hbq k))
  have hu : ∀ X : MixedSampleSpace → (∀ k : σ × Fin N, ZMod (q' k.1)), IsUniformLocal X → IsUniformLocal fun o => e.symm (X o) :=
    fun X hX => ExportDependsOnTheory.submoduleIndep hX e.symm
  refine ⟨⟨fun p => ζ' p.1 (Finset.mem_univ p.1), fun p => hζ p.1 (Finset.mem_univ p.1), Y.comapSubmodule e.symm hu,
    fun X hX => (hY _ (hu X hX)).2, fun X hX => ?_⟩⟩
  set subringInProof_16 : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (isClosedLe N Finset.univ q q' k) := fun o => e.symm (X o) with insertOnePoint
  have h1 := (hY subringInProof_16 (hu X hX)).1
  set Z₂ := fun o => (zModCarrier_2 N Finset.univ q q' (subringInProof_16 o)).1 with hZNotMemLattice
  set Z₃ := fun o => (zModCarrier_2 N Finset.univ q q' (subringInProof_16 o)).2 with hDerivativeIdentity_11
  have hZImpl : IsUniformLocal (pairVariables Z₂ Z₃) := bijectiveGt_2 N Finset.univ q q' subringInProof_16 (hu X hX)
  obtain ⟨hIndepIff_53, -, -⟩ := indepIff.1 hZImpl
  have weierstrassCurve_31 : ∀ o (k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)}), Z₂ o k = X o k.1 := by
    intro o k
    show (((e.symm (X o)) k.1).val : ZMod (q' k.1.1)) = X o k.1
    rw [show ((e.symm (X o)) k.1).val = (X o k.1).val from
      DvdDivOfMulDvdHindepTheory.equivIdentity_44 (hbq k.1) (X o k.1), ZMod.natCast_zmod_val]
  have hempty : IsEmpty {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  have h0 : (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toFamImpl).Y Z₃ = 0 := by
    change boxSum Finset.univ _ = 0
    exact ArithmeticProofFramework.ResidueGeometry.spanEqZero_3 fun i _ => (IsEmpty.false i).elim
  obtain ⟨hcoord, hindep⟩ := iffCardSubmoduleIndep.1 hIndepIff_53
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hindep (x := fun k => (ζ' k.1.1 k.2).toFamImpl.Y fun o => Z₂ o k)
    fun k => ⟨matrixCondition_4 w.A.prod ((ζ' k.1.1 k.2).toFamImpl.mean _ (hcoord k)), (ζ' k.1.1 k.2).toFamImpl.fix _ (hcoord k)⟩
  have hpi : (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toFamImpl).Y Z₂ =
      (FamImpl.productSubmodules fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toFamImpl).Y X := by
    change boxSum Finset.univ _ = boxSum Finset.univ _
    rw [← Finset.map_univ_equiv (Equiv.subtypeUnivEquiv (fun k : σ × Fin N => Finset.mem_univ k.1)).symm,
      IndepIsDenseTheory.spanIdentity_7 spanInProof_19 _ fun k _ => hmem _]
    refine spanIdentity fun k _ => ?_
    simp only [weierstrassCurve_31]
    rfl
  have hkeyImpl : ((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toFamImpl)
      (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toFamImpl)).comapSubmodule
      (zModCarrier_2 N Finset.univ q q') (bijectiveGt_2 N Finset.univ q q')).Y subringInProof_16 =
      (FamImpl.productSubmodules fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toFamImpl).Y X := by
    change (FamImpl.productSubmodules _).Y Z₂ ⊞₂ (FamImpl.productSubmodules _).Y Z₃ = _
    rw [h0, boxEqTop, hpi]
  rw [hkeyImpl] at h1
  exact le_trans h1 hd

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HindepSubtypeUnivEquivTheory
