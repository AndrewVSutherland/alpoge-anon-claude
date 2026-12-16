module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.OfNatNeZeroOfNatTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem actGt_2 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, FamImpl w (Γ α)} {G : ∀ α, FamImpl w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (FamImpl.productSubmodules F) (FamImpl.productSubmodules G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  refine ⟨fun d => ?_, fun A X modInProof => ?_⟩
  · have hb : ∀ α, Function.Bijective fun a => act α a (d α) := fun α => (h α).1 (d α)
    refine ⟨fun a a' he => funext fun α => (hb α).1 (congrFun he α), fun c => ?_⟩
    choose a ha using fun α => (hb α).2 (c α)
    exact ⟨a, funext ha⟩
  ·
    set Z : ∀ α, MixedSampleSpace → Γ α × Δ α := fun α o => (A o α, X o α) with spaceInProof_38
    let e : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ ∀ α, Γ α × Δ α :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hZu : IsUniformLocal fun o α => Z α o :=
      FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply e) _ modInProof
    obtain ⟨hZImpl, overIndep_2⟩ := iffCardSubmoduleIndep.1 hZu
    have hA : ∀ α, IsUniformLocal fun o => A o α := fun α =>
      FamilyOperations.comapGt (FamilyOperations.toFunInvFunMap_2 (Γ := Γ α) (Φ := Δ α)) _ (hZImpl α)
    have hX : ∀ α, IsUniformLocal fun o => X o α := fun α =>
      FamilyOperations.comapGt (FamilyOperations.toFunInvFunMap (Φ := Γ α) (Γ := Δ α)) _ (hZImpl α)
    have hM : ∀ α, IsUniformLocal fun o => act α (A o α) (X o α) := by
      intro α
      have hg : Function.Bijective fun p : Γ α × Δ α => (act α p.1 p.2, p.2) := by
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, rfl⟩ := he
          simp only [Prod.mk.injEq, and_true]
          exact ((h α).1 b).1 h1
        · rintro ⟨c, b⟩
          obtain ⟨a, ha⟩ := ((h α).1 b).2 c
          exact ⟨(a, b), by simp only at ha ⊢; rw [ha]⟩
      have hp : IsUniformLocal fun o => (act α (A o α) (X o α), X o α) :=
        FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ hg)) _ (hZImpl α)
      exact FamilyOperations.comapGt (FamilyOperations.toFunInvFunMap_2 (Γ := Γ α) (Φ := Δ α)) _ hp
    have hAct_2 : ∀ α, IsDeterminedBy (fun o => A o α) (Z α) := fun α ω ω' he => congrArg Prod.fst he
    have hAlgebraMapIdentity_68 : ∀ α, IsDeterminedBy (fun o => X o α) (Z α) := fun α ω ω' he => congrArg Prod.snd he
    have hActIdentity_8 : ∀ α, IsDeterminedBy (fun o => act α (A o α) (X o α)) (Z α) := fun α ω ω' he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [spaceInProof_38] at h1 h2
      simp only [h1, h2]
    have hu : ∀ α, (F α).Y (fun o => A o α) ∈ submoduleMatrix_14 w.A (Z α) := fun α =>
      ⟨ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 (hAct_2 α) ((F α).fix _ (hA α)), (F α).mean _ (hA α)⟩
    have hvImpl : ∀ α, (G α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (Z α) := fun α =>
      ⟨ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 (hAlgebraMapIdentity_68 α) ((G α).fix _ (hX α)), (G α).mean _ (hX α)⟩
    have hu' : ∀ α, (F α).Y (fun o => act α (A o α) (X o α)) ∈ submoduleMatrix_14 w.A (Z α) := fun α =>
      ⟨ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 (hActIdentity_8 α) ((F α).fix _ (hM α)), (F α).mean _ (hM α)⟩
    have hN : ∀ α, ∀ y ∈ submoduleMatrix_14 w.A (Z α), IsPolarToInvariants y ∧ IsFixedByStabilizer (Z α) y := fun α y hy =>
      ⟨matrixCondition_2 hy.2, hy.1⟩
    have hI : Indep (fun ω α => Z α ω) (fun _ : MixedSampleSpace => ()) := AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules overIndep_2.1)
    have hC : ∀ α, SmulBoxSpanDisjointUnionRightData (submoduleMatrix_14 w.A (Z α)) := fun α => submoduleMatrix_19 w.A (Z α)
    have hr1 := (matrixConditionEqDist (W := w.A.toGaussianGeometry) overIndep_2 hI hC hN hu hvImpl (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _)
      (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _)).2.2.2
    have hr2Impl := (matrixConditionEqDist (W := w.A.toGaussianGeometry) overIndep_2 hI hC hN hu' hvImpl (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _)
      (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _)).2.2.2
    have hd := (matrixConditionEqDist (W := w.A.toGaussianGeometry) overIndep_2 hI hC hN
      (x := fun α => (F α).Y (fun o => A o α) ⊞₂ (G α).Y (fun o => X o α))
      (x' := fun α => (F α).Y (fun o => act α (A o α) (X o α)) ⊞₂ (G α).Y (fun o => X o α))
      (fun α => (hC α).box _ (hu α) _ (hvImpl α)) (fun α => (hC α).box _ (hu' α) _ (hvImpl α))
      (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _) (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _)).2.1
    simp only [boxEqTop, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hd
    show dist ((boxSum Finset.univ fun α => (F α).Y fun o => A o α) ⊞₂
        (boxSum Finset.univ fun α => (G α).Y fun o => X o α))
      ((boxSum Finset.univ fun α => (F α).Y fun o => act α (A o α) (X o α)) ⊞₂
        (boxSum Finset.univ fun α => (G α).Y fun o => X o α)) ≤ Real.sqrt (∑ α, δ α ^ 2)
    rw [hr1, hr2Impl]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hd]
    refine Finset.sum_le_sum fun (α : σ) _ => ?_
    have h1 := (h α).2 (fun o => A o α) (fun o => X o α) (hZImpl α)
    exact pow_le_pow_left₀ dist_nonneg h1 2

end ArtinLSeries.FamilyOperations.OfNatNeZeroOfNatTheory
