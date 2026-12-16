module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

section Split

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem computableGtFixEq (θ : ℝ≥0) (ξ : FamImpl w Γ) (y : FamImpl w Δ) (A : MixedSampleSpace → Γ) (X : MixedSampleSpace → Δ)
    (h : IsUniformLocal (pairVariables A X)) :
    aevalEqRange w.A.toGaussianGeometry θ (ξ.Y A ⊞₂ y.Y X) =
      aevalEqRange w.A.toGaussianGeometry θ (ξ.Y A) ⊞₂ aevalEqRange w.A.toGaussianGeometry θ (y.Y X) := by
  have hA : IsUniformLocal A := h.computableGt
  have hXLeExp : IsUniformLocal X := h.snd
  have hb := distLeLamSubmodule hA h.pEqZero (ξ.fix A hA) (y.fix X hXLeExp) θ (matrixCondition_4 w.A.prod (ξ.mean A hA))
    (matrixCondition_4 w.A.prod (valueEqZero_662 θ ξ A hA))
  have hpr : polynomialIff (aevalEqRange w.A.toGaussianGeometry θ (y.Y X)) = 0 :=
    (matrixConditionIffPolynomialIff _).1 (matrixCondition_4 w.A.prod (valueEqZero_662 θ y X hXLeExp))
  rw [hpr, show radius (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb
  have h2 := le_antisymm hb (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem matrixConditionProdEq {Γ₂ Δ₂ : Type} [Fintype Γ₂] [Fintype Δ₂] (ξ : FamImpl w (Γ × Γ₂)) (y : FamImpl w (Δ × Δ₂))
    (A₁ : MixedSampleSpace → Γ) (A₂ : MixedSampleSpace → Γ₂) (X₁ : MixedSampleSpace → Δ) (X₂ : MixedSampleSpace → Δ₂)
    (h : IsUniformLocal (pairVariables (pairVariables A₁ A₂) (pairVariables X₁ X₂))) :
    projFixedByStabilizer (pairVariables A₁ X₁) (ξ.Y (pairVariables A₁ A₂) ⊞₂ y.Y (pairVariables X₁ X₂)) =
      projFixedByStabilizer A₁ (ξ.Y (pairVariables A₁ A₂)) ⊞₂ projFixedByStabilizer X₁ (y.Y (pairVariables X₁ X₂)) := by
  have hN := matrixCondition_4 w.A.prod (ξ.mean _ h.computableGt)
  have hN₀ := matrixCondition_4 w.A.prod (MatrixTranslateIsSymmPhaseCases.valueEqZero_100 A₁ (ξ.mean _ h.computableGt))
  have hd := distBound_55 h.pEqZero (Z := A₁) (Z' := X₁) (fun ω ω' e => congrArg Prod.fst e)
    (fun ω ω' e => congrArg Prod.fst e) (ξ.fix _ h.computableGt) (y.fix _ h.snd) hN hN₀
  have hpr : polynomialIff (projFixedByStabilizer X₁ (y.Y (pairVariables X₁ X₂))) = 0 :=
    (matrixConditionIffPolynomialIff _).1 (matrixCondition_4 w.A.prod (MatrixTranslateIsSymmPhaseCases.valueEqZero_100 X₁ (y.mean _ h.snd)))
  rw [hpr, show radius (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
  have h2 := le_antisymm hd (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem fixSubmoduleMatrixEq (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    aevalEqRange w.A.toGaussianGeometry 1 (y.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry X) = y.Y X := by
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hfy := y.fix X hX
  have hFMemIntermediateField : IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry X) := submoduleMatrix_3 hX.1
  have hu : IsFixedByStabilizer X (y.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry X) := (submoduleMatrixIsClosed X).1.box _ hfy _ hFMemIntermediateField
  rw [iocIdentity hB hu 1, ← FamElimInrDepNilData.Is.top (W := w.A.toGaussianGeometry) hB]
  have hopImpl : B.top w.A.toGaussianGeometry ⊞₂ B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry = 0 := FamElimInrDepNilData.topInProof B
  have hp : IdealIndRenameBindData (B.top w.A.toGaussianGeometry) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (y.Y X) :=
    LevelLift.topInProof_4 (LevelLift.subringInProof_29 hB hfy)
  have h1 := (IdealIndRenameBindData.addIdentity_25 hopImpl hp 0 1).2
  rw [zero_add, one_smul, one_smul, RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop] at h1
  rw [one_smul, h1]
  exact DependsOnIndATheory.projEqU (submoduleMatrixIsClosed X).1 (submoduleMatrixIsClosed X).2 hfy (fun v _ => le_rfl) (matrixEqPow _).ge

theorem distIdentity_93 {X : MixedSampleSpace → Γ} {W : MixedSampleSpace → Δ} (hX : Loc X) (hW : Loc W) (indepInProof_38 : Indep X W)
    {u u' p : w.A.M.F} (hu : IsFixedByStabilizer X u) (hu' : IsFixedByStabilizer X u') (hp : IsFixedByStabilizer W p) (hu0 : u.firstMoment = 0)
    (hValueEqZero_27 : u'.firstMoment = 0) (hp0 : p.firstMoment = 0) :
    dist (u ⊞₂ p) (u' ⊞₂ p) = dist u u' := by
  have hN := matrixCondition_4 w.A.prod hu0
  have hN' := matrixCondition_4 w.A.prod hValueEqZero_27
  have hNLeM : IsPolarToInvariants (u ⊞₂ u') := matrixCondition_4 w.A.prod (by rw [L2Filtration.addIdentity, hu0, hValueEqZero_27, add_zero])
  obtain ⟨hd, -, -⟩ := distIdentity_2 indepInProof_38 hN hN' hNLeM hu hu' hp hp
  rw [dist_self] at hd
  have h2 : dist (u ⊞₂ p) (u' ⊞₂ p) ^ 2 = dist u u' ^ 2 := by rw [hd]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end Split

private theorem valueEqZero_1466 {Θ : Type} [Fintype Θ] (θ : ℝ≥0) (X : MixedSampleSpace → Θ) (hX : IsUniformLocal X) :
    aevalEqRange w.A.toGaussianGeometry θ (0 : w.A.M.F) = 0 := by
  have hm : (aevalEqRange w.A.toGaussianGeometry θ (0 : w.A.M.F)).firstMoment = 0 := valueEqZero_662 θ (ArtinLSeries.FamilyOperations.aevalIff : FamImpl w Θ) X hX
  have hc : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hf : IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) (aevalEqRange w.A.toGaussianGeometry θ (0 : w.A.M.F)) :=
    submoduleMatrix_35 hc ((submoduleMatrixIsClosed _).1.zero) θ
  have h1 : projFixedByStabilizer (fun _ : MixedSampleSpace => ()) (aevalEqRange w.A.toGaussianGeometry θ (0 : w.A.M.F)) = aevalEqRange w.A.toGaussianGeometry θ 0 :=
    DependsOnIndATheory.projEqU (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 hf (fun v _ => le_rfl) (matrixEqPow _).ge
  rw [polynomialIffIdentity_2] at h1
  rw [← h1]
  exact (matrixConditionIffPolynomialIff _).1 (matrixCondition_4 w.A.prod hm)

private theorem indepGt_15 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {X : MixedSampleSpace → ∀ α, Γ α} (hX : IsUniformLocal X) {b : σ} {s : Finset σ} (hb : b ∉ s) :
    Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := MutuallyIndependent.pairwiseGtDisjoint ((iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX).2
  have h1 : DependsOn (moveVar g (fun ω => X ω b)) (I b : Set MixedAlphabetIndex) := hDepPos_3 b
  have h2 : DependsOn (moveVar g (fun ω (β : s) => X ω β)) ((s.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro ω ω' h
    funext β
    exact hDepPos_3 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indepInProof h1 h2 hdisj).locInProof g⁻¹
  rwa [← ExportDependsOnTheory.locIdentity_4, ← ExportDependsOnTheory.locIdentity_4, inv_mul_cancel] at hi

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

theorem univCardEqFam (θ : ℝ≥0) (F : ∀ α, FamImpl w (Γ α)) (X : MixedSampleSpace → ∀ α, Γ α) (hX : IsUniformLocal X) :
    (univCard θ (FamImpl.productSubmodules F)).Y X = (FamImpl.productSubmodules fun α => univCard θ (F α)).Y X := by
  classical
  show aevalEqRange w.A.toGaussianGeometry θ (FamImpl.spanUniv_5 F X) = FamImpl.spanUniv_5 (fun α => univCard θ (F α)) X
  unfold FamImpl.spanUniv_5
  set E : ∀ α, MixedSampleSpace → Γ α := fun α o => X o α with hE
  have hMulEqE := (iffCardSubmoduleIndep (E := E)).1 hX
  set x : σ → w.A.M.F := fun α => (F α).Y (E α) with hx
  set x' : σ → w.A.M.F := fun α => aevalEqRange w.A.toGaussianGeometry θ (x α) with hx'
  show aevalEqRange w.A.toGaussianGeometry θ (boxSum Finset.univ x) = boxSum Finset.univ x'
  have hN : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (E α) (x α) := fun α =>
    ⟨matrixCondition_4 w.A.prod ((F α).mean _ (hMulEqE.1 α)), (F α).fix _ (hMulEqE.1 α)⟩
  have hN' : ∀ α, IsPolarToInvariants (x' α) ∧ IsFixedByStabilizer (E α) (x' α) := fun α =>
    ⟨matrixCondition_4 w.A.prod (valueEqZero_662 θ (F α) _ (hMulEqE.1 α)), submoduleMatrix_150 θ (F α) _ (hMulEqE.1 α)⟩
  obtain ⟨K, hK, hExpBound_11, -⟩ := matrixConditionMembership hMulEqE.2 hN
  obtain ⟨K', hK', hHKInProof_5, hHKInProof_4⟩ := matrixConditionMembership hMulEqE.2 hN'
  have key : ∀ s : Finset σ, aevalEqRange w.A.toGaussianGeometry θ (boxSum s x) = boxSum s x' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [boxSum] using valueEqZero_1466 θ X hX
    | @insert b s hb ih =>
      rw [spanIdentity_4 hK hb (fun i _ => hExpBound_11 i), spanIdentity_4 hK' hb (fun i _ => hHKInProof_5 i)]
      have hind : Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := indepGt_15 hX hb
      have hfix : IsFixedByStabilizer (fun ω (β : s) => X ω β) (boxSum s x) := by
        intro g hg
        rw [spanIdentity_2]
        exact LevelLift.spanIdentity fun β hβ =>
          ((hN β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hb' := distLeLamSubmodule (hMulEqE.1 b) hind (hN b).2 hfix θ (hN b).1 (hN' b).1
      have hpr : polynomialIff (aevalEqRange w.A.toGaussianGeometry θ (boxSum s x)) = 0 := by
        rw [ih]
        exact (matrixConditionIffPolynomialIff _).1 (hHKInProof_4 _ ((IsDenseEqvTheory_2.smulBox hK').spanInProof fun i _ => hHKInProof_5 i))
      rw [hpr, show radius (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb'
      have h2 := le_antisymm hb' (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  exact key Finset.univ

def equivArrowProdEquivProdArrow : (∀ α, Γ α) × (∀ α, Φ α) ≃ ∀ α, Γ α × Φ α := (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem pushEqFam [∀ α, Nonempty (Φ α)] (F : ∀ α, FamImpl w (Γ α × Φ α)) (X : MixedSampleSpace → ∀ α, Γ α) (hX : IsUniformLocal X) :
    (push (comapSubmodule equivArrowProdEquivProdArrow (uniqueApplySymmApply equivArrowProdEquivProdArrow) (FamImpl.productSubmodules F))).Y X = (FamImpl.productSubmodules fun α => push (F α)).Y X := by
  classical
  obtain ⟨U, hU, hUX⟩ := isRatLeSqrt (∀ α, Φ α) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hUX.symm⟩
  have hV : IsUniformLocal fun ω α => (X ω α, U ω α) := comapGt (uniqueApplySymmApply equivArrowProdEquivProdArrow) (pairVariables X U) evalInProof_31
  have hByIdentity_11 := (iffCardSubmoduleIndep (E := fun α ω => (X ω α, U ω α))).1 hV
  rw [pushIdentity _ X U evalInProof_31]
  have hR : (FamImpl.productSubmodules fun α => push (F α)).Y X =
      boxSum Finset.univ fun α => projFixedByStabilizer (fun o => X o α) ((F α).Y fun o => (X o α, U o α)) := by
    show boxSum _ _ = _
    exact LevelLift.spanIdentity fun α _ => pushIdentity (F α) _ _ (hByIdentity_11.1 α)
  rw [hR]
  exact CoeBiUnionDisjointBiUnionRightTheory.spanIdentity_94 _ X U hV fun α => ⟨(F α).mean _ (hByIdentity_11.1 α), (F α).fix _ (hByIdentity_11.1 α)⟩

end Pi

end FamilyOperations

end ArtinLSeries
