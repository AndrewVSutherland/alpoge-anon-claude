module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem zModGt_71 (q q' : ℕ) [NeZero q] [NeZero q'] :
    SubmoduleCondition_3 fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × ZMod q' // v.1 + ((v.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, h⟩ := v
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem spanIdentity_167 {σ : Type} [Fintype σ] {Γ : σ → Type} {W : ∀ α, MixedSampleSpace → Γ α} (hW : MutuallyIndependent W)
    (hL : Loc fun ω α => W α ω) {u v : σ → w.A.M.F}
    (hu : ∀ α, IsFixedByStabilizer (W α) (u α) ∧ (u α).firstMoment = 0) (hvImpl : ∀ α, IsFixedByStabilizer (W α) (v α) ∧ (v α).firstMoment = 0) :
    boxSum Finset.univ u ⊞₂ boxSum Finset.univ v = boxSum Finset.univ fun α => u α ⊞₂ v α := by
  have hK : ∀ α, SmulBoxSpanDisjointUnionRightData {y : w.A.M.F | IsFixedByStabilizer (W α) y ∧ y.firstMoment = 0} := fun α =>
    { zero := ⟨(submoduleMatrixIsClosed (W α)).1.zero, L2Filtration.valueEqZero_6⟩
      smul := fun c x hx => ⟨(submoduleMatrixIsClosed (W α)).1.smul c x hx.1, by rw [L2Filtration.mulIdentity_2, hx.2, mul_zero]⟩
      box := fun x hx y hy => ⟨(submoduleMatrixIsClosed (W α)).1.box x hx.1 y hy.1, by rw [L2Filtration.addIdentity, hx.2, hy.2, add_zero]⟩ }
  have hI : Indep (fun ω α => W α ω) (fun _ : MixedSampleSpace => ()) := by
    refine ⟨hL, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    have h1 : (eventProbability fun ω => (fun α => W α ω) = c ∧ (fun _ : MixedSampleSpace => ()) ω = z) = eventProbability fun ω => (fun α => W α ω) = c :=
      ExportDependsOnTheory.propextSubmoduleEq (fun ω => by simp)
    have h2 : (eventProbability fun ω : MixedSampleSpace => (fun _ : MixedSampleSpace => ()) ω = z) = 1 :=
      ExportDependsOnTheory.oneIdentity_10 (fun ω => Subsingleton.elim _ _)
    rw [h1, h2, mul_one]
  have h := matrixConditionEqDist (W := w.A.toGaussianGeometry) (Z' := fun _ : MixedSampleSpace => ()) hW hI hK
    (fun α x hx => ⟨matrixCondition_2 hx.2, hx.1⟩) (x := u) (x' := v) hu hvImpl (y := 0) (y' := 0)
    ((submoduleMatrixIsClosed _).1.zero) ((submoduleMatrixIsClosed _).1.zero)
  exact h.2.2.2

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem famIdentity_20 {Γ Θ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Θ α)] (K : ∀ α, FamImpl w (Γ α))
    (φ : ∀ α, Γ α → Θ α) (ρ : ℝ≥0) (V : MixedSampleSpace → ∀ α, Γ α) (hV : IsUniformLocal V)
    (hφ : MutuallyIndependent fun α o => φ α (V o α)) :
    (FamImpl.productSubmodules fun α => distDistBound ρ (φ α) (K α)).Y V =
      (FamImpl.productSubmodules K).Y V ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (fun o α => φ α (V o α)) := by
  obtain ⟨hByIdentity_11, hFilterIdentity⟩ := (iffCardSubmoduleIndep (E := fun α o => V o α)).1 hV
  have hLocIdentity_65 : ∀ α, Loc fun o => φ α (V o α) := hφ.1
  rw [← ZeroFreeHalfPlane.spanIdentity_11 w.A hφ hLocIdentity_65, ResidueGeometry.spanIdentity_3]
  show boxSum Finset.univ (fun α => (K α).Y (fun o => V o α) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ α (V o α)) = _
  rw [← spanIdentity_167 (W := fun α o => V o α) hFilterIdentity hV.1]
  · rfl
  · exact fun α => ⟨(K α).fix _ (hByIdentity_11 α), (K α).mean _ (hByIdentity_11 α)⟩
  · intro α
    refine ⟨(submoduleMatrixIsClosed _).1.smul ρ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hLocIdentity_65 α)) (ExportDependsOnTheory.dependsOnGt _ _)), ?_⟩
    rw [L2Filtration.mulIdentity_2, valueEqZero_63 _ (hLocIdentity_65 α), mul_zero]

end Pi

section Split

def famZMod_27 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : FamImpl w (ZMod q)) : FamImpl w (ZMod q × ZMod q') :=
  distDistBound θ Prod.snd (comapSubmodule (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (zModGt_71 q q') F)

def monomialSplitting {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : FamImpl w (ZMod q)) : FamImpl w (ZMod q × ZMod q') :=
  univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_27 (q' := q') θ F)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem univCardFamZMod (θ : ℝ≥0) {F G : ∀ α, FamImpl w (ZMod (q α))} {H : ∀ α, FamImpl w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : MixedSampleSpace → ZMod (q α)) (X' : MixedSampleSpace → ZMod (q' α)), IsUniformLocal (fun o => (Z o, X' o)) →
      dist (aevalEqRange w.A.toGaussianGeometry θ (aevalEqRange w.A.toGaussianGeometry 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂
          (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') ⊞₂
          θ • entropyFiltration w.A.toGaussianGeometry Z)) ((G α).Y Z ⊞₂ (H α).Y X') ≤ e α) :
    CondSuccCondition (univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' (FamImpl.productSubmodules F)))))
      (FamImpl.box (FamImpl.productSubmodules G) (FamImpl.productSubmodules H)) (√(∑ α, e α ^ 2)) := by
  have hN : CondSuccCondition (FamImpl.productSubmodules fun α => monomialSplitting (q' := q' α) θ (F α)) (FamImpl.productSubmodules fun α => FamImpl.box (G α) (H α))
      (√(∑ α, e α ^ 2)) :=
    CondSuccCondition.productSubmodules fun α U hU => h α (fun o => (U o).1) (fun o => (U o).2) hU
  intro V hV
  have hWt : IsUniformLocal fun o => equivArrowProdEquivProdArrow (V o) := comapGt (FamilyOperations.uniqueApplySymmApply equivArrowProdEquivProdArrow) V hV
  obtain ⟨hEvalIdentity_5, coeffReverse⟩ := (iffCardSubmoduleIndep (E := fun α o => equivArrowProdEquivProdArrow (V o) α)).1 hWt
  have hZImpl : IsUniformLocal fun o => (V o).1 := comapGt FamilyOperations.toFunInvFunMap_2 V hV
  have hX : IsUniformLocal fun o => (V o).2 := comapGt FamilyOperations.toFunInvFunMap V hV
  obtain ⟨hValLt, hAlgebraicIndependentGt⟩ := (iffCardSubmoduleIndep (E := fun α o => (V o).1 α)).1 hZImpl
  obtain ⟨hHyx_2, singleInProof_50⟩ := (iffCardSubmoduleIndep (E := fun α o => (V o).2 α)).1 hX
  have k2Impl : (FamImpl.box (FamImpl.productSubmodules G) (FamImpl.productSubmodules H)).Y V =
      (FamImpl.productSubmodules fun α => FamImpl.box (G α) (H α)).Y (fun o => equivArrowProdEquivProdArrow (V o)) := by
    show boxSum Finset.univ (fun α => (G α).Y fun o => (V o).1 α) ⊞₂
      boxSum Finset.univ (fun α => (H α).Y fun o => (V o).2 α) = _
    rw [spanIdentity_167 (W := fun α o => equivArrowProdEquivProdArrow (V o) α) coeffReverse hWt.1]
    · rfl
    · exact fun α => ⟨IsFixedByStabilizer.mono ((G α).fix _ (hValLt α))
        (ExportDependsOnTheory.dependsOnGt (fun o => equivArrowProdEquivProdArrow (V o) α) Prod.fst), (G α).mean _ (hValLt α)⟩
    · exact fun α => ⟨IsFixedByStabilizer.mono ((H α).fix _ (hHyx_2 α))
        (ExportDependsOnTheory.dependsOnGt (fun o => equivArrowProdEquivProdArrow (V o) α) Prod.snd), (H α).mean _ (hHyx_2 α)⟩
  have k1Impl : (univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' (FamImpl.productSubmodules F))))).Y V =
      (FamImpl.productSubmodules fun α => monomialSplitting (q' := q' α) θ (F α)).Y (fun o => equivArrowProdEquivProdArrow (V o)) := by
    rw [show (FamImpl.productSubmodules fun α => monomialSplitting (q' := q' α) θ (F α)) =
      FamImpl.productSubmodules fun α => univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_27 (q' := q' α) θ (F α)))) from rfl,
      ← univCardEqFam θ _ _ hWt]
    show aevalEqRange w.A.toGaussianGeometry θ _ = aevalEqRange w.A.toGaussianGeometry θ _
    congr 1
    rw [famIdentity_20 _ (fun α => Prod.fst) θ _ hWt hAlgebraicIndependentGt]
    show (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' (FamImpl.productSubmodules F))).Y V ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) = _
    congr 1
    rw [show (FamImpl.productSubmodules fun α => toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_27 (q' := q' α) θ (F α))) =
      FamImpl.productSubmodules fun α => univCard 2 (distDistBound 2 Prod.snd (distDistBound 2 Prod.fst (famZMod_27 (q' := q' α) θ (F α)))) from rfl,
      ← univCardEqFam 2 _ _ hWt]
    show aevalEqRange w.A.toGaussianGeometry 2 _ = aevalEqRange w.A.toGaussianGeometry 2 _
    congr 1
    rw [famIdentity_20 _ (fun α => Prod.snd) 2 _ hWt singleInProof_50, famIdentity_20 _ (fun α => Prod.fst) 2 _ hWt hAlgebraicIndependentGt,
      show (FamImpl.productSubmodules fun α => famZMod_27 (q' := q' α) θ (F α)) = FamImpl.productSubmodules fun α => distDistBound θ Prod.snd
        (comapSubmodule (fun v : ZMod (q α) × ZMod (q' α) => v.1 + ((v.2.val : ℕ) : ZMod (q α)))
          (zModGt_71 (q α) (q' α)) (F α)) from rfl,
      famIdentity_20 _ (fun α => Prod.snd) θ _ hWt singleInProof_50]
    rfl
  rw [k1Impl, k2Impl]
  exact hN _ hWt

end Split

end ArtinLSeries.MeanFixTheory
