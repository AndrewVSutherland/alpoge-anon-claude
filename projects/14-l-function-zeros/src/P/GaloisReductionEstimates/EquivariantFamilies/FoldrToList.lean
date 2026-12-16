module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity2
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
import P.GaloisPrimeEstimates.ScaleParameters.Mono
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def boxInProof_5 (q : Φ × Fin (r + 1) → ℕ) :
    (∀ α : Φ × Fin (r + 1), ZMod (q α)) ≃ ∀ φ : Φ, ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)) where
  toFun A φ β := A (φ, β.2)
  invFun B α := B α.1 ((), α.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace ArrowProdEquivProdArrowHrowsTheory

theorem foldrMemSubmoduleMatrix {Γ ι : Type} (Z : MixedSampleSpace → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ submoduleMatrix_14 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ submoduleMatrix_14 w.A Z := by
  induction l with
  | nil => exact (submoduleMatrix_19 w.A Z).zero
  | cons i l ih => exact (submoduleMatrix_19 w.A Z).box _ (hu i) _ ih

theorem spanIdentity_90 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ submoduleMatrix_14 w.A (Z k)) :
    boxSum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => boxSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, RadialMetricAction.boxEqTop]
  | cons i l ih =>
    show boxSum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      boxSum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => boxSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((distIdentity_18 w.A hZImpl (fun k => hu k i)
      fun k => foldrMemSubmoduleMatrix (Z k) l (u k) fun j => hu k j).2).symm

theorem spanIdentity_138 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z)
    (s : Finset ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ submoduleMatrix_14 w.A (Z k)) :
    boxSum Finset.univ (fun k => boxSum s (u k)) = boxSum s fun i => boxSum Finset.univ fun k => u k i :=
  spanIdentity_90 hZImpl s.toList u hu

theorem spanIdentity_3 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • boxSum s x = boxSum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [RadialMetricAction.boxIdentity, ih]

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem zModGt_75 (v : SpecAlgebraicClosureCarrier) :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_23 a.2 (polynomialIdentityGt_2 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zMod_23 a.2 (polynomialIdentityGt_2 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((polynomialIdentityGt_2 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [zMod_23]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zMod_23] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem zModMemSubmoduleMatrix (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α)))
    (X : MixedSampleSpace → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : IsUniformLocal X) :
    Y.Y (fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1))) ∈ submoduleMatrix_14 w.A X ∧
      (∀ i, (entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) ∈ submoduleMatrix_14 w.A X) ∧
      ρ₀ • entropyFiltration w.A.toGaussianGeometry (fun o => (X o).2) ∈ submoduleMatrix_14 w.A X := by
  have hu : IsUniformLocal fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1)) := hX.comp (zModGt_75 v)
  have hL : ∀ i, Loc fun o => zMod_37 i (X o).2 := fun i => hX.1.comp fun x => zMod_37 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  refine ⟨⟨(Y.fix _ hu).mono fun ω ω' h => by simp only [h], Y.mean _ hu⟩,
    fun i => ⟨(submoduleMatrix_3 (hL i)).mono fun ω ω' h => by simp only [h], (matrixCondition (hL i)).eNNRealLeBall⟩, ?_⟩
  refine ⟨ENNRealIsDenseTheory.submoduleMatrix_7 ((submoduleMatrix_3 hL2).mono fun ω ω' h => by simp only [h]) ρ₀, ?_⟩
  rw [L2Filtration.mulIdentity_2, (matrixCondition hL2).eNNRealLeBall, mul_zero]

end ArrowProdEquivProdArrowHrowsTheory

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem evalIdentityGt (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : ∀ φ : Φ, FamImpl w (∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))) :
    CondSuccCondition (evalIdentity_2 q' v ρ₀ (comapSubmodule (boxInProof_5 q) (FamilyOperations.uniqueApplySymmApply (boxInProof_5 q)) (FamImpl.productSubmodules Y)))
      (comapSubmodule (boxInProof_5 q') (FamilyOperations.uniqueApplySymmApply (boxInProof_5 q'))
        (FamImpl.productSubmodules fun φ => evalIdentity_2 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨U, hU, hUX⟩ := isRatLeSqrt (∀ α : Φ × Fin (r + 1), ZMod (q α)) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hUX.symm⟩
  have hV : IsUniformLocal fun o (φ : Φ) => (boxInProof_5 q' (X o) φ, boxInProof_5 q (U o) φ) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply ((Equiv.prodCongr (boxInProof_5 q') (boxInProof_5 q)).trans
      (Equiv.arrowProdEquivProdArrow Φ (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q' (φ, β.2)))
        (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))).symm)) (pairVariables X U) evalInProof_31
  obtain ⟨hByIdentity_11, ratFunc_84⟩ := (iffCardSubmoduleIndep (E := fun φ o => (boxInProof_5 q' (X o) φ, boxInProof_5 q (U o) φ))).1 hV
  have hmem := fun φ => ArrowProdEquivProdArrowHrowsTheory.zModMemSubmoduleMatrix v ρ₀ (Y φ) _ (hByIdentity_11 φ)
  have hL : (evalIdentity_2 q' v ρ₀ (comapSubmodule (boxInProof_5 q) (FamilyOperations.uniqueApplySymmApply (boxInProof_5 q)) (FamImpl.productSubmodules Y))).Y X =
      projFixedByStabilizer X (zModLift v ρ₀ (comapSubmodule (boxInProof_5 q) (FamilyOperations.uniqueApplySymmApply (boxInProof_5 q)) (FamImpl.productSubmodules Y)) (pairVariables X U)) :=
    pushIdentity _ X U evalInProof_31
  have hR : (comapSubmodule (boxInProof_5 q') (FamilyOperations.uniqueApplySymmApply (boxInProof_5 q'))
        (FamImpl.productSubmodules fun φ => evalIdentity_2 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))).Y X =
      boxSum Finset.univ fun φ => projFixedByStabilizer (fun o => boxInProof_5 q' (X o) φ)
        (zModLift v ρ₀ (Y φ) (pairVariables (fun o => boxInProof_5 q' (X o) φ) (fun o => boxInProof_5 q (U o) φ))) := by
    show boxSum _ _ = _
    exact spanIdentity fun φ _ => pushIdentity _ _ _ (hByIdentity_11 φ)
  rw [hL, hR, ← CoeBiUnionDisjointBiUnionRightTheory.spanIdentity_94
    (fun φ => zModLift v ρ₀ (Y φ) (pairVariables (fun o => boxInProof_5 q' (X o) φ) (fun o => boxInProof_5 q (U o) φ)))
    (fun o φ => boxInProof_5 q' (X o) φ) (fun o φ => boxInProof_5 q (U o) φ) hV
    (fun φ => ⟨valueEqZero_465 v ρ₀ (Y φ) _ (hByIdentity_11 φ), submoduleMatrix_96 v ρ₀ (Y φ) _ (hByIdentity_11 φ)⟩)]
  have hF1Impl : IsDeterminedBy X (fun o (φ : Φ) => boxInProof_5 q' (X o) φ) := fun ω ω' h => (boxInProof_5 q').injective h
  have hMap_2 : IsDeterminedBy (fun o (φ : Φ) => boxInProof_5 q' (X o) φ) X := fun ω ω' h => by simp only [h]
  rw [projMonoEq hF1Impl hMap_2]
  congr 1
  have hb : ∀ φ, (boxSum (Finset.range r) fun i =>
      entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (boxInProof_5 q (U o) φ)) ∈
        submoduleMatrix_14 w.A (fun o => (boxInProof_5 q' (X o) φ, boxInProof_5 q (U o) φ)) := fun φ =>
    ArrowProdEquivProdArrowHrowsTheory.foldrMemSubmoduleMatrix _ _ _ (hmem φ).2.1
  have hbc : ∀ φ, ((boxSum (Finset.range r) fun i =>
      entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (boxInProof_5 q (U o) φ)) ⊞₂
        ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => boxInProof_5 q (U o) φ) ∈
        submoduleMatrix_14 w.A (fun o => (boxInProof_5 q' (X o) φ, boxInProof_5 q (U o) φ)) := fun φ =>
    (submoduleMatrix_19 w.A _).box _ (hb φ) _ (hmem φ).2.2
  have hrows : ∀ i, (entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U o)) =
      boxSum Finset.univ fun φ => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (boxInProof_5 q (U o) φ) := by
    intro i
    have hI : MutuallyIndependent fun (φ : Φ) o => zMod_37 i (boxInProof_5 q (U o) φ) :=
      locLocGt ratFunc_84 fun φ z => zMod_37 i z.2
    have hIcoMembership_2 : ∀ φ : Φ, Loc fun o => zMod_37 i (boxInProof_5 q (U o) φ) := fun φ =>
      (hByIdentity_11 φ).1.comp fun z => zMod_37 i z.2
    have h1 : IsDeterminedBy (fun ω (φ : Φ) => zMod_37 i (boxInProof_5 q (U ω) φ)) (fun o => zMod_37 i (U o)) :=
      fun ω ω' h => by
        funext φ p
        exact congrFun h (φ, p.2)
    have h2 : IsDeterminedBy (fun o => zMod_37 i (U o)) (fun ω (φ : Φ) => zMod_37 i (boxInProof_5 q (U ω) φ)) :=
      fun ω ω' h => by
        funext p
        exact congrFun (congrFun h p.1) ((), p.2)
    exact ((spanIdentity_11 w.A hI hIcoMembership_2).trans (leAntisymmSetoidBoundEq h1 h2)).symm
  have hU' : entropyFiltration w.A.toGaussianGeometry U =
      boxSum Finset.univ fun φ => entropyFiltration w.A.toGaussianGeometry fun o => boxInProof_5 q (U o) φ := by
    have hI : MutuallyIndependent fun (φ : Φ) o => boxInProof_5 q (U o) φ := locLocGt ratFunc_84 fun φ z => z.2
    have hIcoMembership_2 : ∀ φ : Φ, Loc fun o => boxInProof_5 q (U o) φ := fun φ => (hByIdentity_11 φ).1.comp Prod.snd
    have h1 : IsDeterminedBy (fun ω (φ : Φ) => boxInProof_5 q (U ω) φ) U := fun ω ω' h => by simp only [h]
    have h2 : IsDeterminedBy U (fun ω (φ : Φ) => boxInProof_5 q (U ω) φ) := fun ω ω' h => (boxInProof_5 q).injective h
    exact ((spanIdentity_11 w.A hI hIcoMembership_2).trans (leAntisymmSetoidBoundEq h1 h2)).symm
  calc zModLift v ρ₀ (comapSubmodule (boxInProof_5 q) (FamilyOperations.uniqueApplySymmApply (boxInProof_5 q)) (FamImpl.productSubmodules Y)) (pairVariables X U)
      = boxSum Finset.univ (fun φ => (Y φ).Y fun o =>
            zMod_23 (boxInProof_5 q (U o) φ) (polynomialIdentityGt_2 v (lift (boxInProof_5 q' (X o) φ)))) ⊞₂
          (boxSum (Finset.range r) (fun i => boxSum Finset.univ fun φ =>
              entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (boxInProof_5 q (U o) φ)) ⊞₂
            ρ₀ • boxSum Finset.univ fun φ => entropyFiltration w.A.toGaussianGeometry fun o => boxInProof_5 q (U o) φ) := by
        show _ ⊞₂ (boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U o)) ⊞₂
          ρ₀ • entropyFiltration w.A.toGaussianGeometry U) = _
        rw [hU', spanIdentity fun i _ => hrows i]
        rfl
    _ = boxSum Finset.univ (fun φ => (Y φ).Y fun o =>
            zMod_23 (boxInProof_5 q (U o) φ) (polynomialIdentityGt_2 v (lift (boxInProof_5 q' (X o) φ)))) ⊞₂
          (boxSum Finset.univ (fun φ => boxSum (Finset.range r) fun i =>
              entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (boxInProof_5 q (U o) φ)) ⊞₂
            boxSum Finset.univ fun φ => ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => boxInProof_5 q (U o) φ) := by
        rw [ArrowProdEquivProdArrowHrowsTheory.spanIdentity_138 ratFunc_84 (Finset.range r)
          (fun φ i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (boxInProof_5 q (U o) φ)) fun φ i => (hmem φ).2.1 i,
          ArrowProdEquivProdArrowHrowsTheory.spanIdentity_3]
    _ = boxSum Finset.univ fun φ => (Y φ).Y (fun o =>
            zMod_23 (boxInProof_5 q (U o) φ) (polynomialIdentityGt_2 v (lift (boxInProof_5 q' (X o) φ)))) ⊞₂
          ((boxSum (Finset.range r) fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (boxInProof_5 q (U o) φ)) ⊞₂
            ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => boxInProof_5 q (U o) φ) := by
        rw [(distIdentity_18 w.A ratFunc_84 hb fun φ => (hmem φ).2.2).2]
        exact (distIdentity_18 w.A ratFunc_84 (fun φ => (hmem φ).1) hbc).2
    _ = boxSum Finset.univ fun φ =>
          zModLift v ρ₀ (Y φ) (pairVariables (fun o => boxInProof_5 q' (X o) φ) (fun o => boxInProof_5 q (U o) φ)) := rfl

end ArtinLSeries.ShiftedCoefficientFamilies
