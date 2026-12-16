module
public import P.ResidueBoxFamilies.CoefficientNets.Matrix
import P.ResidueBoxFamilies.UniformVariables.ActGt
import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.SqrtMulMulNegOfNegOfPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private def matrixInProof_858 (G : Type) (κ m : ℕ) : G × matrixInProof_2 κ m ≃ ArtinLSeriesCarrier_2 G κ m where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun α := (α.1.1, (α.1.2, α.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def zModMatrix_11 (G : Type) (κ m N₁ : ℕ) : (ArtinLSeriesCarrier_2 G κ m → ZMod N₁) ≃ (G → matrixInProof_2 κ m → ZMod N₁) where
  toFun D g β := D ((g, β.1), β.2)
  invFun F α := F α.1.1 (α.1.2, α.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem famIdentity_25 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {G Γ : Type} [Fintype G] [DecidableEq G] [Fintype Γ] (lam : ℝ≥0)
    (u : FamImpl w Γ) (A : MixedSampleSpace → G → Γ) (hA : IsUniformLocal A) :
    (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound lam id u).Y A =
      (FamilyOperations.add (FamImpl.filterLocal lam) (FamImpl.productSubmodules fun _ : G => u)).Y A := by
  set Z : G → MixedSampleSpace → Γ := fun g o => A o g with spaceInProof_38
  obtain ⟨hZImpl, overIndep_2⟩ := iffCardSubmoduleIndep.1 (show IsUniformLocal fun o g => Z g o from hA)
  have hI : Indep (fun ω g => Z g ω) (fun _ : MixedSampleSpace => ()) := AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules overIndep_2.1)
  have hC : ∀ g, SmulBoxSpanDisjointUnionRightData (submoduleMatrix_14 w.A (Z g)) := fun g => submoduleMatrix_19 w.A (Z g)
  have hN : ∀ g, ∀ y ∈ submoduleMatrix_14 w.A (Z g), IsPolarToInvariants y ∧ IsFixedByStabilizer (Z g) y := fun g y hy => ⟨matrixCondition_2 hy.2, hy.1⟩
  have hu : ∀ g, u.Y (Z g) ∈ submoduleMatrix_14 w.A (Z g) := fun g => ⟨u.fix _ (hZImpl g), u.mean _ (hZImpl g)⟩
  have hp : ∀ g, (FamImpl.filterLocal (w := w) lam).Y (Z g) ∈ submoduleMatrix_14 w.A (Z g) := fun g =>
    ⟨(FamImpl.filterLocal lam).fix _ (hZImpl g), (FamImpl.filterLocal lam).mean _ (hZImpl g)⟩
  have hr := (matrixConditionEqDist (W := w.A.toGaussianGeometry) overIndep_2 hI hC hN hu hp (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _)
    (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 (w := w) _)).2.2.2
  have hF : boxSum Finset.univ (fun g => lam • entropyFiltration w.A.toGaussianGeometry (Z g)) =
      lam • entropyFiltration w.A.toGaussianGeometry (fun ω g => Z g ω) := by
    rw [← yIdentity w.A.toGaussianGeometry overIndep_2 overIndep_2.1, ZeroFreeHalfPlane.normLeBoundedContinuousFunction, ZeroFreeHalfPlane.spanIdentity_3]
    simp only [Pi.one_apply, one_smul]
  show (boxSum Finset.univ fun g => u.Y (Z g) ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry fun o => id (Z g o)) =
    lam • entropyFiltration w.A.toGaussianGeometry A ⊞₂ boxSum Finset.univ fun g => u.Y (Z g)
  have hr' : (boxSum Finset.univ fun g => u.Y (Z g) ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry fun o => id (Z g o)) =
      boxSum Finset.univ (fun g => u.Y (Z g)) ⊞₂ boxSum Finset.univ (fun g => lam • entropyFiltration w.A.toGaussianGeometry (Z g)) :=
    hr.symm
  rw [hr', hF, boxMidIdentityEq]

private theorem comapSubmoduleEqFam_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {G : Type} [Fintype G] [DecidableEq G] {κ m N₁ : ℕ} [NeZero N₁]
    (y : ArtinLSeriesCarrier_2 G κ m → FamImpl w (ZMod N₁)) (a : ℝ≥0) (X : MixedSampleSpace → ArtinLSeriesCarrier_2 G κ m → ZMod N₁) (hX : IsUniformLocal X) :
    (FamilyOperations.comapSubmodule (zModMatrix_11 G κ m N₁) (FamilyOperations.uniqueApplySymmApply _)
        (FamImpl.productSubmodules fun g : G => FamImpl.smul a (FamImpl.productSubmodules fun β : matrixInProof_2 κ m => y ((g, β.1), β.2)))).Y X =
      (FamImpl.smul a (FamImpl.productSubmodules y)).Y X := by
  set V : ArtinLSeriesCarrier_2 G κ m → MixedSampleSpace → ZMod N₁ := fun α o => X o α with hVdef
  obtain ⟨hV, overIndep_2⟩ := iffCardSubmoduleIndep.1 (show IsUniformLocal fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) overIndep_2 (x := fun α => (y α).Y (V α))
    (fun α => ⟨matrixCondition_2 ((y α).mean _ (hV α)), (y α).fix _ (hV α)⟩)
  show (boxSum Finset.univ fun g => a • boxSum Finset.univ fun β : matrixInProof_2 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2))) =
    a • boxSum Finset.univ fun α => (y α).Y (V α)
  have e1 : boxSum Finset.univ (fun α => (y α).Y (V α)) =
      boxSum Finset.univ fun g : G => boxSum Finset.univ fun β : matrixInProof_2 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2)) := by
    rw [hK.spanIdentity_19 (matrixInProof_858 G κ m).toEmbedding (fun α => hmem α)
      (fun α hα => absurd ⟨(matrixInProof_858 G κ m).symm α, (matrixInProof_858 G κ m).apply_symm_apply α⟩ hα)]
    exact hK.spanIdentity_15 (fun q => hmem _)
  rw [e1, ArithmeticProofFramework.ResidueGeometry.spanIdentity_3]

theorem famSmul_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {κ m N N₁ : ℕ}
    [NeZero N] [NeZero N₁] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (u : FamImpl w (CoeffEvalCondition 𝓔 N))
    (y : ArtinLSeriesCarrier_2 G κ m → FamImpl w (ZMod N₁)) (a lam : ℝ≥0) (δ : ℝ)
    (h : ∀ g : G, Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) u
      (FamImpl.smul a (FamImpl.productSubmodules fun β : matrixInProof_2 κ m => y ((g, β.1), β.2))) δ) :
    Le (matrixInProof_468 𝓔 N N₁) (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound lam id u)
      (FamilyOperations.add (FamImpl.filterLocal lam) (FamImpl.smul a (FamImpl.productSubmodules y))) (√(Fintype.card G) * δ) := by
  classical
  have hpi := FamilyOperations.actGt_2 (act := fun _ : G => zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (F := fun _ : G => u)
    (G := fun g => FamImpl.smul a (FamImpl.productSubmodules fun β : matrixInProof_2 κ m => y ((g, β.1), β.2))) (δ := fun _ => δ) h
  have hc0 := FamilyOperations.actGt hpi (FamilyOperations.uniqueApplySymmApply (zModMatrix_11 G κ m N₁))
  have hc : Le (matrixInProof_468 𝓔 N N₁) (FamImpl.productSubmodules fun _ : G => u)
      (FamilyOperations.comapSubmodule (zModMatrix_11 G κ m N₁) (FamilyOperations.uniqueApplySymmApply _)
        (FamImpl.productSubmodules fun g : G => FamImpl.smul a (FamImpl.productSubmodules fun β : matrixInProof_2 κ m => y ((g, β.1), β.2))))
      (√(∑ _ : G, δ ^ 2)) := hc0
  have hn : FamilyOperations.CondSuccCondition (FamilyOperations.comapSubmodule (zModMatrix_11 G κ m N₁) (FamilyOperations.uniqueApplySymmApply _)
        (FamImpl.productSubmodules fun g : G => FamImpl.smul a (FamImpl.productSubmodules fun β : matrixInProof_2 κ m => y ((g, β.1), β.2))))
      (FamImpl.smul a (FamImpl.productSubmodules y)) 0 := fun X hX => by rw [comapSubmoduleEqFam_3 y a X hX, dist_self]
  have hc' := FamilyOperations.actInProof_2 hc hn
  have hb : ∀ d, Function.Bijective fun x => matrixInProof_468 𝓔 N N₁ x d := hc.1
  have hp := FamilyOperations.actAevalIff (w := w) hb lam id id (fun d x => matrixInProof_468 𝓔 N N₁ x d) (fun d => (hb d).1)
    (fun _ _ => rfl)
  have hp' : Le (matrixInProof_468 𝓔 N N₁) (FamImpl.filterLocal (w := w) (Γ := G → CoeffEvalCondition 𝓔 N) lam)
      (FamImpl.filterLocal (w := w) (Γ := ArtinLSeriesCarrier_2 G κ m → ZMod N₁) lam) 0 := by
    rw [YTsubAddCancelOfLeTheory.famEqAevalIff lam, YTsubAddCancelOfLeTheory.famEqAevalIff lam]
    exact hp
  have ha := FamilyOperations.eNNRealBound hp' hc'
  have hn2 : FamilyOperations.CondSuccCondition (FamilyOperations.add (FamImpl.filterLocal lam) (FamImpl.productSubmodules fun _ : G => u))
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound lam id u) 0 := fun A hA => by rw [famIdentity_25 lam u A hA, dist_self]
  have hl := FamilyOperations.actInProof_3 ha hn2
  refine ⟨hl.1, fun A X modInProof => ?_⟩
  have hd := hl.2 A X modInProof
  obtain ⟨hA, -, -⟩ := indepIff.1 (show IsUniformLocal (pairVariables A X) from modInProof)
  obtain ⟨hA', hIndepIdentity_76⟩ := iffCardSubmoduleIndep.1 (show IsUniformLocal fun o g => A o g from hA)
  obtain ⟨g0Impl⟩ := ‹Nonempty G›
  obtain ⟨E, hE, hEAImpl⟩ := isRatLeSqrt (matrixInProof_2 κ m → ZMod N₁) (hIndepIdentity_76.1 g0Impl)
  have h0 := (h g0Impl).2 (fun o => A o g0Impl) E (indepIff.2 ⟨hA' g0Impl, hE, hEAImpl.symm⟩)
  have hδ : 0 ≤ δ := dist_nonneg.trans h0
  refine hd.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  ring

end SqrtMulMulNegOfNegOfPosTheory

end ArtinLSeries.CoefficientNets
