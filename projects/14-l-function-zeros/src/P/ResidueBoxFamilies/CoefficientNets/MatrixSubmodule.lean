module
public import P.ResidueBoxFamilies.CoefficientNets.ExistsSubmoduleNeZero
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.OneLeIffNeZeroNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

section Origin

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private lemma distIdentity_171 (p : w.A.M.F) : radius p = dist p 0 := by
  rw [← distIdentity_4 (0 : w.A.M.F) p, xIdentity, dist_comm]

private lemma submoduleSizeEqZero_3 : H (submoduleSize (∅ : Finset MixedAlphabetIndex)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset MixedAlphabetIndex)) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      (eventProbability fun ω => submoduleSize (∅ : Finset MixedAlphabetIndex) ω = c) = 1 := by
    intro c
    have : (fun ω => submoduleSize (∅ : Finset MixedAlphabetIndex) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [eventProbability]
  simp [hs]

private lemma submoduleMatrix_196 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : w.A.M.F) := ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z

private lemma valueEqZero_828 (θ : ℝ≥0) : radius (aevalEqRange w.A.toGaussianGeometry θ (0 : w.A.M.F)) = 0 := by
  have hB : (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex)).Is (submoduleSize (∅ : Finset MixedAlphabetIndex)) := by
    rw [ExportDependsOnTheory.setoidIff]
    ext a b
    unfold ArithmeticProofFramework.coordinatePartition
    exact Iff.rfl
  rw [iocIdentity hB (submoduleMatrix_196 _) θ]
  have hneg : radius (negCoordinateFiltration w.A.toGaussianGeometry (∅ : Finset MixedAlphabetIndex)) = 0 := by
    have h2 := (powEqSubmoduleSize (W := w.A.toGaussianGeometry) (∅ : Finset MixedAlphabetIndex)).2
    rw [submoduleSizeEqZero_3] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex)) = negCoordinateFiltration w.A.toGaussianGeometry ∅ := by
    simp [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul]
  refine le_antisymm ?_ (valueNonneg _)
  calc radius (projFixedByStabilizer (submoduleSize ∅) (0 ⊞₂ θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul ∅)))
      ≤ radius (0 ⊞₂ θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex))) := Lift.distLeMulNNRealLe _ _
    _ ≤ radius (0 : w.A.M.F) + radius (θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex))) :=
        ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.spanLeCard _ _
    _ = 0 := by rw [valueEqZero_8, valuationIdentity_3, hB', hneg]; simp

private lemma stepCondition_29 (R : ℝ) (hR : 0 ≤ R) : StepCondition (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [L2Filtration.stepEqBot, show -R ≤ 0 by linarith]
  · intro a ha
    simp [L2Filtration.stepEqBot, show ¬ a ≤ 0 by intro h; linarith]

private lemma gcdCondition_6 : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma yIdentity_27 {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

private lemma famSmul_8 {Γ Φ : Type} [Fintype Γ] (c : ℝ≥0) (v : SpecAlgebraicClosureCarrier)
    (T : Γ → Φ × Fin (0 + 1) → ℤ) : FamImpl.smul c (famInProof (w := w) 0 v T) = FamilyOperations.aevalIff := by
  apply yIdentity_27
  funext X
  show c • spanRange_16 (w := w) v T X = 0
  simp [spanRange_16, boxSum]

end Origin

section SpaceMvPolynomialIsCoveringMapOnData

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ submoduleInProof_18 : ℕ} [NeZero submoduleInProof_18] {ϖ : ℝ≥0} {R : ℕ}

private lemma distInProof_11 (hϖ : 0 < ϖ) (X : MixedSampleSpace → CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18) (hX : IsUniformLocal X) :
    dist ((MvPolynomialIsHomogeneousCondition (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have hl : (fun i : Fin 3 => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
      (famInProof (w := w) 0 (artinLSeriesFilter_2 i) (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18))) =
      fun _ => (FamilyOperations.aevalIff : FamImpl w (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)) :=
    funext fun i => famSmul_8 _ _ _
  have h2 : FamilyOperations.CondSuccCondition (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R
      fun _ => (FamilyOperations.aevalIff : FamImpl w (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18))) FamilyOperations.aevalIff (2 * 0 + 22 / ϖ) := by
    refine FamilyOperations.addGt_10 injectiveInProof_2 gcdCondition_6 (by norm_num) hϖ FamilyOperations.aevalIff (fun Y hY => ?_)
    exact ⟨0, stepCondition_29 _ (by positivity), by simp [FamilyOperations.aevalIff]⟩
  have e2 := h2 X hX
  have hz : (FamilyOperations.aevalIff : FamImpl w (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)).Y X = 0 := rfl
  rw [hz] at e2
  show dist ((3 : ℝ≥0) • (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
      (famInProof (w := w) 0 (artinLSeriesFilter_2 i) (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18))).Y X) 0 ≤ _
  rw [hl, ← distIdentity_171, valuationIdentity_3, distIdentity_171]
  have e3Impl : (66 : ℝ) / ϖ = 3 * (22 / ϖ) := by ring
  rw [e3Impl]
  push_cast
  linarith

private lemma matrixSubmodule_17 (hϖ : 0 < ϖ) :
    FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R) FamilyOperations.aevalIff (66 / ϖ) :=
  fun X hX => distInProof_11 hϖ X hX

private lemma distInProof_9 (hϖ : 0 < ϖ) (X : MixedSampleSpace → CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18) (hX : IsUniformLocal X) :
    dist ((mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have h1 : dist ((mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X)
      ((FamilyOperations.univCard (5 * ((0 : ℕ) : ℝ≥0)) (FamilyOperations.aevalIff : FamImpl w (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18))).Y X) ≤
      66 / ϖ :=
    FamilyOperations.CondSuccCondition.univCard _ (matrixSubmodule_17 hϖ) X hX
  have h0 : dist ((FamilyOperations.univCard (5 * ((0 : ℕ) : ℝ≥0))
      (FamilyOperations.aevalIff : FamImpl w (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18))).Y X) 0 = 0 := by
    show dist (aevalEqRange w.A.toGaussianGeometry _ 0) 0 = 0
    rw [← distIdentity_171]
    exact valueEqZero_828 _
  have h3 := dist_triangle ((mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X)
    ((FamilyOperations.univCard (5 * ((0 : ℕ) : ℝ≥0)) (FamilyOperations.aevalIff : FamImpl w (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18))).Y X) 0
  exact (le_trans h3 (add_le_add h1 h0.le)).trans_eq (add_zero _)

private lemma submoduleGt_16 {N₁ : ℕ} (D : matrixInProof_2 κ 0 → ZMod N₁) :
    Function.Bijective fun a : CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 => zMod_15 a D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => (b.1, fun α => b.2 α - ((D α).val : ZMod submoduleInProof_18)), fun a => ?_, fun b => ?_⟩
  · simp [zMod_15, zMod_2]
  · refine Prod.ext rfl (funext fun α => ?_)
    show b.2 α - ((D α).val : ZMod submoduleInProof_18) + ((D α).val : ZMod submoduleInProof_18) = b.2 α
    ring

private lemma zModGt_76 {N₁ : ℕ} [NeZero N₁] :
    SubmoduleCondition_3 fun p : CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 × (matrixInProof_2 κ 0 → ZMod N₁) => zMod_15 p.1 p.2 := by
  intro c
  have e : {p : CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 × (matrixInProof_2 κ 0 → ZMod N₁) // zMod_15 p.1 p.2 = c} ≃
      (matrixInProof_2 κ 0 → ZMod N₁) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((c.1, fun α => c.2 α - ((d α).val : ZMod submoduleInProof_18)), d),
        Prod.ext rfl (funext fun α => by
          show c.2 α - ((d α).val : ZMod submoduleInProof_18) + ((d α).val : ZMod submoduleInProof_18) = c.2 α
          ring)⟩
      left_inv := fun p => by
        obtain ⟨⟨x, d⟩, h⟩ := p
        subst h
        apply Subtype.ext
        simp [zMod_15, zMod_2]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, mul_comm]
  exact (Fintype.card_prod _ _).symm

end SpaceMvPolynomialIsCoveringMapOnData

theorem matrixSubmodule_12 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {κ submoduleInProof_18 N₁ : ℕ} [NeZero submoduleInProof_18] [NeZero N₁] {ϖ : ℝ≥0}
    {R i₀ kl hMap : ℕ} {o : ℝ} (hϖ : 0 < ϖ) (ho : 1000 / (ϖ : ℝ) ≤ o) :
    FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R)
        (FamilyOperations.distDistBound (5 * ((0 : ℕ) : ℝ≥0)) id (mulNotMemNonunits ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R)) o ∧
    ∀ ζ : ∀ α : matrixInProof_2 κ 0, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap α),
      Le (zMod_15 (𝓔 := ({0} : Finset (matrixInProof_2 κ 0 → ℤ))) (N₁ := N₁)) (mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R)
        (FamImpl.smul (5 * ((0 : ℕ) : ℝ≥0)) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) o := by
  have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
  have hPowIdentity_349 : (66 : ℝ) / ϖ = 66 * (1 / ϖ) := by ring
  have hMulIdentity_263 : (1000 : ℝ) / ϖ = 1000 * (1 / ϖ) := by ring
  have h5 : (5 * ((0 : ℕ) : ℝ≥0)) = 0 := by simp
  refine ⟨fun X hX => ?_, fun ζ => ⟨fun D => submoduleGt_16 D, fun A X modInProof => ?_⟩⟩
  · show dist ((MvPolynomialIsHomogeneousCondition (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X)
      ((mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X ⊞₂
        (5 * ((0 : ℕ) : ℝ≥0)) • entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) ≤ o
    rw [h5, RadialMetricAction.valueEqZero_3, boxEqTop]
    have h1 := distInProof_11 (w := w) (R := R) hϖ X hX
    have h2 := distInProof_9 (w := w) (R := R) hϖ X hX
    have h3 := dist_triangle ((MvPolynomialIsHomogeneousCondition (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X) 0
      ((mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y X)
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [hPowIdentity_349] at h1 h2
    rw [hMulIdentity_263] at ho
    linarith
  · have hy : ∀ Z, (FamImpl.smul (5 * ((0 : ℕ) : ℝ≥0)) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y Z = 0 := fun Z => by
      show (5 * ((0 : ℕ) : ℝ≥0)) • _ = 0
      rw [h5, RadialMetricAction.valueEqZero_3]
    rw [hy, boxEqTop, boxEqTop]
    have hA : IsUniformLocal A := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 _ modInProof
    have hA' : IsUniformLocal fun o => zMod_15 (A o) (X o) :=
      FamilyOperations.comapGt (f := fun p : CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 × (matrixInProof_2 κ 0 → ZMod N₁) =>
        zMod_15 p.1 p.2) zModGt_76 _ modInProof
    have h1 := distInProof_9 (w := w) (R := R) hϖ A hA
    have h2 := distInProof_9 (w := w) (R := R) hϖ _ hA'
    have h3 := dist_triangle ((mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y A) 0
      ((mulNotMemNonunits (w := w) ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18 ϖ R).Y fun o => zMod_15 (A o) (X o))
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [hPowIdentity_349] at h1 h2
    rw [hMulIdentity_263] at ho
    linarith

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.OneLeIffNeZeroNeZeroTheory

