module
public import P.GaloisReductionEstimates.EquivariantFamilies.FoldrToList
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory.SumUniqueHITheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private theorem spanIdentity_150 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ : ℕ} {K : Set w.A.M.F} (hK : SmulBoxMatrixInfixlData K) (u : Fin κ → w.A.M.F)
    (hu : ∀ j, u j ∈ K) : boxSum Finset.univ u = boxSum Finset.univ fun φ : Unit × Fin κ => u φ.2 := by
  refine hK.spanIdentity_28 (fun j _ => hu j) (fun φ _ => hu φ.2) fun z _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

private theorem spanIdentity_69 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m : ℕ} {K : Set w.A.M.F} (hK : SmulBoxMatrixInfixlData K)
    (u : (Unit × Fin κ) × Fin (m + 1) → w.A.M.F) (hu : ∀ α, u α ∈ K) :
    boxSum Finset.univ u =
      boxSum Finset.univ fun j : Fin κ => boxSum Finset.univ fun β : Unit × Fin (m + 1) => u (((), j), β.2) := by
  refine hK.spanIdentity_28 (fun α _ => hu α) (fun j _ => hK.spanMembership fun β _ => hu _) fun z hz => ?_
  rw [Finset.sum_congr rfl fun j _ => hK.matrixBound_2 hz fun β _ => hu _]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

theorem artinLSeriesComapSubmodule {w : ZeroFreeHalfPlane.PairMemDomUpperData} {m κ q' N₁ : ℕ} [NeZero q'] [NeZero N₁]
    (ξ : FamImpl w (Unit × Fin (m + 1) → ZMod q')) (ζ : Unit × Fin (m + 1) → FamImpl w (ZMod N₁)) (c s : ℝ≥0) {δ : ℝ}
    (h : Le (zMod_2 (Q := fun _ : ArtinLSeries.CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m => q') (q := fun _ : ArtinLSeries.CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m => N₁))
      (FamilyOperations.comapSubmodule (ShiftedCoefficientFamilies.boxInProof_5 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
        (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
        (FamImpl.productSubmodules fun _ : Unit × Fin κ => ξ))
      (FamilyOperations.add (FamImpl.filterLocal c) (FamImpl.smul s (FamImpl.productSubmodules fun α : ArtinLSeries.CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m => ζ ((), α.2)))) δ) :
    Le (fun (a : Fin κ → Unit × Fin (m + 1) → ZMod q') (d : Fin κ → Unit × Fin (m + 1) → ZMod N₁) j =>
        zMod_2 (a j) (d j))
      (FamImpl.productSubmodules fun _ : Fin κ => ξ)
      (FamImpl.productSubmodules fun _ : Fin κ => FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal c)
        (FamImpl.smul s (FamImpl.productSubmodules ζ))) δ := by
  obtain ⟨-, h2⟩ := h
  have hbij : ∀ d : Fin κ → Unit × Fin (m + 1) → ZMod N₁,
      Function.Bijective fun a : Fin κ → Unit × Fin (m + 1) → ZMod q' => fun j => zMod_2 (a j) (d j) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun j β => b j β - ((d j β).val : ZMod q'), ?_⟩⟩
    · funext j β
      have := congrFun (congrFun hab j) β
      simpa [zMod_2] using this
    · funext j β
      simp [zMod_2]
  refine ⟨hbij, fun A X modInProof => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, hIndepIff_5⟩ := indepIff.mp modInProof
  have hM : IsUniformLocal (fun o j => zMod_2 (A o j) (X o j)) :=
    (Indep.mvPolynomialDvdAeval hA hIndepIff_5 fun d => Equiv.ofBijective _ (hbij d)).1
  let eRImpl : ∀ R : Type, (Fin κ → Unit × Fin (m + 1) → R) ≃ ((Unit × Fin κ) × Fin (m + 1) → R) := fun R =>
    { toFun := fun a α => a α.1.2 ((), α.2), invFun := fun b j β => b (((), j), β.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set A' : MixedSampleSpace → (Unit × Fin κ) × Fin (m + 1) → ZMod q' := fun o α => A o α.1.2 ((), α.2) with hA'
  set X' : MixedSampleSpace → (Unit × Fin κ) × Fin (m + 1) → ZMod N₁ := fun o α => X o α.1.2 ((), α.2) with hX'
  have hU' : IsUniformLocal (fun o => (A' o, X' o)) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply ((eRImpl _).prodCongr (eRImpl _))) _ modInProof
  have hIndepIffIdentity : IsUniformLocal X' := (indepIff.mp hU').2.1
  have key := h2 A' X' hU'
  have E1Impl : ∀ B : MixedSampleSpace → Fin κ → Unit × Fin (m + 1) → ZMod q', IsUniformLocal B →
      (FamImpl.productSubmodules fun _ : Fin κ => ξ).Y B =
        (FamilyOperations.comapSubmodule (ShiftedCoefficientFamilies.boxInProof_5 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
          (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
          (FamImpl.productSubmodules fun _ : Unit × Fin κ => ξ)).Y (fun o α => B o α.1.2 ((), α.2)) := by
    intro B hB
    obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun j ω => B ω j)).mp hB
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hI (x := fun j => ξ.Y fun ω => B ω j)
      fun j => ⟨matrixCondition_4 w.A.prod (ξ.mean _ (hU j)), ξ.fix _ (hU j)⟩
    exact spanIdentity_150 hK _ hmem
  have E2 : (FamImpl.productSubmodules fun _ : Fin κ => FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal c)
        (FamImpl.smul s (FamImpl.productSubmodules ζ))).Y X =
      (FamilyOperations.add (FamImpl.filterLocal c) (FamImpl.smul s (FamImpl.productSubmodules fun α : ArtinLSeries.CoefficientNets.ArtinLSeriesCarrier_2 Unit κ m => ζ ((), α.2)))).Y X' := by
    obtain ⟨hU', hI'⟩ := (iffCardSubmoduleIndep (E := fun α ω => X' ω α)).mp hIndepIffIdentity
    obtain ⟨hPullEqCover, hIj⟩ := (iffCardSubmoduleIndep (E := fun j ω => X ω j)).mp hX
    have logHeightInProof_10 : entropyFiltration w.A.toGaussianGeometry X' = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry fun o => X' o α :=
      (spanIdentity_11 w.A hI' hI'.1).symm
    obtain ⟨K₁, hK₁, hm₁, -⟩ := matrixConditionMembership hI' (x := fun α => c • entropyFiltration w.A.toGaussianGeometry fun o => X' o α)
      fun α => ⟨matrixCondition_4 w.A.prod ((FamImpl.filterLocal (w := w) c).mean _ (hU' α)), (FamImpl.filterLocal (w := w) c).fix _ (hU' α)⟩
    obtain ⟨K₂, hK₂, hm₂, -⟩ := matrixConditionMembership hI' (x := fun α => s • (ζ ((), α.2)).Y fun o => X' o α)
      fun α => ⟨matrixCondition_4 w.A.prod ((FamImpl.smul s (ζ ((), α.2))).mean _ (hU' α)),
        (FamImpl.smul s (ζ ((), α.2))).fix _ (hU' α)⟩
    have hP : ∀ j, (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal (w := w) c).Y (fun o => X o j) ∈
        submoduleMatrix_14 w.A (fun o => X o j) :=
      fun j => ⟨(FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal (w := w) c).fix _ (hPullEqCover j),
        (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal (w := w) c).mean _ (hPullEqCover j)⟩
    have hQ : ∀ j, (FamImpl.smul s (FamImpl.productSubmodules ζ)).Y (fun o => X o j) ∈ submoduleMatrix_14 w.A (fun o => X o j) :=
      fun j => ⟨(FamImpl.smul s (FamImpl.productSubmodules ζ)).fix _ (hPullEqCover j), (FamImpl.smul s (FamImpl.productSubmodules ζ)).mean _ (hPullEqCover j)⟩
    have hsplit := (distIdentity_18 w.A hIj hP hQ).2
    have hAevalIdentity_9 : boxSum Finset.univ (fun j => (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal (w := w) c).Y
        (fun o => X o j)) = c • entropyFiltration w.A.toGaussianGeometry X' := by
      rw [logHeightInProof_10, ArithmeticProofFramework.ResidueGeometry.spanIdentity_3]
      exact (spanIdentity_69 hK₁ _ hm₁).symm
    have hSpanIdentity_3 : boxSum Finset.univ (fun j => (FamImpl.smul s (FamImpl.productSubmodules ζ)).Y (fun o => X o j)) =
        s • boxSum Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α) := by
      rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_3, spanIdentity_69 hK₂ _ hm₂]
      refine spanIdentity fun j _ => ?_
      show s • boxSum Finset.univ (fun β => (ζ β).Y fun o => X o j β) = _
      exact ArithmeticProofFramework.ResidueGeometry.spanIdentity_3 _ _ _
    show boxSum Finset.univ (fun j : Fin κ =>
        (FamImpl.productSubmodules fun _ : Unit × Fin (m + 1) => FamImpl.filterLocal (w := w) c).Y (fun o => X o j) ⊞₂
          (FamImpl.smul s (FamImpl.productSubmodules ζ)).Y (fun o => X o j)) =
      c • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ s • boxSum Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α)
    rw [← hsplit, hAevalIdentity_9, hSpanIdentity_3]
  rw [E1Impl A hA, E1Impl (fun o j => zMod_2 (A o j) (X o j)) hM, E2]
  exact key

end ArtinLSeries.FullImpl.SysMeasurableSumTheory.SumUniqueHITheory

end
