module

public import P.ResidueBoxFamilies.ProductApproximation.FamZMod
public import P.ResidueBoxFamilies.ProductApproximation.InlAbsurd
public import P.ResidueBoxFamilies.ProductApproximation.FamBox
public import P.ResidueBoxFamilies.ProductApproximation.FamGtFamZMod
public import P.GaloisReductionEstimates.EquivariantFamilies.FamIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.ToExtBigOperatorsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.EnvRpowLeOneOfOneLeOfNonposTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famBoxIdentity {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → MatrixInProof}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (topIdentity_2 : MatrixMvPolynomialElimPowLeData w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) :
    ∃ s : mvPolynomialInProof_2 w sc h η (Sum.elim P (matrixInProof_131 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      s.y = BoxSqrtSqEqAbsTheory.famBox_11 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) topIdentity_2.st.y := by
  refine ⟨{ ζ := fun
              | .inl i => topIdentity_2.st.ζ (.inr i)
              | .inr i => topIdentity_2.st.ζ (.inl i)
            good := fun
              | .inl i => topIdentity_2.st.good (.inr i)
              | .inr i => topIdentity_2.st.good (.inl i)
            y := BoxSqrtSqEqAbsTheory.famBox_11 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) topIdentity_2.st.y
            rat := rationalPointComapSubmodule (FamilyOperations.uniqueApplySymmApply _) topIdentity_2.st.rat
            isOpenMemTarget := ?_ }, rfl⟩
  intro X hX
  have hX' := comapGt
    (FamilyOperations.uniqueApplySymmApply (BoxSqrtSqEqAbsTheory.boxElim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e))) X hX
  have hn := topIdentity_2.st.isOpenMemTarget _ hX'
  have key := ArtinLSeries.RampProfiles.PiCongrLeftMapUnivEquivTheory.famIdentity (Equiv.sumComm σ σ) (fun α => (topIdentity_2.st.ζ α).toFamImpl) _ hX'
  rw [← key] at hn
  refine le_of_eq_of_le ?_ hn
  congr 1
  show FamImpl.spanUniv_5 _ X = FamImpl.spanUniv_5 _ _
  unfold FamImpl.spanUniv_5
  congr 1
  funext k
  rcases k with i | i <;> rfl

theorem famGtSqrt {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → MatrixInProof}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (topIdentity_2 : MatrixMvPolynomialElimPowLeData w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    ∃ s : mvPolynomialInProof_2 w sc h η (Sum.elim P (matrixInProof_131 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      distLeAdd s.y S Λ em ∧
      (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.AtTopMeasureCondition sc (Q k) (ofApply h η P k.1),
          Le IsAlgebraicCondition.zMod_65 (FamImpl.productSubmodules fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) (famZMod_9 N s.y)
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, NeZeroFamZModCellData w sc (2 ^ e₃) (ofApply h η P k.1), (∀ k, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ k)) →
        Le (zMod_50 (IsAlgebraicCondition.elimAlgebraMap_2 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (famZMod_9 N s.y) (FamImpl.productSubmodules fun k => (ζ k).toFamImpl) (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  obtain ⟨hk, hu⟩ := BoxSqrtSqEqAbsTheory.famGtFamZMod topIdentity_2 N
  obtain ⟨s, hs⟩ := famBoxIdentity topIdentity_2
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact comapSubmodule_4 (FamilyOperations.uniqueApplySymmApply _) topIdentity_2.mod
  · rw [hs]
    exact hk
  · rw [hs]
    exact hu

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.ToExtBigOperatorsTheory
