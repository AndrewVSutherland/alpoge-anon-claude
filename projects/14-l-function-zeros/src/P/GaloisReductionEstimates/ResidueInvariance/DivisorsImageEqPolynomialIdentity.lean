module

public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance.ProdAssocAddRightCancelTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p}

theorem divisorsImageEqPolynomialIdentity (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) :
    ∃ B : FamElimInrDepNilData, B.Is (fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o, D.Y o)) ∧
      L2Filtration.IsOpposite (S.polynomialIdentity (B.top w.W)) (S.polynomialIdentity (B.existsCharZeroIsAlgClosed w.W)) ∧
      ∀ v, D.repEqZero D.Y ⊞₂ D.repEqZero (fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o)) = S.polynomialIdentity (B.top w.W) := by
  classical
  have hNormLeT := D.divisorsImage.valuationIdentity_2
  have hE : IsUniformLocal (pairVariables (fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o)) D.divisorsImage.T₁) :=
    ExportDependsOnTheory.submoduleIndep hNormLeT (Equiv.prodAssoc (expIdentity w.D N) carrierInProof_13 carrierInProof_14).symm
  obtain ⟨hE0, -, hind⟩ := indepIff.1 hE
  have hYLePow : IsUniformLocal D.Y := D.divisorsImage.noneInProof (.inr ())
  have hIndepIdentity_131 : ArithmeticProofFramework.ResidueGeometry.Indep (fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o)) D.Y :=
    hind.mono (fun _ _ h => h) (D.divisorsImage.inrInProof_3 ())
  have hP : IsUniformLocal (pairVariables (fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o)) D.Y) := indepIff.2 ⟨hE0, hYLePow, hIndepIdentity_131⟩
  have hT : IsUniformLocal fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o, D.Y o) :=
    ExportDependsOnTheory.submoduleIndep hP (Equiv.prodAssoc (expIdentity w.D N) carrierInProof_13 (expIdentity w.D (AlgebraicNumbersImpl (.inr ()))))
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hT (AbsSubLeExpectEqSumDivCardTheory.indepGt hT.1)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [one_smul] using ArtinLSeries.LamDenseIsDenseLamData.resTop S B 1
  · intro v
    let e : expIdentity w.D (AlgebraicNumbersImpl (.inr ())) → (expIdentity w.D N × carrierInProof_13) ≃ (expIdentity w.D N × carrierInProof_13) := fun y =>
      (Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) N (D.ul v * lieLeNorm (w.linearIndependentMemSubmodule 1) y))).prodCongr (Equiv.refl carrierInProof_13)
    obtain ⟨hOneIdentity_15, hFilterIdentity⟩ := Indep.mvPolynomialDvdAeval hE0 hIndepIdentity_131 e
    have hV : (fun o => e (D.Y o) (D.divisorsImage.X o, D.divisorsImage.T₀ o)) = fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o) := by
      funext o
      simp [e, NeZeroAlgebraicNumbersCurData.submoduleZMod_4, PairMemDomUpperData.submoduleSubfieldZMod, expIdentity_3]
    rw [hV] at hOneIdentity_15 hFilterIdentity
    have sigmaInProof_5 : IsUniformLocal (pairVariables D.Y fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o)) := indepIff.2 ⟨hYLePow, hOneIdentity_15, hFilterIdentity.symm⟩
    rw [← (ArtinLSeries.LamDenseIsDenseLamData.matrixIdentity_247 S sigmaInProof_5).1]
    show S.polynomialIdentity (entropyFiltration w.toSubmoduleMaskElimMaskData.W _) = S.polynomialIdentity (B.top w.W)
    rw [FamElimInrDepNilData.Is.top hB]
    congr 1
    apply leAntisymmSetoidBoundEq
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hX, h0, hY⟩ := h
      simp only [pairVariables, Prod.mk.injEq]
      refine ⟨hY, ?_, h0⟩
      simp only [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5, expIdentity_3, hX, hY]
    · intro o o' h
      simp only [pairVariables, Prod.mk.injEq] at h
      obtain ⟨hY, hX, h0⟩ := h
      refine Prod.ext ?_ (Prod.ext h0 hY)
      simp only [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5, expIdentity_3, hY] at hX
      exact (add_right_cancel hX : D.divisorsImage.X o = D.divisorsImage.X o')

end ArtinLSeries.ResidueInvariance.ProdAssocAddRightCancelTheory
