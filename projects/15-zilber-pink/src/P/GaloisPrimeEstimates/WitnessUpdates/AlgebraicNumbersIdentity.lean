module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.InjectiveUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleBound
public import P.GaloisPrimeEstimates.ResidueVariableParts.AlgebraicNumbersGt
public import P.GaloisPrimeEstimates.WitnessUpdates.UpdateEqPos
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ValuationSubringAlgebraicNumbersNe_2

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem singleInProof_11 (v : Bd.C) : Bd.D.CondSuccCondition (Bd.D.ul v) (Bd.singleInProof v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := Bd.hD
  refine ⟨w.submoduleInProof_5 1 (Bd.D.submoduleZMod_4 v), LoUpdateEqSelfTheory.locSubmoduleZMod Bd v, ?_,
    IsGaloisNeZeroTheory.divisorsImageGtElim K I.ok I.valuationIdentity_2 Bd.hD Λ (Bd.D.submoduleZMod_4 v) (LoUpdateEqSelfTheory.submoduleZMod_18 Bd v)⟩
  show eventProbability (fun o => w.submoduleInProof_5 1 (Bd.D.submoduleZMod_4 v) o ≠ w.submoduleInProof_5 1 Bd.D.divisorsImage.X o + Bd.D.ul v * w.submoduleInProof_5 1 (Bd.D.divisorsImage.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact PowAbsLoTheory.submoduleBound_30 Bd v

theorem algebraicNumbersPos (v : Bd.C) : Bd.E.CondSuccCondition (Bd.D.ul v) (Bd.unitsEqMul_2 v) := by
  obtain ⟨-, -, hXE, -, -, hHa_3, -, -⟩ := Bd.hE
  have hK := ExtendApplyExtendApplyTheory.algebraicNumbersGt K AlgebraicNumbersImpl I.ok.2 pos I.aEqB_7
  refine ⟨w.submoduleInProof_5 1 (Bd.D.submoduleZMod_4 v), LoUpdateEqSelfTheory.locSubmoduleZMod Bd v, ?_,
    IsGaloisNeZeroTheory.divisorsImageGtElim K hK I.valuationIdentity_2 Bd.hE Bd.famAlgebraicNumbers_2 (Bd.D.submoduleZMod_4 v) (LoUpdateEqSelfTheory.submoduleZMod_18 Bd v)⟩
  show eventProbability (fun o => w.submoduleInProof_5 1 (Bd.D.submoduleZMod_4 v) o ≠ w.submoduleInProof_5 1 Bd.E.divisorsImage.X o + Bd.D.ul v * w.submoduleInProof_5 1 (Bd.E.divisorsImage.U (.inr ())) o) ≤ _
  rw [hXE, hHa_3]
  exact PowAbsLoTheory.submoduleBound_30 Bd v

theorem algebraicNumbersPos_3 : Bd.E.FinrankNatDegreeCondition Bd.u' := by
  classical
  obtain ⟨hτ, -⟩ := Bd.hE
  have hK := ExtendApplyExtendApplyTheory.algebraicNumbersGt K AlgebraicNumbersImpl I.ok.2 pos I.aEqB_7
  have ha' := SwapApplyRightSwapApplyLeftTheory.updateEqPos pos I.aEqB_7 α₀ x y I.hPosEqX I.hYNotMemRange σ (quantitativeInProof_7 K)
  have ha'' : PairMemDomUpperData.extendPos (Function.update pos α₀ y) σ (quantitativeInProof_7 K) =
      PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := IsGaloisNeZeroTheory.divisorsImageEquiv K hK I.valuationIdentity_2 Bd.hE ha'' Bd.famAlgebraicNumbers
  unfold NeZeroAlgebraicNumbersCurData.FinrankNatDegreeCondition
  rw [hτ]
  convert h
  rfl

theorem resIdentity_12 (v : Bd.C) : radius (w.resInProof p (Bd.singleInProof v)) = radius (w.resInProof p (Bd.singleInProof Bd.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := LoUpdateEqSelfTheory.singleIdentity_51 Bd v
  have h1 : radius (w.resInProof p (g • Λ.mvPolynomialEqAeval X)) = radius (g • Λ.mvPolynomialEqAeval X) := (SubmoduleMaskElimMaskData.resIdentity_2 _ _ _).2
  have h2 : radius (w.resInProof p (Λ.mvPolynomialEqAeval X)) = radius (Λ.mvPolynomialEqAeval X) := (SubmoduleMaskElimMaskData.resIdentity_2 _ _ _).2
  rw [hx, LoUpdateEqSelfTheory.singleIdentity_47 Bd, h1, h2, PiSplitAtPowLeftInjTheory.matrixIdentityPowLeftInjEq]

theorem resIdentity_15 (v : Bd.C) : radius (w.resInProof p (Bd.unitsEqMul_2 v)) = radius (w.resInProof p (Bd.unitsEqMul_2 Bd.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := LoUpdateEqSelfTheory.singleIdentity_51 Bd v
  have h1 : radius (w.resInProof p (g • Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X)) = radius (g • Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X) := (SubmoduleMaskElimMaskData.resIdentity_2 _ _ _).2
  have h2 : radius (w.resInProof p (Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X)) = radius (Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X) := (SubmoduleMaskElimMaskData.resIdentity_2 _ _ _).2
  rw [hu, LoUpdateEqSelfTheory.unfoldUpdateEqSelfEq Bd, h1, h2, PiSplitAtPowLeftInjTheory.matrixIdentityPowLeftInjEq]

theorem lowIdentity (v : Bd.C) :
    conePairing (w.resInProof p (Bd.singleInProof v)) (w.resInProof p (Bd.unitsEqMul_2 v)) = conePairing (w.resInProof p (Bd.singleInProof Bd.D.c₀)) (w.resInProof p (Bd.unitsEqMul_2 Bd.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := LoUpdateEqSelfTheory.singleIdentity_51 Bd v
  have hr : ∀ z : w.W.M.F, w.resInProof p (g • z) = g • w.resInProof p z := fun z => SubmoduleMaskElimMaskData.resIdentity_5 _ _ g z
  rw [hx, hu, LoUpdateEqSelfTheory.singleIdentity_47 Bd, LoUpdateEqSelfTheory.unfoldUpdateEqSelfEq Bd, hr, hr, matrixIdentity_11]

theorem singleIdentity_19 : Bd.singleInProof Bd.D.c₀ = Λ.mvPolynomialEqAeval X := by
  exact LoUpdateEqSelfTheory.singleIdentity_47 Bd

theorem algebraicNumbersIdentity_5 : Bd.unitsEqMul_2 Bd.D.c₀ =
    K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [LoUpdateEqSelfTheory.unfoldUpdateEqSelfEq Bd]
  exact Bd.hExpIdentityGtPos X (ProdCongrCastCastTheory.posGt AlgebraicNumbersImpl pos I.aEqB_7 X I.valuationIdentity_2)

theorem algebraicNumbersIdentity_4 : Bd.u' = K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (Function.update pos α₀ y α)) (K.inlInrLeSelfPow fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact Bd.hExpIdentityGtUpdate X (ProdCongrCastCastTheory.posGt AlgebraicNumbersImpl _ (LoUpdateEqSelfTheory.injectiveUpdate I.aEqB_7 I.hYNotMemRange) X I.valuationIdentity_2)

end ValuationSubringAlgebraicNumbersNe_2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
