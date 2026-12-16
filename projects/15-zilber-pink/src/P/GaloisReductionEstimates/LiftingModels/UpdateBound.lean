module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.HxHTLe
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.CoordinateRenamings.LocUnfold
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisReductionEstimates.CoordinateRenamings.PairwiseLeFoldr
public import P.GaloisReductionEstimates.LiftingModels.Indep
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.IndepGtSub
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.EqSelfIffTrueSubRightInjTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.LevelLift ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.DisjointBiUnionLeftDisjointBiUnionTheory ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.SubLeftApplyOfSurjectiveTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleUnfoldEq (p : valuationSubringInProof L) {w : PairMemDomUpperData L} {N : ℕ} (Z : MixedSampleSpace → expIdentity w.D N) {o o' : MixedSampleSpace} (h : Z o = Z o') :
    submoduleInProof_48 p Z o = submoduleInProof_48 p Z o' := by
  have e : w.submoduleInProof_5 1 Z o = w.submoduleInProof_5 1 Z o' := by
    show lieLeNorm _ (Z o) = lieLeNorm _ (Z o')
    rw [h]
  unfold submoduleInProof_48
  rw [e]

theorem locInProof_25 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Loc Z) (h : IsDeterminedBy Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := hZImpl
  exact ⟨I, fun o o' hIsOpenIdentity => h o o' (hI hIsOpenIdentity)⟩

theorem updateBound_2 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {sc : UltrafilterTendstoAtTopRepData} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (hAlgebraicNumbersDivisibility : quantitativeInProof p ∣ AlgebraicNumbersImpl y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) ((w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W (Function.update (fun α => submoduleInProof_48 p (X (pos α))) α₀
        (fun o => submoduleInProof_48 p (X x) o - submoduleInProof_48 p (X y) o)) s)) ≤
      (w.surjectiveIffValuation p).b (Λ.mvPolynomialEqAeval X) (posInProof w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := ZeroFreeHalfPlane.Field.Ext.isDense w.toExt
  obtain ⟨hXLeExp, -⟩ := iffCardSubmoduleIndep.1 hX
  have hcg : ∀ γ γ' : ν, γ = γ' → submoduleInProof_48 p (X γ) = submoduleInProof_48 p (X γ') := by rintro γ _ rfl; rfl
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hpy : ∀ α, pos α ≠ y := fun α h => hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : MixedSampleSpace},
      (fun (δ : S) => X δ o) = (fun (δ : S) => X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h => congrFun h ⟨γ, hγ⟩
  set D : MixedSampleSpace → AlgebraicClosureZMod p.1.P := fun o => submoduleInProof_48 p (X x) o - submoduleInProof_48 p (X y) o with hD
  set Z₁ : κ → MixedSampleSpace → AlgebraicClosureZMod p.1.P := Function.update (fun α => submoduleInProof_48 p (X (pos α))) α₀ D with dependsOnInProof_15
  set Z₂ : κ → MixedSampleSpace → AlgebraicClosureZMod p.1.P := Function.update (fun α => submoduleInProof_48 p (X (pos α))) α₀ (submoduleInProof_48 p (X y)) with hZNotMemLattice
  set Z' : κ → MixedSampleSpace → Option (expIdentity w.D (AlgebraicNumbersImpl x)) := fun α o => if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α => if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β => Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h => hαβ (hα.trans h.symm)
      simp only [S, if_pos hα, if_neg hβ, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hpx β hβ, hpy β⟩
    · by_cases hβ : β = α₀
      · simp only [S, if_neg hα, if_pos hβ, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hpx α hα, hpy α⟩
      · simp only [S, if_neg hα, if_neg hβ, Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact hpos.ne hαβ
  have hxS : x ∈ S α₀ := by simp [S]
  have hyS : y ∈ S α₀ := by simp [S]
  have hpS : ∀ α, α ≠ α₀ → pos α ∈ S α := fun α hα => by simp [S, hα]
  have hf₁ : ∀ α, IsDeterminedBy (fun o => (Z₁ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [dependsOnInProof_15, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, hD, submoduleUnfoldEq p (X x) hx',
        submoduleUnfoldEq p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [dependsOnInProof_15, hZ', Function.update_of_ne hα, if_neg hα, submoduleUnfoldEq p (X (pos α)) hp']
  have hf₂ : ∀ α, IsDeterminedBy (fun o => (Z₂ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [hZNotMemLattice, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, submoduleUnfoldEq p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [hZNotMemLattice, hZ', Function.update_of_ne hα, if_neg hα, submoduleUnfoldEq p (X (pos α)) hp']
  have hEqSelfIffTrue_2 : ∀ α, IsDeterminedBy (Z₁ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₁ α o o' h)
  have hEqSelfIffTrue : ∀ α, IsDeterminedBy (Z₂ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₂ α o o' h)
  have hP₁ : MutuallyIndependent fun α => pairVariables (Z₁ α) (Z' α) := locLoc_3 hX _ S hS hf₁
  have hP₂ : MutuallyIndependent fun α => pairVariables (Z₂ α) (Z' α) := locLoc_3 hX _ S hS hf₂
  have hxy' : Indep (X x) (X y) :=
    indepInProof_17 hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h => hsub _ x (by simp) h)
      (fun o o' h => hsub _ y (by simp) h)
  have hHZIdentity : IsDeterminedBy (Z' α₀) (X x) := fun o o' h => by simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, h]
  have hi₁ : ∀ α, Indep (Z₁ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      have h0 : Indep D (X x) := indepGtSub w p (indepIff.2 ⟨hXLeExp x, hXLeExp y, hxy'⟩) hAlgebraicNumbersDivisibility
      refine h0.mono ?_ hHZIdentity
      intro o o' h
      simp only [dependsOnInProof_15, Function.update_self]
      exact h
    · refine indepInProof_17 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [dependsOnInProof_15, Function.update_of_ne hα]
        exact submoduleUnfoldEq p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  have hi₂ : ∀ α, Indep (Z₂ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      refine (hxy'.symm.mono ?_ hHZIdentity)
      intro o o' h
      simp only [hZNotMemLattice, Function.update_self]
      exact submoduleUnfoldEq p _ h
    · refine indepInProof_17 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [hZNotMemLattice, Function.update_of_ne hα]
        exact submoduleUnfoldEq p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  obtain ⟨B, hB, hByIdentity_3⟩ := IsUniformLocal.rangeIdentity (hXLeExp x)
    (indepInProof_17 hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) => X γ o) (by simp)
      (fun o o' h => hsub _ x (by simp) h) (fun o o' h => h))
  have htop : B.top w.W = entropyFiltration w.W (X x) := by
    show w.W.F (PartitionPath.F B.existsArithmeticAbelianHeights) = w.W.F (PartitionPath.F (Setoid.ker (X x)))
    rw [hB]
  have hTopIdentity_13 : normLeBoundedContinuousFunction w.W Z' s = s α₀ • B.top w.W := by
    rw [htop]
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_9 (Finset.mem_univ α₀) (fun i _ hi => by simp only [hZ', if_neg hi, valueEqZero_20, RadialMetricAction.valueEqZero_10])]
    simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte]
    congr 1
    exact leAntisymmSetoidBoundEq (fun o o' h => congrArg some h) (fun o o' h => Option.some_injective _ h)
  have he : normLeBoundedContinuousFunction w.W Z₁ s ⊞₂ s α₀ • B.top w.W = normLeBoundedContinuousFunction w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← hTopIdentity_13, ← ZeroFreeHalfPlane.Field.QuantitativeImpl.haveIToExtGt (h := w.toSubmoduleMaskElimMaskData) Z₁ Z' hP₁ hi₁ s,
      ← ZeroFreeHalfPlane.Field.QuantitativeImpl.haveIToExtGt (h := w.toSubmoduleMaskElimMaskData) Z₂ Z' hP₂ hi₂ s]
    unfold normLeBoundedContinuousFunction
    refine LevelLift.spanIdentity fun j _ => ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      refine leAntisymmSetoidBoundEq ?_ ?_
      · intro o o' h
        simp only [dependsOnInProof_15, hZNotMemLattice, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, submoduleUnfoldEq p (X x) h2, h1]
      · intro o o' h
        simp only [dependsOnInProof_15, hZNotMemLattice, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, submoduleUnfoldEq p (X x) h2] at h1
        exact sub_right_inj.1 h1
    · simp only [dependsOnInProof_15, hZNotMemLattice, Function.update_of_ne hj]
  have hR : posInProof w p X (Function.update pos α₀ y) s = (w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W Z₂ s) := by
    unfold posInProof
    congr 2
    funext α
    by_cases hα : α = α₀
    · subst hα
      rw [hcg _ _ (Function.update_self _ y pos)]
      simp only [hZNotMemLattice, Function.update_self]
    · rw [hcg _ _ (Function.update_of_ne hα y pos)]
      simp only [hZNotMemLattice, Function.update_of_ne hα]
  rw [hR]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · have h12 : normLeBoundedContinuousFunction w.W Z₁ s = normLeBoundedContinuousFunction w.W Z₂ s := by
      unfold normLeBoundedContinuousFunction
      refine LevelLift.spanIdentity fun j _ => ?_
      by_cases hj : j = α₀
      · subst hj
        rw [hs0, RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3]
      · simp only [dependsOnInProof_15, hZNotMemLattice, Function.update_of_ne hj]
    rw [h12]
  have hByIdentity_199 : ∀ γ, γ ≠ x → B.LocSetoidCondition (X γ) := by
    intro γ hγ
    refine ⟨(hXLeExp γ).1, le_trans hByIdentity_3.2 (setoidBound_2 ?_)⟩
    exact fun o o' h => hsub _ γ (by simp [hγ]) h
  have hDivisorsImageNeCur : ∀ γ, γ ≠ x → B.subalgebraMvPolynomial w.W (entropyFiltration w.W (submoduleInProof_48 p (X γ))) := by
    intro γ hγ
    have hf : IsDeterminedBy (submoduleInProof_48 p (X γ)) (X γ) := fun o o' h => submoduleUnfoldEq p _ h
    have hl : Loc (submoduleInProof_48 p (X γ)) := locInProof_25 (hXLeExp γ).1 hf
    exact IsFixedByStabilizer.existsMvPolynomialAeval (submoduleMatrix_3 hl) ⟨hl, le_trans (hByIdentity_199 γ hγ).2 (setoidBound_2 hf)⟩
  have hcone : SmulBoxSpanDisjointUnionRightData {u : w.W.M.F | B.subalgebraMvPolynomial w.W u} := (FamElimInrDepNilData.isClosedInProof_4 B).1
  have hkx : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (normLeBoundedContinuousFunction w.W Z₂ s) := by
    refine FamElimInrDepNilData.lamInProof_4 ?_
    show boxSum Finset.univ (fun j => s j • entropyFiltration w.W (Z₂ j)) ∈ {u : w.W.M.F | B.subalgebraMvPolynomial w.W u}
    refine hcone.spanInProof fun j _ => hcone.smul _ _ ?_
    by_cases hj : j = α₀
    · subst hj
      simp only [hZNotMemLattice, Function.update_self]
      exact hDivisorsImageNeCur y (Ne.symm hxy)
    · simp only [hZNotMemLattice, Function.update_of_ne hj]
      exact hDivisorsImageNeCur (pos j) (hpx j hj)
  have hkp : ∀ γ, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact FamElimInrDepNilData.topInProof_3 (subringInProof_29 hB (Λ.fix _ _ (hXLeExp _)))
    · exact FamElimInrDepNilData.lamInProof_4 (IsFixedByStabilizer.existsMvPolynomialAeval (Λ.fix γ (X γ) (hXLeExp γ)) (hByIdentity_199 γ hγ))
  have hTInProof : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) := by
    have mvPolynomialInProof : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (0 : w.W.M.F) := FamElimInrDepNilData.lamInProof_4 hcone.zero
    show L2Filtration.PairingsCancelOnSteps _ _ (boxSum Finset.univ fun γ => Λ.part γ (X γ))
    unfold boxSum
    generalize (Finset.univ : Finset ν).toList = l
    induction l with
    | nil => exact mvPolynomialInProof
    | cons a l ih => exact topInProof_10 w.toSubmoduleMaskElimMaskData B (hkp a) ih
  have hValueNonneg_23 : (Λ.mvPolynomialEqAeval X).firstMoment = 0 :=
    IsPolarToInvariants.eNNRealLeBall (matrixConditionFoldr (h := w.toSubmoduleMaskElimMaskData) (fun γ => Λ.part γ (X γ)) (fun γ => Λ.topInProof_2 γ (X γ) (hXLeExp γ))
      (Finset.univ : Finset ν).toList)
  obtain ⟨ihInProof_2, hTopInProof_48⟩ := topInProof_25 w.toSubmoduleMaskElimMaskData B hs0 hkx
  have hTopIdentity_21 := (topInProof_25 w.toSubmoduleMaskElimMaskData B hs0 hTInProof).2
  have hx : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData (normLeBoundedContinuousFunction w.W Z₁ s) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.locUnfold Z₁ (locLoc_3 hX Z₁ S hS hEqSelfIffTrue_2) s
  have hx' : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData (normLeBoundedContinuousFunction w.W Z₂ s) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.locUnfold Z₂ (locLoc_3 hX Z₂ S hS hEqSelfIffTrue) s
  have hT : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData (s α₀ • B.top w.W) := by
    rw [htop]
    exact (ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 (hXLeExp x).1).smul _
  have hT' : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData (s α₀ • B.existsCharZeroIsAlgClosed w.W) := (ZeroFreeHalfPlane.Field.QuantitativeImpl.renamingConditionSubmodule B).smul _
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.hxHTLe p hx hx' hT hT' ihInProof_2 he hTopInProof_48 hTopIdentity_21 hValueNonneg_23

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.EqSelfIffTrueSubRightInjTheory
