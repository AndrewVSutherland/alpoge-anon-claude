module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialAppDataGt
public import P.RationalPointApproximation.FamilyOperations.DistLeMul3
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtOneDistLeMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open FamilyOperations ExportDependsOnTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distLeMul_49 {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt) {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (modInProof : IsUniformLocal (pairVariables A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hy' : ∀ v, BinaryForms.IsIntegerStepWithin (y' v) R')
    (hs : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, IsFixedByStabilizer A (y v)) (hX : ∀ v, IsFixedByStabilizer X (y' v)) :
    dist ((supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y R hy).saturatedFiltration.fiber
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y' R' hy').saturatedFiltration.fiber
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
    have h3 := hptImpl.1
    rw [h.1, h.2] at h3
    simp at h3
  obtain ⟨J, hJImpl⟩ := modInProof.1
  have dependsOnInProof_17 : DependsOn A (J : Set MixedAlphabetIndex) := by
    intro ω ω' h
    exact congrArg Prod.fst (hJImpl h)
  have hLogLeAbcStatement : DependsOn X (J : Set MixedAlphabetIndex) := by
    intro ω ω' h
    exact congrArg Prod.snd (hJImpl h)
  obtain ⟨g₀, I', hExistsDisjoint, hex⟩ := existsDisjoint J J
  have hDependsOnEqBy_2 : DependsOn (moveVar g₀ X) (I' : Set MixedAlphabetIndex) := by
    have h := hex.dependsOnInProof_4 (J := ∅) (by simp) (Z := X) (by simpa using hLogLeAbcStatement)
    simpa using h
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 hExistsDisjoint).1.symm
  have hSuppLogBound : IsUniformLocal A := ExportDependsOnTheory.submoduleSubmoduleHA modInProof
  have hUY : IsUniformLocal (moveVar g₀ X) := (ExportDependsOnTheory.submoduleHASubmodule modInProof).locInProof g₀
  have hMatrixEqRhs : IsUniformLocal (pairVariables A (moveVar g₀ X)) := indepIff.2 ⟨hSuppLogBound, hUY, indepInProof dependsOnInProof_17 hDependsOnEqBy_2 hdisj⟩
  obtain ⟨g, hgA, hSubmoduleSubfieldIdentity_2⟩ := residualByPowEqDecayLog modInProof.1 hMatrixEqRhs.1 (bothInProof modInProof hMatrixEqRhs)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, IsFixedByStabilizer (moveVar g₀ X) (g • y' v) := fun v => by
    rw [← hSubmoduleSubfieldIdentity_2]
    exact (hX v).smul g
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (g • y v) R := fun v => Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot (hy v) g
  have hint' : ∀ v, BinaryForms.IsIntegerStepWithin (g • y' v) R' := fun v => Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot (hy' v) g
  have hints : ∀ v, BinaryForms.IsIntegerStepWithin (g • (y v ⊞₂ y' v)) (R + R') := fun v => Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot (hs v) g
  have prodMulDistribHprod : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toGaussianGeometry.subgroupEquivNatAbsEq_2 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← prodMulDistribHprod v]
    exact hints v
  have key := DisjointRightETheory.distLeMul_72 hν hptImpl hMatrixEqRhs (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix dependsOnInProof_17 hDependsOnEqBy_2 hdisj
  have lab : ∀ (u₁ lamSubmodule : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, BinaryForms.IsIntegerStepWithin (u₁ v) S)
      (h₂ : ∀ v, BinaryForms.IsIntegerStepWithin (lamSubmodule v) S), u₁ = lamSubmodule →
      (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) u₁ S h₁).saturatedFiltration.fiber
          ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) lamSubmodule S h₂).saturatedFiltration.fiber
          ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ lamSubmodule S h₁ h₂ e
    subst e
    rfl
  have E1Impl := PairwiseActTheory.supportMonomialAppDataGt (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
    (pairwiseNeOnePoint hν) g (fun v => y v ⊞₂ y' v) (R + R') hs hints hp
  have E2 := PairwiseActTheory.supportMonomialAppDataGt (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
    (pairwiseNeOnePoint hν) g y' R' hy' hint' hp
  have E3 := PairwiseActTheory.supportMonomialAppDataGt (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
    (pairwiseNeOnePoint hν) g y R hy hint hp
  have L1 := lab (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (prodMulDistribHprod v).symm)
  have SubmoduleFinrankCondition := lab (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans E1Impl, E2, SubmoduleFinrankCondition.symm.trans E3] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toGaussianGeometry.subgroupEquivNatAbsEq_2 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ArtinLSeries.SqrtOneDistLeMulTheory
