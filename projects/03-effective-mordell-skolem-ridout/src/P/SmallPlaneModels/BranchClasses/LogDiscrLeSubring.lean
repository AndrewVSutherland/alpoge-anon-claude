module
public import P.SmallPlaneModels.BranchClasses.ExpLtMul
public import P.SmallPlaneModels.BranchClasses.FinInf4
public import P.SmallPlaneModels.BranchClasses.FinInf5
public import P.SmallPlaneModels.AdmissibleFamilies.ValueNeZero
public import P.SmallPlaneModels.SectionLatticeNorms.NatDegreeMonomialLeAsSumRange

@[expose] public section

noncomputable section

open NumberField Module
open Arithmetic.modularFormCard (logDiscr)

namespace Arithmetic.CurveReduction

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {J : Ω → ℝ} {d : ℕ} {s : BasisBranchData}
  {ψ φ : Type} [Finite ψ] [Finite φ]

theorem BaseClassesClassesData.logDiscrLeSubring (overInProof_24 : IdealMvPolynomialCondition_17) (hd : ∀ o, finrank ℚ (F o) = d) (hJImpl : ∀ o, 1 ≤ J o)
    (c : PivotLineConeClassesData s φ) (t : BaseClassesClassesData s φ (subringInProof_31 F J))
    (ht : ∀ o, (t.toFunAdditive (subringInProof_31.valueImpl o)).LeadingDenominatorCondition c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), logDiscr (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.toFunAdditive (subringInProof_31.valueImpl o)).cardLeN c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.toFunAdditive (subringInProof_31.valueImpl o)).cardLeN c (a v), v z ≤ Real.exp (ρ * J o)) →
      infinitePlaceMult_2 ((t.toFunAdditive (subringInProof_31.valueImpl o)).finInf c) a b < δ * J o := by
  obtain ⟨Z, hZImpl, hlift⟩ := t.subringEqP_2
  obtain ⟨t', hteqImpl⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := finiteTypeSubring hZImpl
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (subringInProof_31.valueImpl o).comp (Subring.closure Z).subtype
  have hkeyImpl : ∀ o, t.toFunAdditive (subringInProof_31.valueImpl o) = t'.toFunAdditive (T o) := fun o => by
    rw [← hteqImpl, BaseClassesClassesData.polynomialMapMapEq]
  have hcert : t'.LeadingDenominatorCondition c :=
    BaseClassesClassesData.LeadingDenominatorCondition.polynomialMonic (subringInProof_31.valueGt.subtypeGt_2 _) fun o => by
      rw [← hkeyImpl]
      exact ht o
  obtain ⟨ρ, hρ, hLamBound_4⟩ := expLtMul overInProof_24 (t'.pivotIdentity c) hcert.isUnitFinInf
    hcert.finInf_5 hd T (fun a => subringInProof_31.ringHomIffBind.1 a.1.2) hJImpl hδ
  refine ⟨ρ, hρ, fun o a b hOneLeLogDiscr hb ha => ?_⟩
  rw [hkeyImpl] at hb ha ⊢
  have hm : (t'.toFunAdditive (T o)).finInf c = fun f => T o (t'.finInf c f) := funext (t'.finInfIdentity_3 c (T o))
  rw [hm]
  refine hLamBound_4 o a b hOneLeLogDiscr (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [BaseClassesClassesData.monicCoreEq]
    exact ⟨z, hz, rfl⟩
  · rw [BaseClassesClassesData.monicCoreEq]
    exact ⟨z, hz, rfl⟩

theorem BaseClassesPairLcInvData.logDiscrLeSubring (overInProof_24 : IdealMvPolynomialCondition_17) (hT : LogConditionLeafData) (hd : ∀ o, finrank ℚ (F o) = d)
    (hJImpl : ∀ o, 1 ≤ J o) (c : PivotSecondPowerLcInvData s ψ φ) (t : BaseClassesPairLcInvData s ψ φ (subringInProof_31 F J))
    (ht : ∀ o, (t.toFunAdditive (subringInProof_31.valueImpl o)).LeadingDenominatorCondition c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → ψ ⊕ φ) (b : FinitePlace (F o) → ψ ⊕ φ),
      logDiscr (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.toFunAdditive (subringInProof_31.valueImpl o)).cardLeN c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.toFunAdditive (subringInProof_31.valueImpl o)).cardLeN c (a v), v z ≤ Real.exp (ρ * J o)) →
      infinitePlaceMult_2 ((t.toFunAdditive (subringInProof_31.valueImpl o)).finInf c) a b < δ * J o := by
  obtain ⟨Z, hZImpl, hlift⟩ := t.subringEqP_2
  obtain ⟨t', hteqImpl⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := finiteTypeSubring hZImpl
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (subringInProof_31.valueImpl o).comp (Subring.closure Z).subtype
  have hkeyImpl : ∀ o, t.toFunAdditive (subringInProof_31.valueImpl o) = t'.toFunAdditive (T o) := fun o => by
    rw [← hteqImpl, BaseClassesPairLcInvData.polynomialMapMapEq]
  have hcert : t'.LeadingDenominatorCondition c :=
    BaseClassesPairLcInvData.LeadingDenominatorCondition.polynomialMonic (subringInProof_31.valueGt.subtypeGt_2 _) fun o => by
      rw [← hkeyImpl]
      exact ht o
  obtain ⟨ρ, hρ, hLamBound_4⟩ := expLtMul overInProof_24 (t'.pivotIdentity c) hcert.isUnitFinInf
    (hcert.finInf_5 hT) hd T (fun a => subringInProof_31.ringHomIffBind.1 a.1.2) hJImpl hδ
  refine ⟨ρ, hρ, fun o a b hOneLeLogDiscr hb ha => ?_⟩
  rw [hkeyImpl] at hb ha ⊢
  have hm : (t'.toFunAdditive (T o)).finInf c = fun f => T o (t'.finInf c f) := funext (t'.finInfIdentity_3 c (T o))
  rw [hm]
  refine hLamBound_4 o a b hOneLeLogDiscr (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [BaseClassesPairLcInvData.monicCoreEq]
    exact ⟨z, hz, rfl⟩
  · rw [BaseClassesPairLcInvData.monicCoreEq]
    exact ⟨z, hz, rfl⟩

end Arithmetic.CurveReduction
