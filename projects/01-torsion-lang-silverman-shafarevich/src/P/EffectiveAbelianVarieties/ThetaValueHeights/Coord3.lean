import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Sound
import P.EffectiveAbelianVarieties.RationalPeriodLattices.FactorialFunProp
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ExistsAlgebraMapAlgebraicNumbers
import P.EffectiveAbelianVarieties.CoordinateChartHeights.Default

namespace ExplicitAbelianVarieties.ThetaHeights.GroundNumberFieldCondition_9

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module CategoryTheory AlgebraicGeometry SubgroupRingAutMatrixActionData Filter MonObj
open AbelianSetting (Ground AbelianVariety)
open AbelianSetting.AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {m : ℕ}

theorem mvPolynomialNeEqn [NumberField K] (A : AbelianVariety K) : ∃ m, Nonempty (A.Charts m) := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, h⟩ := factorialDvdMulRight.2 K A.abelianVariety_4.grpProper_3 ε
  obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
  exact ⟨m, ⟨⟨X.valuationConditionIff.1, X.valuationConditionIff.2, X.valuationConditionIff.3, X.valuationConditionIff.4, X.valuationConditionIff.5, X.valuationConditionIff.6, X.valuationConditionIff.7, X.valuationConditionIff.8⟩⟩⟩

theorem submoduleInclusion_5 (P : A.AlgOfSizeQuotOfSizeCondition) : submoduleInProof_229 P ⊆ submoduleInProof_155 P := by
  rintro _ ⟨j, rfl⟩
  have := A.proper
  have := A.integral
  have : IsCommMonObj A.toGrp.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  refine ⟨(𝟙 A.toGrp) ^ j, ?_⟩
  show P ≫ ((𝟙 A.toGrp) ^ j).hom.hom = P ^ j
  rw [Grp.Hom.hom_hom_zpow, GrpObj.comp_zpow]
  rfl

def coordImpl (X : A.Charts m) : OverSpecOpensData A.X (Fin m) := ⟨X.1, X.2, X.3, X.4, X.5, X.6, X.7, X.8⟩

theorem cDistinct_13 {X : A.Charts m} {P : A.AlgOfSizeQuotOfSizeCondition} {y y' : Fin m → K}
    (hy : X.DomainValueCondition P y) (hy' : X.DomainValueCondition P y') : ∃ c : K, c ≠ 0 ∧ y = c • y' := by
  obtain ⟨j, h₁, h₂, h₃⟩ := hy'
  obtain ⟨i, g₁, g₂, g₃⟩ := hy
  have leftInvSourceEq : (coordImpl X).IsHomogeneousCoordsOf P.left y := ⟨i, g₁, g₂.isUnit, g₃⟩
  obtain ⟨u, e⟩ := OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl (coordImpl X) leftInvSourceEq j
  have unit := u.1 h₁
  refine ⟨y j / y' j, div_ne_zero unit.ne_zero h₂, funext fun l => ?_⟩
  rw [e unit l, Pi.smul_apply, smul_eq_mul, h₃ l, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ h₂]
  rfl

theorem existsCoordNeZero (X : A.Charts m) (P : A.AlgOfSizeQuotOfSizeCondition) : ∃ y, X.DomainValueCondition P y := by
  obtain ⟨y, j, h₁, h₂, h₃⟩ := (coordImpl X).existsRelativeInequalityAt P.left
  exact ⟨y, j, h₁, h₂.ne_zero, h₃⟩

theorem heightEqLogHeight [NumberField K] (X : A.Charts m) {P : A.AlgOfSizeQuotOfSizeCondition} {y : Fin m → K}
    (hy : X.DomainValueCondition P y) : X.heightImpl P = logHeight y / finrank ℚ K := by
  have : {t | ∃ y', X.DomainValueCondition P y' ∧ t = logHeight y' / finrank ℚ K} = {logHeight y / finrank ℚ K} := by
    ext t
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨c, c₀, rfl⟩ := cDistinct_13 hy' hy
      rw [Set.mem_singleton_iff, logHeight_smul_eq_logHeight _ c₀]
    · rintro rfl
      exact ⟨y, hy, rfl⟩
  rw [Charts.heightImpl, this, csInf_singleton]

theorem abelianSettingGtTrue : AbelianSetting.GroundNumberFieldCondition_6 1 fun A => ∃ P : A.AlgOfSizeQuotOfSizeCondition, IsDense (submoduleInProof_229 P) := by
  obtain ⟨K, _, A, σ, m, X, P, hP⟩ := defaultInProof 16 (by decide) dvd_rfl
  refine ⟨K, ‹_›, ⟨Grp.mk A.X, A.proper, A.integral⟩, X.dim_eq, P.hom, fun O hO => ?_⟩
  obtain ⟨j, hj⟩ := hP O hO
  refine ⟨_, ⟨(j : ℤ), rfl⟩, ?_⟩
  show ⊤ ≤ (P.hom ^ (j : ℤ)).left ⁻¹ᵁ O
  rw [zpow_natCast]
  exact hj

end ExplicitAbelianVarieties.ThetaHeights.GroundNumberFieldCondition_9
