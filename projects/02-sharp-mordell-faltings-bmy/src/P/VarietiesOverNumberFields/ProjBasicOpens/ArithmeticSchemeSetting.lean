module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition
public import P.DiophantineApplications.SuperellipticHeights.LogBound

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module SchemeToBaseSpecToBaseData

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

theorem isStrictNormalCrossingsDivisor_2 (updateInProof_19 : IsRegularLocalRingPresheafCondition) (hconvInProof : AffineOpensIsRegularParameter) :
    IsStrictNormalCrossingsDivisor idealSheafData_2 :=
  fun y => ⟨updateInProof_19 y, hconvInProof y⟩

private theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private theorem logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem divPosFieldSimp (hSNC : IsStrictNormalCrossingsDivisor idealSheafData_2)
    (hRootInProof_4 : ∀ i,
      toBaseDim.ChartAffineOpensCondition idealSheafData_2 0 (dimInProof_11 i))
    (boundsInProof : NumberFieldAbcStatementCondition_7) (typCondition_2 : NumberFieldPointCondition_10) (hRootInProof_7 : PointPresheafCondition_2)
    (onePointInfty_2 : ∀ (F : Type) [Field F] [Algebra ℚ F] (P : toBaseDim.PointImpl F)
      (s : toBaseDim.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ toBaseDim.K s = coordInProof_5 →
      P.iso ((toBaseDim.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ idealSheafData_2.support)
    (hRoot : TopologicalSpaceClosedsCondition) (hRootInProof_5 : NumberFieldHeightCondition_7) (comonInProof_2 : NumberFieldAbcStatementCondition_4) :
    AbcStatementCondition_2 := by
  intro hV ε hε d
  set ε' : ℝ := ε / (1 + ε) with hε'
  have hAddIdentity_27 : (0 : ℝ) < 1 + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε hAddIdentity_27
  have hSubMemPow_2 : 1 - ε' = 1 / (1 + ε) := by rw [hε']; field_simp; ring
  obtain ⟨Z, C, hZImpl, hB⟩ :=
    hV ℚ toBaseDim idealSheafData_2 hSNC 0 1 dimInProof_11 hRootInProof_4 d ε' hε'0
  obtain ⟨f, hfm, hf⟩ := hRoot Z hZImpl
  refine ⟨max ((1 + ε) * C) (Corollaries.rangeNatDegree_4 f + Real.log 2), ?_⟩
  intro F _ _ hdegImpl x hx0 hx1
  obtain ⟨P, s, hs, hPx⟩ := typCondition_2 F x
  set L := IntermediateField.adjoin ℚ {x}
  set ξ : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ with intermediateFieldMemAdjoinSimple_2
  have hξ : algebraMap L F ξ = x := rfl
  have hValueNeZero_17 : ξ ≠ 0 := fun h => hx0 (by rw [← hξ, h, map_zero])
  have hValueEqZero_25 : ξ ≠ 1 := fun h => hx1 (by rw [← hξ, h, map_one])
  have hFinrankIdentity : AbcStatement.ht x = AbcStatement.ht ξ := by rw [← hξ]; exact Corollaries.algebraMapIdentity_10 ξ
  have hnn : 0 ≤ AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (abcStatementNonneg x) (div_nonneg (logNonneg F) (Nat.cast_nonneg _))
  have hmainImpl : AbcStatement.ht x ≤ (1 + ε) * (AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d) +
      max ((1 + ε) * C) (Corollaries.rangeNatDegree_4 f + Real.log 2) := by
    by_cases hAddLeZ : P.pt ∈ Z
    · have hr := hf L P s hs hAddLeZ
      rw [hPx] at hr
      have hb := Corollaries.logBound_60 (F := ℚ) hfm hr
      have := le_max_right ((1 + ε) * C) (Corollaries.rangeNatDegree_4 f + Real.log 2)
      nlinarith
    · have hdInProof := onePointInfty_2 L P s ξ hs hPx hValueNeZero_17 hValueEqZero_25
      obtain ⟨hy, hz⟩ := hRootInProof_7 L P s ξ hs hPx
      have algebraMapInProof_150 : finrank ℚ L ≤ d := by
        rw [← hdegImpl]
        exact LinearMap.finrank_le_finrank_of_injective
          (f := (IsScalarTower.toAlgHom ℚ L F).toLinearMap) (RingHom.injective _)
      have key := hB L algebraMapInProof_150 P hAddLeZ hdInProof ![1, ξ] ![1, ξ] hy hz
      have hc := boundsInProof L ξ hValueNeZero_17 hValueEqZero_25
      have ht := comonInProof_2 L F ξ hValueNeZero_17 hValueEqZero_25
      rw [hξ, hdegImpl] at ht
      simp only [discr_rat] at key
      have hAbsPosIdentity : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
      have hAbcStatementEqHeight : AbcStatement.ht ξ = Height.logHeight₁ ξ / finrank ℚ L := rfl
      simp only [Int.cast_one, abs_one, Real.log_one, sub_zero, Nat.cast_zero, zero_add] at key
      have hH : Height.logHeight (![1, ξ] : Fin (toBaseDim.M + 1) → L) /
          (finrank ℚ L : ℝ) = AbcStatement.ht ξ := by
        rw [hAbcStatementEqHeight]
        exact congrArg (· / (finrank ℚ L : ℝ)) (hRootInProof_5 L ξ)
      have hHImpl : Height.logHeight (![1, ξ] : Fin (1 + 1) → L) / (finrank ℚ L : ℝ) =
          AbcStatement.ht ξ := by
        rw [hAbcStatementEqHeight]
        exact congrArg (· / (finrank ℚ L : ℝ)) (hRootInProof_5 L ξ)
      rw [hH, hHImpl] at key
      have h2 : (1 - ε') * AbcStatement.ht ξ ≤ AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d + C := by
        linarith
      rw [hSubMemPow_2] at h2
      have h3 : AbcStatement.ht ξ ≤ (1 + ε) * (AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d + C) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hAddIdentity_27] at h2
        linarith
      have := le_max_left ((1 + ε) * C) (Corollaries.rangeNatDegree_4 f + Real.log 2)
      nlinarith
  exact hmainImpl

theorem arithmeticSchemeSetting_12 (s₁ : PolynomialAlgebraMapCondition) (s₂ : ArithmeticSchemeSettingCondition_6)
    (s₃ : ArithmeticSchemeSettingCondition_13) (s₄ : ArithmeticSchemeSettingCondition_5)
    (s₅ : ArithmeticSchemeSettingCondition_14) (s₆ : DimCondition_6)
    (s₇ : ArithmeticSchemeSettingCondition_10) (s₈ : ArithmeticSchemeSettingCondition_12)
    (hRootInProof_22 : ArithmeticSchemeSettingCondition_9) (hRootInProof_23 : PointPresheafCondition_2) (hRootInProof_19 : PointPresheafCondition)
    (s₁₂ : ArithmeticSchemeSettingCondition_11) (hRootInProof_21 : NumberFieldHeightCondition_7) (hRootInProof_20 : NumberFieldAbcStatementCondition_4) :
    AbcStatementCondition_2 :=
  have hEqImpl : IdealIdealCondition := s₄ (s₃ s₁)
  divPosFieldSimp (isStrictNormalCrossingsDivisor_2 (s₂ s₁) (s₅ s₁ hEqImpl)) (s₆ hEqImpl)
    (s₈ (s₇ hEqImpl)) (hRootInProof_22 s₁) hRootInProof_23 (hRootInProof_19 hEqImpl) (s₁₂ s₁) hRootInProof_21 hRootInProof_20

end Arithmetic.V.SchemeSetting
