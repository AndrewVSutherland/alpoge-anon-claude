module
public import P.LogMeasureWeights.InterlacedWeightRecursion.LamKPos
public import P.LogMeasureWeights.InterlacedWeightRecursion.MinEqLeftLe
public import P.LogMeasureWeights.InterlacedWeightRecursion.RangeMeasurePrime
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.InterlacedWeightRecursion.DistLeLog
public import P.GaloisReductionEstimates.UniformModularVariables.MeasurableConditionSpanRange
public import P.LogMeasureWeights.InterlacedWeightRecursion.HuDist
public import P.LogMeasureWeights.InterlacedWeightRecursion.ToNNRealEqLam
public import P.LogMeasureWeights.InterlacedWeightRecursion.MvPolynomial
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CastEqValMeasurableZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} {n : ℕ}

theorem coneEqLam_2 (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ToNNRealZeroKPosTheory.LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ windowRange p) :
    Cone.minInProof_4 (ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem t lam e om n) (ToNNRealZeroKPosTheory.subringMvPowerSeries_2 t lam e om n) i μ =
      (ToNNRealZeroKPosTheory.lamInProof_10 t lam e om n + (1 / 2 : ℝ≥0) • Cone.coneInProof_2 (n + 1) 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := ToNNRealZeroKPosTheory.orderReductionHypothesesCoeffGt h hμ0
  have hn : 1 ≤ n := by
    have h1 := h.hNBound
    have h2 : 0 < 1 / (2 * e) := by have := h.valuePos; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply NNReal.eq
  rcases i with _ | m
  · obtain ⟨-, -, h3, h4⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ0 0
    simp only [Cone.minInProof_4, Pi.add_apply, Pi.smul_apply, Cone.coneInProof_2, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, h4 (Nat.zero_le _), (h3 hn).2.2.1, (Nat.succ_pos n), ↓reduceIte]
    simp [SpaceIsCompactCondition.minInProof_2]
  · obtain ⟨-, -, h3, h4⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ0 (m + 1)
    obtain ⟨-, -, h3Impl, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ0 m
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · have hm : m < n := by omega
      simp only [Cone.minInProof_4, Pi.add_apply, Pi.smul_apply, Cone.coneInProof_2, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 hlt.le, (h3Impl hm).2.2.2.2, (h3 hlt).2.2.1,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      simp [SpaceIsCompactCondition.minInProof_2, SpaceIsCompactCondition.eNNRealLeBall]
    · have hm : m < n := by omega
      have hx := SpaceIsCompactCondition.valuePosEq hy
      have hu : ToNNRealZeroKPosTheory.lamInProof_10 t lam e om n (m + 1) μ = 0 := by
        simp [ToNNRealZeroKPosTheory.lamInProof_10, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, heq]
      simp only [Cone.minInProof_4, Pi.add_apply, Pi.smul_apply, Cone.coneInProof_2, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 heq.le, (h3Impl hm).2.2.2.2, hu,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      have hx' : SpaceIsCompactCondition.minInProof_2 e (ToNNRealZeroKPosTheory.coeffGt t μ) (ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ) (ToNNRealZeroKPosTheory.iioIffEval om μ) n (m + 1) = 1 / 2 := by
        rw [heq]; exact hx
      simp only [SpaceIsCompactCondition.minInProof_2, SpaceIsCompactCondition.eNNRealLeBall] at hx'
      convert hx' using 1 <;> norm_num
    · have ha : ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem t lam e om n (m + 1) μ = 0 := by
        simp [ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ m + 1 ≤ n by omega]
      have hu : ToNNRealZeroKPosTheory.lamInProof_10 t lam e om n (m + 1) μ = 0 := by
        simp [ToNNRealZeroKPosTheory.lamInProof_10, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ m + 1 < n by omega]
      simp [Cone.minInProof_4, Cone.coneInProof_2, ha, hu, show ¬ m + 1 < n + 1 by omega]

theorem coneEqLam (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ToNNRealZeroKPosTheory.LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ windowRange p) :
    Cone.maxInProof_33 (ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem t lam e om n) (ToNNRealZeroKPosTheory.subringMvPowerSeries_2 t lam e om n) i μ =
      (ToNNRealZeroKPosTheory.lamInProof_11 t lam e om n + (1 / 2 : ℝ≥0) • Cone.coneInProof_2 n 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  apply NNReal.eq
  rcases lt_or_ge i n with hlt | hgeImpl
  · obtain ⟨-, -, h3, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ0 i
    obtain ⟨-, -, -, h4⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ0 (i + 1)
    simp only [Cone.maxInProof_33, Pi.add_apply, Pi.smul_apply, Cone.coneInProof_2, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_div, h4 (by omega), (h3 hlt).2.2.2.2, (h3 hlt).2.2.2.1,
      hlt, ↓reduceIte]
    simp [SpaceIsCompactCondition.spanUniv_5, SpaceIsCompactCondition.eNNRealLeBall]
  · have ha : ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem t lam e om n (i + 1) μ = 0 := by
      simp [ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ i + 1 ≤ n by omega]
    have hc : ToNNRealZeroKPosTheory.subringMvPowerSeries_2 t lam e om n i μ = 0 := by
      simp [ToNNRealZeroKPosTheory.subringMvPowerSeries_2, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ i < n by omega]
    have hu : ToNNRealZeroKPosTheory.lamInProof_11 t lam e om n i μ = 0 := by
      simp [ToNNRealZeroKPosTheory.lamInProof_11, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ i < n by omega]
    simp [Cone.maxInProof_33, Cone.coneInProof_2, ha, hc, hu, show ¬ i < n by omega]

theorem measurableCondition_46 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) : MeasurableCondition (n + 1) a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (by omega)⟩

theorem measurableCondition_7 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition m a) (t : ℝ≥0) : MeasurableCondition m (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hanti i μ
  · simp [hz i hi]

theorem measurableConditionCone {m j : ℕ} (hj : j ≤ m) : MeasurableCondition m (Cone.coneInProof_2 j 1) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Cone.coneInProof_2]; split_ifs <;> exact measurable_const
  · simp only [Cone.coneInProof_2]; split_ifs <;> simp
  · simp only [Cone.coneInProof_2]; split_ifs with h1 h2 <;> simp; omega
  · simp [Cone.coneInProof_2, show ¬ i < j by omega]

theorem lamBound_39 (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ToNNRealZeroKPosTheory.LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) (m : ℕ) (μ : ℝ) (hμ : μ ∈ windowRange p) :
    ToNNRealZeroKPosTheory.lamInProof_11 t lam e om n m μ ≤ ToNNRealZeroKPosTheory.lamInProof_10 t lam e om n m μ ∧
      ToNNRealZeroKPosTheory.lamInProof_10 t lam e om n (m + 1) μ ≤ ToNNRealZeroKPosTheory.lamInProof_11 t lam e om n m μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := ToNNRealZeroKPosTheory.orderReductionHypothesesCoeffGt h hμ0
  rcases lt_or_ge m n with hm | hm
  · obtain ⟨-, -, h3, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ0 m
    have hpi := SpaceIsCompactCondition.addBound_57 hy m hm
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, (h3 hm).2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.1]
    · rcases lt_or_ge (m + 1) n with hm' | hm'
      · obtain ⟨-, -, h3Impl, -⟩ := ToNNRealZeroKPosTheory.lamEqCoeffGt h hμ0 (m + 1)
        rw [← NNReal.coe_le_coe, (h3Impl hm').2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.2]
      · have hu : ToNNRealZeroKPosTheory.lamInProof_10 t lam e om n (m + 1) μ = 0 := by
          simp [ToNNRealZeroKPosTheory.lamInProof_10, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ m + 1 < n by omega]
        rw [hu]; simp
  · have hu : ∀ j, n ≤ j → ToNNRealZeroKPosTheory.lamInProof_10 t lam e om n j μ = 0 := fun j hj => by
      simp [ToNNRealZeroKPosTheory.lamInProof_10, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ j < n by omega]
    have hvImpl : ToNNRealZeroKPosTheory.lamInProof_11 t lam e om n m μ = 0 := by
      simp [ToNNRealZeroKPosTheory.lamInProof_11, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ0, show ¬ m < n by omega]
    rw [hu m hm, hu (m + 1) (by omega), hvImpl]; exact ⟨le_rfl, le_rfl⟩

theorem midIdentity_15 [Fact p.Prime] {W : ResidueGaussianGeometry p} (x y : W.M.F) : IsCompleteCAT0.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  simp only [box, smul_smul]
  norm_num

open ToNNRealZeroKPosTheory in
theorem midEqCone [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) {v : ℤ} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)}
    (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))}
    {R R' : MixedSampleSpace → ρ} (hu : IsUniformLocal fun o => (E₁ o, E₂ o, R o, R' o))
    (hZModIdentity_2 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o)
    (hZModIdentity : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_136 o) :
    IsCompleteCAT0.mid ((spanRange S (n + 1) (mvPolynomialInlIdentityMem t lam e om n) E₁ ⊞₂ spanRange S (n + 1) (subringMvPowerSeries_2 t lam e om n) E₂) ⊞₂ entropyFiltration W R)
        ((spanRange S (n + 1) (mvPolynomialInlIdentityMem t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
          spanRange S (n + 1) (subringMvPowerSeries_2 t lam e om n) E₂) ⊞₂ entropyFiltration W R') =
      Cone.labSpanRange S n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • entropyFiltration W (fun o => (E₁ o, submoduleZMod_136 o, R o, R' o)) := by
  classical
  obtain ⟨hX, hY, hc, ha⟩ := measurableConditionLam_2 h
  have hn : n ≠ 0 := by
    have h1 := h.hNBound
    have h2 : 0 < 1 / (2 * e) := by have := h.valuePos; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  have hPowIdentity_10 : IsUniformLocal (pairVariables E₁ (pairVariables E₂ (pairVariables R R'))) := hu
  obtain ⟨hCoeffMemExpBound, hrestImpl, hi1⟩ := indepIff.1 hPowIdentity_10
  obtain ⟨monicInProof_35, hCardLeR, hi2Impl⟩ := indepIff.1 hrestImpl
  obtain ⟨hR, hR', hDivXIdentity⟩ := indepIff.1 hCardLeR
  have hByIdentity_180 : IsUniformLocal (pairVariables (pairVariables E₁ E₂) (pairVariables R R')) := by
    have := hPowIdentity_10.comp (uniqueApplySymmApply (Equiv.prodAssoc _ _ _).symm)
    convert this using 1
    funext ω; rfl
  obtain ⟨hSqrt, -, hIndepIff_22⟩ := indepIff.1 hByIdentity_180
  have hi12 : Indep E₁ E₂ := (indepIff.1 hSqrt).2.2
  obtain ⟨hShiftZMod, hShiftZMod_2⟩ := ENNRealIsDenseTheory.shift (f := fun o => (p : ZMod (p ^ (n + 1))) * E₂ o) hCoeffMemExpBound hi12
    (fun ω ω' hω => by simp only [hω])
  have hF : IsUniformLocal fun ω (α : Fin 2) => (![E₁, E₂] α) ω := by
    have := hSqrt.comp (uniqueApplySymmApply (finTwoArrowEquiv (ZMod (p ^ (n + 1)))).symm)
    convert this using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, coneInProof_45, hmem, hN, -⟩ := S.matrixEqZero_5 (E := ![E₁, E₂]) hF
  have hLocEqBy_6 : IsDeterminedBy (fun ω (α : Fin 2) => (![E₁, E₂] α) ω) (pairVariables E₁ E₂) := by
    intro ω ω' hω
    simp only [pairVariables, Prod.mk.injEq] at hω
    funext α
    fin_cases α <;> simp [hω.1, hω.2]
  have hNlt : ∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer (pairVariables E₁ E₂) x := fun x hx => ⟨(hN x hx).1, (hN x hx).2.mono hLocEqBy_6⟩
  have m1 : ∀ s, MeasurableCondition (n + 1) s → spanRange S (n + 1) s E₁ ∈ ℒ := fun s hs => hmem 0 _ (Cone.coneSpanRange S hs)
  have prodEqMul : ∀ s, MeasurableCondition (n + 1) s → spanRange S (n + 1) s E₂ ∈ ℒ := fun s hs => hmem 1 _ (Cone.coneSpanRange S hs)
  have hf1 : IsDeterminedBy E₁ (pairVariables E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hf2 : IsDeterminedBy E₂ (pairVariables E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hfp : IsDeterminedBy (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) (pairVariables E₁ E₂) :=
    fun ω ω' hω => by
      simp only [pairVariables, Prod.mk.injEq] at hω
      simp only [hω.1, hω.2]
  have hfR : IsDeterminedBy R (pairVariables R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hInjEqIdentity : IsDeterminedBy R' (pairVariables R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hc1 := measurableCondition_46 hc
  have hX1 := measurableCondition_46 hX
  have hHahnSeriesIdentity := measurableCondition_46 hY
  have hB1 : MeasurableCondition (n + 1) (Cone.coneInProof_2 (n + 1) 1) :=
    measurableConditionCone le_rfl
  have hB2 : MeasurableCondition (n + 1) (Cone.coneInProof_2 n 1) :=
    measurableConditionCone n.le_succ
  set a := mvPolynomialInlIdentityMem t lam e om n with mvPowerSeriesSlice
  set c := subringMvPowerSeries_2 t lam e om n with submoduleInProof_696
  set submoduleZMod_145 : MixedSampleSpace → ZMod (p ^ (n + 1)) := fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o with submoduleZMod_143
  set A := spanRange S (n + 1) a E₁ with toFinsetInProof_2
  set C := spanRange S (n + 1) c E₂ with hvalidInProof
  set A' := spanRange S (n + 1) a submoduleZMod_145 with adjoinInProof_16
  have gAImpl := (S.coneMatrixCondition hCoeffMemExpBound).2 _ (Cone.coneSpanRange S (E := E₁) ha)
  have maxInProof_7 := (S.coneMatrixCondition monicInProof_35).2 _ (Cone.coneSpanRange S (E := E₂) hc1)
  have hSubEqPolynomial := (S.coneMatrixCondition hShiftZMod).2 _ (Cone.coneSpanRange S (E := submoduleZMod_145) ha)
  have hConeIdentity_2 := Cone.midEqSpanRange S ha hc hSqrt 1 1
  have hsh : (fun ω => ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₁ ω +
      (p : ZMod (p ^ (n + 1))) * ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₂ ω) = submoduleZMod_145 := by
    funext ω; simp [submoduleZMod_143]
  rw [hsh] at hConeIdentity_2
  set X := A ⊞₂ C with logInProof_180
  set X' := A' ⊞₂ C with coneInProof_54
  have absoluteValueInProof_13 : spanRange S (n + 1) (Cone.minInProof_4 a c) E₁ =
      spanRange S (n + 1) (lamInProof_10 t lam e om n) E₁ ⊞₂ (1 / 2 : ℝ≥0) • spanRange S (n + 1) (Cone.coneInProof_2 (n + 1) 1) E₁ := by
    rw [Cone.spanRangeIdentity_7 S (fun i μ hμ => coneEqLam_2 hW h i μ hμ), Cone.addEqCastAdd S hX1 (measurableCondition_7 hB1 _) hCoeffMemExpBound,
      Cone.matrixMatrixMembershipMem S hB1 _ hCoeffMemExpBound]
  have hPCImpl : spanRange S (n + 1) (Cone.maxInProof_33 a c) E₂ =
      spanRange S (n + 1) (lamInProof_11 t lam e om n) E₂ ⊞₂ (1 / 2 : ℝ≥0) • spanRange S (n + 1) (Cone.coneInProof_2 n 1) E₂ := by
    rw [Cone.spanRangeIdentity_7 S (fun i μ hμ => coneEqLam hW h i μ hμ), Cone.addEqCastAdd S hHahnSeriesIdentity (measurableCondition_7 hB2 _) monicInProof_35,
      Cone.matrixMatrixMembershipMem S hB2 _ monicInProof_35]
  set argInProof_3 := spanRange S (n + 1) (lamInProof_10 t lam e om n) E₁ with argSpanRange
  set uLiftPlace := spanRange S (n + 1) (lamInProof_11 t lam e om n) E₂ with spanRangeLam_3
  set B₁ := spanRange S (n + 1) (Cone.coneInProof_2 (n + 1) 1) E₁ with hfbijInProof
  set B₂ := spanRange S (n + 1) (Cone.coneInProof_2 n 1) E₂ with spanRangeCone
  have hMvPolynomialEqMemUnionRight := m1 _ hX1
  have hCone_4 := prodEqMul _ hHahnSeriesIdentity
  have hSmulIdentity_9 := coneInProof_45.smul (1 / 2) _ (m1 _ hB1)
  have hSmulIdentity_6 := coneInProof_45.smul (1 / 2) _ (prodEqMul _ hB2)
  have hArgIdentity_4 : (argInProof_3 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (uLiftPlace ⊞₂ (1 / 2 : ℝ≥0) • B₂) ∈ ℒ :=
    coneInProof_45.box _ (coneInProof_45.box _ hMvPolynomialEqMemUnionRight _ hSmulIdentity_9) _ (coneInProof_45.box _ hCone_4 _ hSmulIdentity_6)
  have fMemRange : IsFixedByStabilizer (pairVariables R R') (entropyFiltration W R) := (submoduleMatrix_3 hR.1).mono hfR
  have hSubmoduleMatrixIdentity_24 : IsFixedByStabilizer (pairVariables R R') (entropyFiltration W R') := (submoduleMatrix_3 hR'.1).mono hInjEqIdentity
  have hSubmodule_3 := fun {Γ : Type} (Z : MixedSampleSpace → Γ) => (submoduleMatrixIsClosed (X := W.M.F) Z).1
  have toExtInProof : IsPolarToInvariants X := (polynomialIffMatrixCondition hi12 gAImpl.1 gAImpl.2 maxInProof_7.2).2 maxInProof_7.1
  have hDerivInProof : IsPolarToInvariants X' := (polynomialIffMatrixCondition hShiftZMod_2 hSubEqPolynomial.1 hSubEqPolynomial.2 maxInProof_7.2).2 maxInProof_7.1
  have xMembership_2 : IsFixedByStabilizer (pairVariables E₁ E₂) X := (hSubmodule_3 _).box _ (gAImpl.2.mono hf1) _ (maxInProof_7.2.mono hf2)
  have hSubmoduleMatrixEqBox_4 : IsFixedByStabilizer (pairVariables E₁ E₂) X' := (hSubmodule_3 _).box _ (hSubEqPolynomial.2.mono hfp) _ (maxInProof_7.2.mono hf2)
  have hMatrixConditionEqBy_5 : IsPolarToInvariants (X ⊞₂ X') := by
    have e2 : X ⊞₂ X' = (2 : ℝ≥0) • IsCompleteCAT0.mid X X' := rfl
    rw [e2, hConeIdentity_2, absoluteValueInProof_13, hPCImpl]
    exact (hN _ hArgIdentity_4).1.smul 2
  have key2Impl := (distIdentity_2 hIndepIff_22 toExtInProof hDerivInProof hMatrixConditionEqBy_5 xMembership_2 hSubmoduleMatrixEqBox_4 fMemRange hSubmoduleMatrixIdentity_24).2.2
  have hL : IsCompleteCAT0.mid ((spanRange S (n + 1) (mvPolynomialInlIdentityMem t lam e om n) E₁ ⊞₂ spanRange S (n + 1) (subringMvPowerSeries_2 t lam e om n) E₂) ⊞₂ entropyFiltration W R)
      ((spanRange S (n + 1) (mvPolynomialInlIdentityMem t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
        spanRange S (n + 1) (subringMvPowerSeries_2 t lam e om n) E₂) ⊞₂ entropyFiltration W R') =
      ((argInProof_3 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (uLiftPlace ⊞₂ (1 / 2 : ℝ≥0) • B₂)) ⊞₂
        ((1 / 2 : ℝ≥0) • entropyFiltration W R ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W R') := by
    show IsCompleteCAT0.mid (X ⊞₂ entropyFiltration W R) (X' ⊞₂ entropyFiltration W R') = _
    rw [midIdentity_15, key2Impl, boxIdentity, ← midIdentity_15, hConeIdentity_2, absoluteValueInProof_13, hPCImpl, boxIdentity]
  have basisInProof_18 : lowDigits p n ∘ E₁ = fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o := funext hZModIdentity_2
  have hPolynomialIdentityIdentity_13 : lowDigits p n ∘ E₂ = submoduleZMod_136 := funext hZModIdentity
  have hPolynomialIdentityIdentity_11 : lowDigits p (n + 1) ∘ E₁ = E₁ := by funext o; simp [lowDigits]
  have hSpanRangeEqArg : spanRange S n (lamInProof_10 t lam e om n) (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) = argInProof_3 := by
    rw [← basisInProof_18, argSpanRange, (Cone.submoduleMatrixEqSpanRange S hX n.le_succ hCoeffMemExpBound).2]
  have hSpanRangeIdentity_7 : spanRange S n (lamInProof_11 t lam e om n) submoduleZMod_136 = uLiftPlace := by
    rw [← hPolynomialIdentityIdentity_13, spanRangeLam_3, (Cone.submoduleMatrixEqSpanRange S hY n.le_succ monicInProof_35).2]
  have hConeIdentity_5 : entropyFiltration W E₁ = B₁ := by rw [hfbijInProof, Cone.tendstoGtSingle S hW le_rfl hCoeffMemExpBound, hPolynomialIdentityIdentity_11]
  have hConeIdentity_14 : entropyFiltration W submoduleZMod_136 = B₂ := by rw [spanRangeCone, Cone.tendstoGtSingle S hW n.le_succ monicInProof_35, hPolynomialIdentityIdentity_13]
  have hframe : Cone.MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) submoduleZMod_136 := by
    refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two]
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two]
    · have hd : p ∣ p ^ n := dvd_pow_self p hn
      simp only [digitAt, pow_zero, Nat.div_one]
      simp only [onePointZMod, Units.val_one, one_mul]
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add hd, ZMod.cast_add hd, ZMod.cast_mul hd,
        ZMod.cast_mul hd, ZMod.cast_intCast hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  have hLogBound_36 : Cone.labSpanRange S n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) =
      argInProof_3 ⊞₂ uLiftPlace := by
    rw [Cone.spanRangeIdentity_6 S hX hY (fun m μ hμ => lamBound_39 hW h m μ hμ) toNNRealInProof_27 hframe, hSpanRangeEqArg, hSpanRangeIdentity_7]
  have hCone_3 : IsDeterminedBy (pairVariables submoduleZMod_136 (pairVariables R R')) (pairVariables E₂ (pairVariables R R')) := fun ω ω' hω => by
    simp only [pairVariables, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, hω.2⟩
    rw [← hZModIdentity, ← hZModIdentity, hω.1]
  have hIABound : Indep E₁ (pairVariables submoduleZMod_136 (pairVariables R R')) := hi1.mono (fun ω ω' h => h) hCone_3
  have hiB : Indep submoduleZMod_136 (pairVariables R R') :=
    hi2Impl.mono (fun ω ω' hω => by rw [← hZModIdentity, ← hZModIdentity, hω]) (fun ω ω' h => h)
  have frameCondition_2 : entropyFiltration W (fun o => (E₁ o, submoduleZMod_136 o, R o, R' o)) = B₁ ⊞₂ (B₂ ⊞₂ (entropyFiltration W R ⊞₂ entropyFiltration W R')) := by
    rw [show (fun o => (E₁ o, submoduleZMod_136 o, R o, R' o)) = pairVariables E₁ (pairVariables submoduleZMod_136 (pairVariables R R')) from rfl,
      (entropyFiltration_pair_and_orthogonal_of_indep hIABound).1, (entropyFiltration_pair_and_orthogonal_of_indep hiB).1, (entropyFiltration_pair_and_orthogonal_of_indep hDivXIdentity).1, hConeIdentity_5, hConeIdentity_14]
  have hSubmoduleMatrixIdentity_31 : IsFixedByStabilizer E₁ ((1 / 2 : ℝ≥0) • B₁) :=
    (hSubmodule_3 _).smul _ _ ((S.coneMatrixCondition hCoeffMemExpBound).2 _ (Cone.coneSpanRange S (E := E₁) hB1)).2
  have hSubmoduleMatrixIdentity_29 : IsFixedByStabilizer (pairVariables E₂ (pairVariables R R')) ((1 / 2 : ℝ≥0) • B₂) :=
    ((hSubmodule_3 _).smul _ _ ((S.coneMatrixCondition monicInProof_35).2 _ (Cone.coneSpanRange S (E := E₂) hB2)).2 : IsFixedByStabilizer E₂ _).mono
      (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1)
  set G := (1 / 2 : ℝ≥0) • entropyFiltration W R ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W R' with circleMapInProof_7
  have hSubmoduleMatrixEqBox_3 : IsFixedByStabilizer (pairVariables R R') G := (hSubmodule_3 _).box _ ((hSubmodule_3 _).smul _ _ fMemRange) _ ((hSubmodule_3 _).smul _ _ hSubmoduleMatrixIdentity_24)
  have hSubmoduleMatrixEqMono_4 : IsFixedByStabilizer (pairVariables E₂ (pairVariables R R')) G := hSubmoduleMatrixEqBox_3.mono (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2)
  have hR3 := (distIdentity_3 hi1 (hN _ hSmulIdentity_9).1 hSubmoduleMatrixIdentity_31 hSubmoduleMatrixIdentity_29 hSubmoduleMatrixEqMono_4).2
  have hComputableIdentity_2 : (1 / 2 : ℝ≥0) • entropyFiltration W (fun o => (E₁ o, submoduleZMod_136 o, R o, R' o)) =
      ((1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂) ⊞₂ G := by
    rw [frameCondition_2, boxIdentity, boxIdentity, boxIdentity, hR3]
  have hcomm := coneInProof_45.elimBoxEq_2 hMvPolynomialEqMemUnionRight hSmulIdentity_9 hCone_4 hSmulIdentity_6
  have mU : argInProof_3 ⊞₂ uLiftPlace ∈ ℒ := coneInProof_45.box _ hMvPolynomialEqMemUnionRight _ hCone_4
  have rangeIff_2 : (1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂ ∈ ℒ := coneInProof_45.box _ hSmulIdentity_9 _ hSmulIdentity_6
  have hfin := (distIdentity_2 hIndepIff_22 (hNlt _ mU).1 (hNlt _ rangeIff_2).1 (hNlt _ (coneInProof_45.box _ mU _ rangeIff_2)).1 (hNlt _ mU).2
    (hNlt _ rangeIff_2).2 (hSubmodule_3 _).zero hSubmoduleMatrixEqBox_3).2.2
  rw [boxEqTop, xIdentity] at hfin
  rw [hL, hcomm, hLogBound_36, hComputableIdentity_2, hfin]


end ZeroFreeHalfPlane.CastEqValMeasurableZeroTheory
