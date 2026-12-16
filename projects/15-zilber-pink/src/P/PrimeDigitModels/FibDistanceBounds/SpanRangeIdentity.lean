module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SpanRangeLam
public import P.LogMeasureWeights.WeightFamilyBounds.SpanRangeLePow
public import P.LogMeasureWeights.WeightFamilyBounds.ReduceIteTop

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)

namespace SubmoduleZModFinLamData

variable {n : ℕ} {v : ℤ} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {I₀ : Finset MixedAlphabetIndex} {L L' : MixedSampleSpace → ℤ} {η : ℝ}

open TsubLeTsubRightDivLtIffLtMulTheory

omit [W.IsDense] in
private theorem zModGt_66 (AlgebraicNumbersMatrixIntermediate : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) :
    IsUniformLocal (fun o => (((AlgebraicNumbersMatrixIntermediate.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((AlgebraicNumbersMatrixIntermediate.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (submoduleZMod_136 o, zMod_60 p n (AlgebraicNumbersMatrixIntermediate.E₁ o), AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)) := by
  have hU : IsUniformLocal (pairVariables AlgebraicNumbersMatrixIntermediate.E₁ fun o => (AlgebraicNumbersMatrixIntermediate.E₂ o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)) := AlgebraicNumbersMatrixIntermediate.valuationIdentity_2
  obtain ⟨hE1, -, hind⟩ := indepIff.1 hU
  have pairInProof_27 : IsUniformLocal (pairVariables (fun o => (((AlgebraicNumbersMatrixIntermediate.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zMod_60 p n (AlgebraicNumbersMatrixIntermediate.E₁ o)) :=
    ExportDependsOnTheory.submoduleIndep hE1 (zMod_101 p n)
  obtain ⟨hrlImpl, -, hrtImpl⟩ := indepIff.1 pairInProof_27
  have hY : Indep (fun o => (AlgebraicNumbersMatrixIntermediate.E₂ o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o))
      (pairVariables (fun o => (((AlgebraicNumbersMatrixIntermediate.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zMod_60 p n (AlgebraicNumbersMatrixIntermediate.E₁ o)) :=
    hind.symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' h => by simp [pairVariables, h]
  have h3 := (Indep.elimInProof hY hrtImpl).2
  refine ⟨hrlImpl, h3.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' h => ?_⟩
  simp only [pairVariables, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω, ← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω', h1]

private theorem matrixIdentity_815 (AlgebraicNumbersMatrixIntermediate : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (c : ZMod (p ^ n)) :
    conePairing (entropyFiltration W fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)) (spanRange IsSymmSubCondition n a fun o => submoduleZMod_135 o + c * submoduleZMod_136 o) =
      eNNRealLeMetric p n a := by
  obtain ⟨hrlImpl, hI⟩ := zModGt_66 AlgebraicNumbersMatrixIntermediate
  set Z := fun o => (submoduleZMod_136 o, zMod_60 p n (AlgebraicNumbersMatrixIntermediate.E₁ o), AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o) with hZImpl
  have hsh := Indep.mvPolynomialDvdAeval hrlImpl hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((AlgebraicNumbersMatrixIntermediate.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => submoduleZMod_135 o + c * submoduleZMod_136 o := by
    funext ω
    simp only [Equiv.coe_addRight, hZImpl, AlgebraicNumbersMatrixIntermediate.hZModIdentity_2 ω]
    ring
  rw [hL] at hsh
  have hF : entropyFiltration W (fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)) =
      entropyFiltration W (pairVariables (fun o => submoduleZMod_135 o + c * submoduleZMod_136 o) Z) := by
    apply leAntisymmSetoidBoundEq
    · intro ω ω' h
      simp only [pairVariables, hZImpl, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : submoduleZMod_135 ω = submoduleZMod_135 ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((AlgebraicNumbersMatrixIntermediate.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((AlgebraicNumbersMatrixIntermediate.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [AlgebraicNumbersMatrixIntermediate.hZModIdentity_2, AlgebraicNumbersMatrixIntermediate.hZModIdentity_2, e1, h2]
      simp only [xEqY_16 e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : submoduleZMod_135 ω = submoduleZMod_135 ω' := by
        have a1 := AlgebraicNumbersMatrixIntermediate.hZModIdentity_2 ω
        have a2 := AlgebraicNumbersMatrixIntermediate.hZModIdentity_2 ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [pairVariables, hZImpl, e1, h1, h2, h3, h4]
  rw [hF]
  exact matrixIdentity_72 IsSymmSubCondition ha hsh.1 hsh.2

private theorem matrixIdentity_746 (AlgebraicNumbersMatrixIntermediate : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136))
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) :
    conePairing (entropyFiltration W fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)) (spanRange IsSymmSubCondition n a submoduleZMod_136) = eNNRealLeMetric p n a := by
  have hU : IsUniformLocal (pairVariables AlgebraicNumbersMatrixIntermediate.E₁ (pairVariables AlgebraicNumbersMatrixIntermediate.E₂ fun o => (AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o))) := AlgebraicNumbersMatrixIntermediate.valuationIdentity_2
  obtain ⟨-, hY, hind⟩ := indepIff.1 hU
  obtain ⟨-, -, h2⟩ := indepIff.1 hY
  have hI : Indep submoduleZMod_136 (pairVariables AlgebraicNumbersMatrixIntermediate.E₁ fun o => (AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)) :=
    (Indep.elimInProof hind h2).2.mono (fun ω ω' h => by rw [← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω, ← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω', h])
      (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hF : entropyFiltration W (fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)) =
      entropyFiltration W (pairVariables submoduleZMod_136 (pairVariables AlgebraicNumbersMatrixIntermediate.E₁ fun o => (AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o))) := by
    apply leAntisymmSetoidBoundEq
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [pairVariables, h]
  rw [hF]
  exact matrixIdentity_72 IsSymmSubCondition ha (indepIff.1 toNNRealInProof_27).2.1 hI

theorem matrixEqFamBox (AlgebraicNumbersMatrixIntermediate : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) :
    (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂
        spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) submoduleZMod_136) ⊞₂ entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_13 = AlgebraicNumbersMatrixIntermediate.famBox_2 IsSymmSubCondition t lam e om ∧
      (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂
        spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) submoduleZMod_136) ⊞₂ entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_44 = AlgebraicNumbersMatrixIntermediate.spanRangeLam IsSymmSubCondition t lam e om := by
  obtain ⟨-, -, hcSImpl, haS⟩ := measurableConditionLam_2 h
  have hpos : ∀ μ ∈ windowRange p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.hNBound
    have h2 : 0 < 1 / (2 * e) := by
      have := h.valuePos
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have ha1Impl : ∀ i ≤ n, ∀ μ ∈ windowRange p, 1 ≤ mvPolynomialInlIdentityMem t lam e om n i μ := fun i hi μ hμ => by
    have hc := (lamEqCoeffGt h (hpos μ hμ) i).2.2.2 hi
    have hy := orderReductionHypothesesCoeffGt h (hpos μ hμ)
    have hq := (SpaceIsCompactCondition.addNonneg hy i).1
    have hω := hy.hValueNonneg_9 i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [SpaceIsCompactCondition.a']
    linarith
  have han : ∀ μ ∈ windowRange p, mvPolynomialInlIdentityMem t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (lamEqCoeffGt h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := orderReductionHypothesesCoeffGt h (hpos μ hμ)
    have hT := (SpaceIsCompactCondition.valueEqZero_114 hy).2 n (Nat.sub_le n 1)
    have hk : SpaceIsCompactCondition.zilberPinkHeightsIdentity e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n = 0 := by
      unfold SpaceIsCompactCondition.zilberPinkHeightsIdentity
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.hValuePos_14.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [SpaceIsCompactCondition.a', SpaceIsCompactCondition.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.matrixEqZero_23 n hi₀]
    norm_num
  have naturalInProof_47 : IsUniformLocal (pairVariables AlgebraicNumbersMatrixIntermediate.E₁ (pairVariables AlgebraicNumbersMatrixIntermediate.E₂ fun o => (AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o))) := AlgebraicNumbersMatrixIntermediate.valuationIdentity_2
  obtain ⟨hE1, hY, -⟩ := indepIff.1 naturalInProof_47
  obtain ⟨hE2Impl, -, -⟩ := indepIff.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := addGt_38 AlgebraicNumbersMatrixIntermediate.submoduleZModGt_3.1 (v : ZMod (p ^ n))
    exact spanRangeIdentity_18 IsSymmSubCondition hW haS hcSImpl ha1Impl han hE1 hE2Impl AlgebraicNumbersMatrixIntermediate.hZModIdentity_2 AlgebraicNumbersMatrixIntermediate.hZModIdentity hU
  · have hU := addGt_38 AlgebraicNumbersMatrixIntermediate.submoduleZModGt_3.2 ((v + p : ℤ) : ZMod (p ^ n))
    have hsh := IsUniformLocal.mvPolynomialDvdAeval naturalInProof_47 fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : IsUniformLocal fun o => AlgebraicNumbersMatrixIntermediate.E₁ o + (p : ZMod (p ^ (n + 1))) * AlgebraicNumbersMatrixIntermediate.E₂ o := by
      have := (indepIff.1 hsh).1
      simpa only [pairVariables, Equiv.coe_addRight] using this
    have hr : ∀ o, (((AlgebraicNumbersMatrixIntermediate.E₁ o + (p : ZMod (p ^ (n + 1))) * AlgebraicNumbersMatrixIntermediate.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, AlgebraicNumbersMatrixIntermediate.hZModIdentity_2, AlgebraicNumbersMatrixIntermediate.hZModIdentity]
      push_cast
      ring
    exact spanRangeIdentity_18 IsSymmSubCondition hW haS hcSImpl ha1Impl han hF hE2Impl hr AlgebraicNumbersMatrixIntermediate.hZModIdentity hU


theorem lamLeMatrix (AlgebraicNumbersMatrixIntermediate : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : CoeffConstantZeroCondition ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    eNNRealLeMetric p n (pS t lam e om n) + eNNRealLeMetric p n (lamInProof_6 t lam e om n) - 6 * η * M ^ 2 ≤
      conePairing (entropyFiltration W (submoduleSize I₀)) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') := by
  obtain ⟨hpS, hqS, -, -⟩ := measurableConditionLam h
  set X := fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o) with hX
  set y := labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s' with hy
  have prodMulDistribHprod := matrixBound (entropyFiltration W X) (spanRange IsSymmSubCondition n (pS t lam e om n) (onePointZMod submoduleZMod_135 submoduleZMod_136 s'))
    (spanRange IsSymmSubCondition n (lamInProof_6 t lam e om n) (onePointZMod_2 submoduleZMod_135 submoduleZMod_136 s'))
  have hA : conePairing (entropyFiltration W X) (spanRange IsSymmSubCondition n (pS t lam e om n) (onePointZMod submoduleZMod_135 submoduleZMod_136 s')) = eNNRealLeMetric p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact matrixIdentity_746 IsSymmSubCondition AlgebraicNumbersMatrixIntermediate toNNRealInProof_27 hpS
    · exact matrixIdentity_815 IsSymmSubCondition AlgebraicNumbersMatrixIntermediate hpS _
  have hB : conePairing (entropyFiltration W X) (spanRange IsSymmSubCondition n (lamInProof_6 t lam e om n) (onePointZMod_2 submoduleZMod_135 submoduleZMod_136 s')) = eNNRealLeMetric p n (lamInProof_6 t lam e om n) := by
    rcases s' with _ | s
    · have e0 : submoduleZMod_135 = fun o => submoduleZMod_135 o + (0 : ZMod (p ^ n)) * submoduleZMod_136 o := by
        funext o
        simp
      show conePairing (entropyFiltration W X) (spanRange IsSymmSubCondition n (lamInProof_6 t lam e om n) submoduleZMod_135) = _
      have h0 := matrixIdentity_815 IsSymmSubCondition AlgebraicNumbersMatrixIntermediate hqS 0
      rw [← e0] at h0
      exact h0
    · exact matrixIdentity_746 IsSymmSubCondition AlgebraicNumbersMatrixIntermediate toNNRealInProof_27 hqS
  have isCoprimeInProof_29 : eNNRealLeMetric p n (pS t lam e om n) + eNNRealLeMetric p n (lamInProof_6 t lam e om n) ≤ conePairing (entropyFiltration W X) y := by
    rw [← hA, ← hB]
    exact prodMulDistribHprod
  have realInProof_35 : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (lamInProof_6 t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := lamBound_9 h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : radius y ≤ 6 * M ^ 2 :=
    spanRangeLePow IsSymmSubCondition hW hM hn hnp hpS hqS (fun i μ => (realInProof_35 i μ).1) (fun i μ => (realInProof_35 i μ).2)
      (zModInfty (p := p) toNNRealInProof_27 s').1
  have hd : dist (entropyFiltration W X) (entropyFiltration W (submoduleSize I₀)) ≤ η := by
    rw [dist_comm]
    exact AlgebraicNumbersMatrixIntermediate.hDistBound_5
  have hab := matrixLeDist_2 y (entropyFiltration W X) (entropyFiltration W (submoduleSize I₀))
  rw [matrixIdentity y, matrixIdentity y] at hab
  have hprodImpl : radius y * dist (entropyFiltration W X) (entropyFiltration W (submoduleSize I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [hprodImpl, this, isCoprimeInProof_29]

theorem submoduleZModLeSubmoduleSize (AlgebraicNumbersMatrixIntermediate : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) :
    radius (entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_13) ≤ radius (entropyFiltration W (submoduleSize I₀)) + η ∧ radius (entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_44) ≤ radius (entropyFiltration W (submoduleSize I₀)) + η := by
  set X : MixedSampleSpace → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × AlgebraicNumbersMatrixIntermediate.ρ × AlgebraicNumbersMatrixIntermediate.ρ := fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)
    with hAlgebraMapEqEval
  have hX : Loc X := by
    refine Loc.rootSharpMordellConjecture AlgebraicNumbersMatrixIntermediate.valuationIdentity_2.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [hAlgebraMapEqEval, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω, ← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω', h2]
  have hp2 : ∀ ω ω', submoduleZMod_136 ω = submoduleZMod_136 ω' →
      (p : ZMod (p ^ (n + 1))) * AlgebraicNumbersMatrixIntermediate.E₂ ω = (p : ZMod (p ^ (n + 1))) * AlgebraicNumbersMatrixIntermediate.E₂ ω' := by
    intro ω ω' h
    rw [← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω, ← AlgebraicNumbersMatrixIntermediate.hZModIdentity ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (AlgebraicNumbersMatrixIntermediate.E₂ ω), ← ZMod.natCast_zmod_val (AlgebraicNumbersMatrixIntermediate.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : MixedSampleSpace → Δ), IsDeterminedBy Z X → radius (entropyFiltration W Z) ≤ radius (entropyFiltration W (submoduleSize I₀)) + η := by
    intro Δ Z hZImpl
    have locInProof_66 : Loc Z := Loc.rootSharpMordellConjecture hX hZImpl
    have h1 : radius (entropyFiltration W Z) ≤ radius (entropyFiltration W X) := by
      have hsq : radius (entropyFiltration W Z) ^ 2 ≤ radius (entropyFiltration W X) ^ 2 := by
        rw [radius_sq_entropyFiltration_eq_entropy locInProof_66, radius_sq_entropyFiltration_eq_entropy hX]
        exact logIdentityCardBoundLe hX hZImpl
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : radius (entropyFiltration W X) ≤ radius (entropyFiltration W (submoduleSize I₀)) + η := by
      have ht := dist_triangle (entropyFiltration W X) (entropyFiltration W (submoduleSize I₀)) 0
      have hn : dist (entropyFiltration W X) (entropyFiltration W (submoduleSize I₀)) ≤ η := by
        rw [dist_comm]
        exact AlgebraicNumbersMatrixIntermediate.hDistBound_5
      unfold radius
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [hAlgebraMapEqEval, Prod.mk.injEq] at h
    simp only [SubmoduleZModFinLamData.submoduleZMod_13, h.1, h.2.2.1]
  · simp only [hAlgebraMapEqEval, Prod.mk.injEq] at h
    simp only [SubmoduleZModFinLamData.submoduleZMod_44, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end SubmoduleZModFinLamData

theorem matrixConditionGtZMod {n : ℕ} (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (v : ℤ) :
    MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) submoduleZMod_136 := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [natDegreeNeEval, Fin.sum_univ_two]
  · funext ω
    simp [natDegreeNeEval, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, onePointZMod]
    simp only [digitAt, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

theorem spanRangeIdentity_11 {n : ℕ} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {om : ℕ → ℝ → ℝ≥0}
    (hom : MeasurableCondition n om) (v : ℤ) :
    spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136 =
      spanRange IsSymmSubCondition n om submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136 := by
  have hs := spanRangeIdentity_4 IsSymmSubCondition hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) toNNRealInProof_27
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * submoduleZMod_135 ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * submoduleZMod_136 ω) =
      fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end ZeroFreeHalfPlane
