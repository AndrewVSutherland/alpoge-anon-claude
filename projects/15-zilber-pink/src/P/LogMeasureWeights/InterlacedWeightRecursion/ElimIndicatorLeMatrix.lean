module
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.LogMeasureWeights.InterlacedWeightRecursion.AbsAddLeMeasurableCoeNnrealReal
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.LogMeasureWeights.InterlacedWeightRecursion.IndicatorMeasurableSetIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem existsElimIndicatorOnePoint (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((spanRangeElim S n N' U A C E₁ E₂).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) (labSpanRange S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * cardEqT p n (A - C) (A - C)) + δ := by
  obtain ⟨fMemTop, hBA⟩ := hA.2.1
  have hL0Impl : 0 ≤ (logMeasure p).real Set.univ := measureReal_nonneg
  have hK0 : 0 ≤ 2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2 := by positivity
  have hD : 0 < (n : ℝ) * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ + 1 := by positivity
  refine ⟨min 1 (δ ^ 2 / ((n : ℝ) * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ + 1)),
    lt_min one_pos (by positivity), ?_⟩
  intro δ' hLe_2 hMinEqBy ι _ U hU s
  have hOneBound_50 : δ' ≤ 1 := hMinEqBy.trans (min_le_left _ _)
  have hLeDivIffIdentity_2 := (le_div_iff₀ hD).1 (hMinEqBy.trans (min_le_right _ _))
  obtain ⟨hpos, hUI, hγ⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  obtain ⟨measurableSetInProof_34, hUdImpl, hUc, -, hSubmoduleIdentity_6⟩ := hU
  have hφ := measurableConditionRangeFilter hC measurableSetInProof_34 hUdImpl hpos hUc hAC
  have hSLeUniv := (spanRangeSubmoduleMatrix S hW hN' hE measurableSetInProof_34 hUdImpl hUI (elimInProof_15 n U A C) hγ hφ).2.2.1 s
  have hu1 : (N'.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))
  have hsC := rangeFilterIdentity (n := n) hUdImpl hpos hUc hAC
  have e1 : (fun m μ => rangeFilter_2 n U (elimInProof_15 n U A C) (rangeFilter_4 n U A C) m μ + gam_6 U (elimInProof_15 n U A C) m μ -
      (N'.card : ℝ≥0)⁻¹ * gam_6 U (elimInProof_15 n U A C) m μ) =
      fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * gam_6 U (elimInProof_15 n U A C) m μ := by
    funext m μ
    rw [hsC, tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu1)]
  have e2 : (fun m μ => rangeFilter_2 n U (elimInProof_15 n U A C) (rangeFilter_4 n U A C) m μ +
      (N'.card : ℝ≥0)⁻¹ * gam_6 U (elimInProof_15 n U A C) m μ) =
      fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * gam_6 U (elimInProof_15 n U A C) m μ := by
    funext m μ
    rw [hsC]
  unfold spanRangeElim
  rw [hSLeUniv, e1, e2]
  have htm : ∀ m, Measurable (gam_6 U (elimInProof_15 n U A C) m) := measurableGam measurableSetInProof_34 _
  have htle : ∀ m μ, gam_6 U (elimInProof_15 n U A C) m μ ≤ A m μ - C m μ := gamLeSub hUdImpl hpos
  have hValueEqZero_49 : ∀ m μ, μ ∉ windowRange p → gam_6 U (elimInProof_15 n U A C) m μ = 0 :=
    fun m μ hμ => gamEqZero_3 _ m fun i hi => hμ (hUI i hi)
  have subIff_4 : ∀ m, n ≤ m → gam_6 U (elimInProof_15 n U A C) m = 0 := fun m hm => by
    funext μ
    simp [gam_6, hγ m hm]
  have hA' := CharZeroIrreducibleCondition.measurableConditionGtAdd_2 hA hC hAC htm htle hValueEqZero_49 subIff_4 (s := 1 - (N'.card : ℝ≥0)⁻¹) tsub_le_self
  have hC' := CharZeroIrreducibleCondition.measurableConditionGtAdd_2 hA hC hAC htm htle hValueEqZero_49 subIff_4 hu1
  have hd := distEqFinrankZMod_2 S hA' hC' hA hC hE s
  have boundedDegreeRename_2 : ∀ {a : ℕ → ℝ → ℝ≥0}, MeasurableCondition n a → ∀ i, AeOfAllMinLtIffTheory.MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (a i) μ : ℝ)) :=
    fun ha i => AeOfAllMinLtIffTheory.measurableConditionGt_4 (ha.1 i) (fun μ _ => ha.2.1.choose_spec i μ)
  have hMeasurableConditionIdentity_4 : ∀ i, AeOfAllMinLtIffTheory.MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i) μ : ℝ)) :=
    fun i => AeOfAllMinLtIffTheory.measurableConditionGt_4 ((hA.1 i).sub (hC.1 i)) (fun μ _ => tsub_le_self.trans (hBA i μ))
  have hptImpl : ∀ i < n, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p ((fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * gam_6 U (elimInProof_15 n U A C) m μ) i))
        (ZeroFreeHalfPlane.aevalEqRange p (A i)) +
      hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p ((fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * gam_6 U (elimInProof_15 n U A C) m μ) i))
        (ZeroFreeHalfPlane.aevalEqRange p (C i)) ≤
      2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i)) (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i)) +
        δ' * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ := by
    intro i hi
    have b1Impl := CharZeroIrreducibleCondition.powGt_14 ((boundedDegreeRename_2 hA' i).intermediateFieldGt (boundedDegreeRename_2 hA i))
    have b2Impl := CharZeroIrreducibleCondition.powGt_14 ((boundedDegreeRename_2 hC' i).intermediateFieldGt (boundedDegreeRename_2 hC i))
    have b3Impl := ((hMeasurableConditionIdentity_4 i).mul (hMeasurableConditionIdentity_4 i)).algebraMapInProof_6 (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2)
    have b4Impl : AeOfAllMinLtIffTheory.MeasurableCondition_2 (fun _ : ℝ => δ' * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2)) :=
      ⟨measurable_const, _, fun _ => le_abs_self _⟩
    simp only [hasSumGtSum, weightInner]
    rw [AeOfAllMinLtIffTheory.addNonneg_2 b1Impl b2Impl]
    calc _ ≤ ∫ μ, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
            ((ZeroFreeHalfPlane.aevalEqRange p ((A - C) i) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i) μ : ℝ)) +
            δ' * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2)) ∂logMeasure p := by
          refine integral_mono (b1Impl.add b2Impl).integrableInProof (b3Impl.add b4Impl).integrableInProof fun μ => ?_
          dsimp only
          by_cases hμ : μ ∈ windowRange p
          · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hUc.symm ▸ hμ : μ ∈ ⋃ i, U i)
            have hμ0 := hpos j μ hj
            have hμp := (oneStrictBound hW hμ).2
            have hCA := (hAC i μ hμ).1
            have hw : ((A i μ : ℝ) - C i μ) / μ - δ' ≤ (elimInProof_15 n U A C i j : ℝ) := by
              rcases le_or_gt (((A i μ : ℝ) - C i μ) / μ - δ') 0 with h | h
              · exact h.trans (NNReal.coe_nonneg _)
              · refine Real.toNNReal_le_iff_le_coe.1 ?_
                unfold elimInProof_15
                simp only [hi, ↓reduceIte]
                have : Nonempty (U j) := ⟨⟨μ, hj⟩⟩
                refine le_ciInf fun x => ?_
                have hx := x.2
                have hReal_2 := hUI j hx
                have hx0 := hpos j x hx
                have ho := hSubmoduleIdentity_6 (Sum.inl ⟨i, hi⟩) j μ hj x hx
                simp only [elimIndicator, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem hReal_2] at ho
                rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_sub (hAC i x hReal_2).1,
                  Real.coe_toNNReal _ hx0.le]
                have := (abs_le.1 ho).2
                linarith
            have hElimEqBy_2 : ((A i μ : ℝ) - C i μ) - (elimInProof_15 n U A C i j : ℝ) * μ ≤ δ' * μ := by
              have := mul_le_mul_of_nonneg_right hw hμ0.le
              rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at this
              linarith
            have ht : (gam_6 U (elimInProof_15 n U A C) i μ : ℝ) = (elimInProof_15 n U A C i j : ℝ) * μ := by
              rw [gamEqToNNReal hUdImpl _ _ hj, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
            have hGamEqBy_2 : (gam_6 U (elimInProof_15 n U A C) i μ : ℝ) ≤ (A i μ : ℝ) - C i μ := by
              have := NNReal.coe_le_coe.2 (htle i μ)
              rwa [NNReal.coe_sub hCA] at this
            have hq := CharZeroIrreducibleCondition.powBoundInProof_312 (u := ((N'.card : ℝ))⁻¹) (τ := (A i μ : ℝ) - C i μ)
              (t := (gam_6 U (elimInProof_15 n U A C) i μ : ℝ)) (μ := μ) (B := fMemTop) (P := p) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))) (NNReal.coe_nonneg _) hGamEqBy_2 (by rw [ht]; exact hElimEqBy_2) hLe_2.le hOneBound_50 hμp.le
              hμ0.le (by have := hBA i μ; have := NNReal.coe_nonneg (C i μ); push_cast at *; linarith)
            have c2 : ((A - C) i μ : ℝ) = (A i μ : ℝ) - C i μ := NNReal.coe_sub hCA
            rw [c2, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hu1, NNReal.coe_one,
              NNReal.coe_inv, NNReal.coe_natCast]
            calc _ = ((gam_6 U (elimInProof_15 n U A C) i μ : ℝ) - ((N'.card : ℝ))⁻¹ * gam_6 U (elimInProof_15 n U A C) i μ -
                  ((A i μ : ℝ) - C i μ)) ^ 2 + (((N'.card : ℝ))⁻¹ * gam_6 U (elimInProof_15 n U A C) i μ) ^ 2 := by ring
              _ ≤ _ := hq
              _ = _ := by ring
          · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
            norm_num
            positivity
      _ = _ := by
          rw [integral_add b3Impl.integrableInProof b4Impl.integrableInProof, integral_const_mul, integral_const, smul_eq_mul]
          ring
  have hG : 0 ≤ cardEqT p n (A - C) (A - C) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun μ => by positivity
  have hsq : dist (labSpanRange S n (fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * gam_6 U (elimInProof_15 n U A C) m μ)
      (fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * gam_6 U (elimInProof_15 n U A C) m μ) E₁ E₂ s)
      (labSpanRange S n A C E₁ E₂ s) ^ 2 ≤ 2 * ((N'.card : ℝ))⁻¹ ^ 2 * cardEqT p n (A - C) (A - C) + δ ^ 2 := by
    rw [hd]
    unfold finrankZMod cardEqT
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ i ∈ Finset.range n, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
          weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i)) (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i)) +
          δ' * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ) :=
          Finset.sum_le_sum fun i hi => hptImpl i (Finset.mem_range.1 hi)
      _ = 2 * ((N'.card : ℝ))⁻¹ ^ 2 * ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i)) (ZeroFreeHalfPlane.aevalEqRange p ((A - C) i)) +
          n * (δ' * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          have h0 : 0 ≤ (n : ℝ) * (2 * (p : ℝ) * fMemTop + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ := by positivity
          nlinarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * cardEqT p n (A - C) (A - C))
  have hk0Impl : 0 ≤ ((N'.card : ℝ))⁻¹ := by positivity
  have hClosedBallMembership : 0 ≤ ((N'.card : ℝ))⁻¹ * √(2 * cardEqT p n (A - C) (A - C)) + δ := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hClosedBallMembership two_ne_zero).1 (hsq.trans ?_)
  have e : (((N'.card : ℝ))⁻¹ * √(2 * cardEqT p n (A - C) (A - C)) + δ) ^ 2 =
      ((N'.card : ℝ))⁻¹ ^ 2 * √(2 * cardEqT p n (A - C) (A - C)) ^ 2 +
        2 * (((N'.card : ℝ))⁻¹ * √(2 * cardEqT p n (A - C) (A - C))) * δ + δ ^ 2 := by ring
  rw [e, hs]
  nlinarith [mul_nonneg (mul_nonneg hk0Impl (Real.sqrt_nonneg (2 * cardEqT p n (A - C) (A - C)))) hδ.le]

theorem elimIndicatorLeMatrix (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U →
      ∀ B : FamElimInrDepNilData, -eNNRealLeMetric p n A - eNNRealLeMetric p n C - δ ≤ conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) (spanRangeElim S n N' U A C E₁ E₂) := by
  refine ⟨1, one_pos, fun δ' hLe_2 _ ι _ U hU B => ?_⟩
  obtain ⟨hpos, hUI, hγ⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  have hφ := measurableConditionRangeFilter hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have hlab : ∀ (a c : ℕ → ℝ → ℝ≥0), MeasurableCondition n a → MeasurableCondition n c → ∀ w : OnePoint (ZMod p),
      -(eNNRealLeMetric p n a + eNNRealLeMetric p n c) ≤ conePairing (labSpanRange S n a c E₁ E₂ w) (B.existsCharZeroIsAlgClosed W) := by
    intro a c ha hc w
    rw [ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.submoduleZModIdentity_12]
    have := sumLeMatrix S (ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.measurableCondition_30 ha hc) (ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.submoduleZMod_79 hE w) B
    simpa [Fin.sum_univ_two] using this
  have hpiece : ∀ V : Set ℝ, MeasurableSet V → ∀ b : ℝ≥0, (∀ μ, gam V μ ≤ b) → ∀ m, m < n →
      -(eNNRealLeMetric p n (coneInProof_2 (m + 1) (gam V)) + eNNRealLeMetric p n (coneInProof_2 m (gam V))) ≤
        conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) (cardGam S n N' V m E₁ E₂) := by
    intro V hV b hb m hm
    have hgm : Measurable (gam V) := Measurable.indicator measurable_real_toNNReal hV
    have ha : MeasurableCondition n (coneInProof_2 (m + 1) (gam V)) := CharZeroIrreducibleCondition.measurableConditionGt (by omega) hgm hb
    have hc : MeasurableCondition n (coneInProof_2 m (gam V)) := CharZeroIrreducibleCondition.measurableConditionGt (by omega) hgm hb
    have hk : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
    unfold cardGam
    rw [matrixIdentity_2]
    have hg := matrixBound_18 N' (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam V)) (coneInProof_2 m (gam V)) E₁ E₂ v) (B.existsCharZeroIsAlgClosed W)
    have hs := Finset.sum_le_sum fun w (_ : w ∈ N') => hlab _ _ ha hc w
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hinv : (((N'.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N'.card : ℝ)⁻¹ := by push_cast; rfl
    rw [hinv, le_inv_mul_iff₀ hk]
    linarith
  unfold spanRangeElim spanRange_12
  set γ := elimInProof_15 n U A C with gcdInProof_6
  set φ := rangeFilter_4 n U A C with hDerivativeIdentity_4
  choose lo hLoNonneg_2 hLogEqBy_15 using hU.2.2.2.1
  have hgb : ∀ i, ∀ μ, gam (U i) μ ≤ ((1 + δ') * lo i).toNNReal := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · simp only [gam, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hLogEqBy_15 i hμ).2
    · simp [gam, Set.indicator_of_notMem hμ]
  have hENNRealGt : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      (eNNRealLeMetric p n (coneInProof_2 (q.1 + 1) (gam (U q.2))) + eNNRealLeMetric p n (coneInProof_2 q.1 (gam (U q.2)))) +
      (eNNRealLeMetric p n φ + eNNRealLeMetric p n φ) ≤ eNNRealLeMetric p n A + eNNRealLeMetric p n C := by
    have hGamIdentity_9 : ∀ i, ZeroFreeHalfPlane.aevalEqRange p (gam (U i)) = gam (U i) := by
      intro i
      funext μ
      by_cases hμ : μ ∈ U i
      · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem (hUI i hμ)]
      · by_cases h2 : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, h2, gam, Set.indicator_of_notMem hμ]
    have hcnt : ∀ k, k ≤ n → ∀ x : ℝ, ∑ j ∈ Finset.range n, (if j < k then x else 0) = k * x := by
      intro k hk x
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega]
      simp
    have hGamIdentity_5 : ∀ i, IsBoundedWeight p (gam (U i)) := fun i =>
      ⟨Measurable.indicator measurable_real_toNNReal (hU.1 i), ⟨_, by rintro _ ⟨x, -, rfl⟩; exact hgb i x⟩⟩
    obtain ⟨fMemTop, hBA⟩ := hA.2.1
    have hAddEqLeTrans : ∀ m μ, gam_6 U γ m μ ≤ A m μ := fun m μ =>
      (gamLeSub (n := n) hU.2.1 hpos m μ).trans tsub_le_self
    have hGamIdentity_4 : ∀ m, IsBoundedWeight p (gam_6 U γ m) := fun m =>
      ⟨measurableGam hU.1 γ m, ⟨fMemTop, by rintro _ ⟨x, -, rfl⟩; exact (hAddEqLeTrans m x).trans (hBA m x)⟩⟩
    have hcoordEach : ∀ i k, k ≤ n → eNNRealLeMetric p n (coneInProof_2 k (gam (U i))) = k * weightMass p (gam (U i)) := by
      intro i k hk
      unfold eNNRealLeMetric
      rw [← hcnt k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold coneInProof_2
      split_ifs
      · rw [hGamIdentity_9 i]
      · simp [ZeroFreeHalfPlane.aevalEqRange, weightMass]
    have hscalarImpl : ∀ m, weightMass p (gam_6 U γ m) = ∑ i, (γ m i : ℝ) * weightMass p (gam (U i)) := by
      intro m
      unfold weightMass gam_6
      push_cast
      rw [integral_finsetSum _ fun i _ => (integrableGtMeasure_3 (hGamIdentity_5 i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have NumberFieldLamCondition : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        (eNNRealLeMetric p n (coneInProof_2 (q.1 + 1) (gam (U q.2))) + eNNRealLeMetric p n (coneInProof_2 q.1 (gam (U q.2)))) =
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * weightMass p (gam_6 U γ m) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [hscalarImpl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoordEach i (m + 1) (by omega), hcoordEach i m (by omega)]
      push_cast
      ring
    have FrameCondition_2 : ∀ j, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (C j)) = weightMass p (ZeroFreeHalfPlane.aevalEqRange p (φ j)) +
        ∑ m ∈ (Finset.range n).filter (j < ·), weightMass p (gam_6 U γ m) := by
      intro j
      have hptImpl : ∀ μ, (ZeroFreeHalfPlane.aevalEqRange p (C j) μ : ℝ) =
          ZeroFreeHalfPlane.aevalEqRange p (φ j) μ + ∑ m ∈ (Finset.range n).filter (j < ·), (gam_6 U γ m μ : ℝ) := by
        intro μ
        by_cases hμ : μ ∈ windowRange p
        · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
          rw [← rangeFilterIdentity (n := n) hU.2.1 hpos hU.2.2.1 hAC j μ]
          simp only [rangeFilter_2, NNReal.coe_add, NNReal.coe_sum]
          rfl
        · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
          simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, gamEqZero_3 _ _ hμ']
      unfold weightMass
      simp_rw [hptImpl]
      rw [integral_add (integrableGtMeasure_3 (CharZeroIrreducibleCondition.indicatorMeasurableSetIoo hφ j))
          (integrable_finsetSum _ fun m _ => integrableGtMeasure_3 (hGamIdentity_4 m)),
        integral_finsetSum _ fun m _ => integrableGtMeasure_3 (hGamIdentity_4 m)]
    have CardMvPolynomialCondition_2 : ∀ j, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (C j)) + weightMass p (gam_6 U γ j) ≤ weightMass p (ZeroFreeHalfPlane.aevalEqRange p (A j)) := by
      intro j
      unfold weightMass
      rw [← integral_add (integrableGtMeasure_3 (CharZeroIrreducibleCondition.indicatorMeasurableSetIoo hC j)) (integrableGtMeasure_3 (hGamIdentity_4 j))]
      refine integral_mono ((integrableGtMeasure_3 (CharZeroIrreducibleCondition.indicatorMeasurableSetIoo hC j)).add (integrableGtMeasure_3 (hGamIdentity_4 j)))
        (integrableGtMeasure_3 (CharZeroIrreducibleCondition.indicatorMeasurableSetIoo hA j)) fun μ => ?_
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        have h1 := gamLeSub (n := n) (A := A) (C := C) hU.2.1 hpos j μ
        have h2 := (hAC j μ hμ).1
        have h3 : C j μ + gam_6 U γ j μ ≤ A j μ :=
          calc C j μ + gam_6 U γ j μ ≤ C j μ + (A j μ - C j μ) := add_le_add_right h1 _
            _ = A j μ := add_tsub_cancel_of_le h2
        exact_mod_cast h3
      · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
        simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, gamEqZero_3 _ _ hμ']
    have ClosedConditionSubmoduleCondition : ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), weightMass p (gam_6 U γ m) =
        ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (gam_6 U γ m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m hm => hcnt m (Finset.mem_range.1 hm).le _
    have measurableInProof_43 : eNNRealLeMetric p n φ = eNNRealLeMetric p n C - ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (gam_6 U γ m) := by
      unfold eNNRealLeMetric
      rw [← ClosedConditionSubmoduleCondition, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [FrameCondition_2 j]; ring
    have isCoprimeAlgebraMap_2 : eNNRealLeMetric p n C + ∑ m ∈ Finset.range n, weightMass p (gam_6 U γ m) ≤ eNNRealLeMetric p n A := by
      unfold eNNRealLeMetric
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => CardMvPolynomialCondition_2 j
    have hsplit : ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * weightMass p (gam_6 U γ m) =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (gam_6 U γ m) +
          ∑ m ∈ Finset.range n, weightMass p (gam_6 U γ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [NumberFieldLamCondition, hsplit, measurableInProof_43]
    linarith
  have h1 := matrixBound (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W))
    (boxSum (Finset.range n ×ˢ Finset.univ) fun q : ℕ × ι => γ q.1 q.2 • cardGam S n N' (U q.2) q.1 E₁ E₂)
    (submonoidEnd.coeffEqSupport _ (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))))
  have h2 := matrixBound_2 (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) (Finset.range n ×ˢ Finset.univ)
    fun q : ℕ × ι => γ q.1 q.2 • cardGam S n N' (U q.2) q.1 E₁ E₂
  simp only [matrixIdentity_2] at h2
  rw [submonoidEnd.matrixIdentity_67] at h1
  have h3 := hlab φ φ hφ hφ ((0 : ZMod p) : OnePoint (ZMod p))
  rw [matrixIdentity] at h3
  have h4 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      -(eNNRealLeMetric p n (coneInProof_2 (q.1 + 1) (gam (U q.2))) + eNNRealLeMetric p n (coneInProof_2 q.1 (gam (U q.2)))) ≤
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) (cardGam S n N' (U q.2) q.1 E₁ E₂) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (hpiece (U q.2) (hU.1 q.2) _ (hgb q.2) q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) (NNReal.coe_nonneg _)
  simp only [mul_neg, Finset.sum_neg_distrib] at h4
  linarith

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
