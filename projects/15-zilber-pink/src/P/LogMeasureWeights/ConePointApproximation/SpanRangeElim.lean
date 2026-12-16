module
public import P.LogMeasureWeights.ConePointApproximation.LeLengthAppendOfLengthEqZero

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

def elimIndicator (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m => (windowRange p).indicator fun μ => ((A m μ : ℝ) - C m μ) / μ)
    (fun q => (windowRange p).indicator fun μ => (ρ q.1 q.2 μ : ℝ))

def spanRangeElim (S : PrimePowerFiltrationSystem D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) : MonotoneCharZeroCondition p W.M :=
  spanRange_12 S n N' U (elimInProof_15 n U A C) (rangeFilter_4 n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem measurableConditionGam_2 (hW : IooCondition) {V : Set ℝ} (hV : MeasurableSet V) (ratFunc_84 : V ⊆ windowRange p) {j : ℕ}
    (hj : j ≤ n) : MeasurableCondition n (coneInProof_2 j (gam V)) := by
  refine ⟨fun m => ?_, ⟨(p : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [coneInProof_2]
    split_ifs
    · exact Measurable.indicator measurable_real_toNNReal hV
    · exact measurable_const
  · simp only [coneInProof_2]
    split_ifs
    · by_cases hμ : μ ∈ V
      · have h := ratFunc_84 hμ
        rw [hW.1 p] at h
        simp only [gam, Set.indicator_of_mem hμ]
        exact Real.toNNReal_le_toNNReal h.2.le
      · simp [gam, Set.indicator_of_notMem hμ]
    · exact zero_le
  · simp only [coneInProof_2]
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · simp only [coneInProof_2]
    rw [if_neg (by omega)]

theorem elimEqZero {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ windowRange p) ∧ ∀ m, n ≤ m → elimInProof_15 n U A C m = 0 := by
  obtain ⟨-, -, hUc, hlo, -⟩ := hU
  refine ⟨fun i μ hμ => ?_, fun i => (Set.subset_iUnion U i).trans hUc.le, fun m hm => ?_⟩
  · obtain ⟨lo, hLoNonneg_2, hsub⟩ := hlo i
    exact lt_of_lt_of_le hLoNonneg_2 (hsub hμ).1
  · funext i
    simp [elimInProof_15, not_lt.2 hm]

omit [Fintype J] in
theorem measurableLeB (hW : IooCondition) (hA : MeasurableCondition n A) (hC : MeasurableCondition n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (elimIndicator p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |elimIndicator p n A C ρ k μ| ≤ B := by
  have hIooIdentity : MeasurableSet (windowRange p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨fMemTop, hBA⟩ := hA.2.1
  obtain ⟨PrimeMatrixCondition, hBC⟩ := hC.2.1
  intro k
  rcases k with m | q
  · simp only [elimIndicator, Sum.elim_inl]
    refine ⟨Measurable.indicator ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).div measurable_id) hIooIdentity,
      fMemTop + PrimeMatrixCondition, fun μ => ?_⟩
    by_cases hμ : μ ∈ windowRange p
    · rw [Set.indicator_of_mem hμ]
      have h1 : (1 : ℝ) < μ := by
        have h := hμ
        rw [hW.1 p] at h
        exact h.1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      refine (div_le_self (abs_nonneg _) h1.le).trans ?_
      have hA' : ((A m μ : ℝ)) ≤ fMemTop := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ PrimeMatrixCondition := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h0Impl : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  · simp only [elimIndicator, Sum.elim_inr]
    refine ⟨Measurable.indicator (hρ q.1 q.2).1.coe_nnreal_real hIooIdentity, p, fun μ => ?_⟩
    by_cases hμ : μ ∈ windowRange p
    · rw [Set.indicator_of_mem hμ, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h := hμ
      rw [hW.1 p] at h
      exact ((hρ q.1 q.2).2 μ hμ).trans h.2.le
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity

theorem hNElim (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) : (spanRangeElim S n N' U A C E₁ E₂).MatrixSubmonoidEndCondition := by
  obtain ⟨hpos, hUI, hγ⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  exact (spanRangeSubmoduleMatrix S hW hN' hE hU.1 hU.2.1 hUI (elimInProof_15 n U A C) hγ
    (measurableConditionRangeFilter hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).1

theorem onePointSubfield_9 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) :
    ∀ s : OnePoint (PrimeFieldClosure p), IsFixedByStabilizer (pairVariables E₁ E₂) ((spanRangeElim S n N' U A C E₁ E₂).ringHomBound s) := by
  obtain ⟨hpos, hUI, hγ⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  exact (spanRangeSubmoduleMatrix S hW hN' hE hU.1 hU.2.1 hUI (elimInProof_15 n U A C) hγ
    (measurableConditionRangeFilter hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).2.1

theorem matrixNonneg_21 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) :
    ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) (spanRangeElim S n N' U A C E₁ E₂) := by
  obtain ⟨hpos, hUI, hγ⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  have hφ := measurableConditionRangeFilter hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  intro u hu
  have hlab : ∀ {b e : ℕ → ℝ → ℝ≥0}, MeasurableCondition n b → MeasurableCondition n e → ∀ w,
      0 ≤ conePairing u (labSpanRange S n b e E₁ E₂ w) := by
    intro b e hb he w
    have hl := (zModInfty (p := p) hE w).1
    simp only [labSpanRange, lab]
    have h1 := valuePos_11 S hb (IsUniformLocal.computableGt hl) hu
    have h2 := valuePos_11 S he (IsUniformLocal.snd hl) hu
    rw [matrixIdentity] at h1 h2
    linarith [matrixBound u (spanRange S n b (onePointZMod E₁ E₂ w)) (spanRange S n e (onePointZMod_2 E₁ E₂ w))]
  unfold spanRangeElim spanRange_12
  refine le_trans ?_ (matrixBound _ _ _)
  refine add_nonneg ?_ ?_
  · refine le_trans ?_ (matrixBound_2 _ _ _)
    refine Finset.sum_nonneg fun q hq => ?_
    rw [matrixIdentity_2]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have hg := cardLeMatrix S hW (hU.1 q.2) (hUI q.2) hm hN' hE u
    refine le_trans (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => hlab ?_ ?_ w)) hg
    · exact measurableConditionGam_2 hW (hU.1 q.2) (hUI q.2) (by omega)
    · exact measurableConditionGam_2 hW (hU.1 q.2) (hUI q.2) (by omega)
  · rw [submonoidEnd.matrixIdentity_67]
    exact hlab hφ hφ _

theorem spanLeMatrix {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K} {κ : Type} (t : Finset κ)
    (ξ : κ → submonoidEnd Λ M) : (boxSum t ξ).matrixInProof_16 ≤ ∑ i ∈ t, (ξ i).matrixInProof_16 := by
  have h0 : (0 : submonoidEnd Λ M).matrixInProof_16 = 0 := by
    rw [← RadialMetricAction.valueEqZero_3 (0 : submonoidEnd Λ M), submonoidEnd.matrixIdentity_64]
    simp
  have key : ∀ l : List κ, ((l.map ξ).foldr (· ⊞₂ ·) 0 : submonoidEnd Λ M).matrixInProof_16 ≤ (l.map fun i => (ξ i).matrixInProof_16).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (submonoidEnd.matrixBound_57 _ _).trans (add_le_add le_rfl ih)
  rw [← Finset.sum_map_toList]
  exact key t.toList

theorem rangeBound_11 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) :
    (spanRangeElim S n N' U A C E₁ E₂).ringHomEqSupport ≤ ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
  classical
  haveI hfm : IsFiniteMeasure (logMeasure p) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (1 : ℝ) p)) :=
      isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
    have hinv : Integrable (fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ico (1 : ℝ) p)) := by
      refine Integrable.of_bound measurable_inv.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun μ hμ => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hμ.1]))]
      exact inv_le_one_of_one_le₀ hμ.1
    unfold logMeasure
    exact isFiniteMeasure_withDensity_ofReal hinv.2
  obtain ⟨hpos, hUI, -⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  have hIooIdentity : MeasurableSet (windowRange p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hmem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cardGam S n N' (U q.2) q.1 E₁ E₂).MatrixSubmonoidEndCondition :=
    fun q hq => unfoldSubmodule S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
  have hCastSuccIdentity : (spanRangeElim S n N' U A C E₁ E₂).matrixInProof_16 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (elimInProof_15 n U A C q.1 q.2 : ENNReal) * (cardGam S n N' (U q.2) q.1 E₁ E₂).matrixInProof_16 := by
    unfold spanRangeElim spanRange_12
    refine (submonoidEnd.matrixBound_57 _ _).trans ?_
    rw [submonoidEnd.matrixEqZero_9, add_zero]
    exact (spanLeMatrix _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => submonoidEnd.matrixIdentity_64 _ _))
  have hNeInProof : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (elimInProof_15 n U A C q.1 q.2 : ENNReal) * (cardGam S n N' (U q.2) q.1 E₁ E₂).matrixInProof_16 ≠ ⊤ :=
    fun q hq => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin q hq)
  have h1 : (spanRangeElim S n N' U A C E₁ E₂).ringHomEqSupport ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (elimInProof_15 n U A C q.1 q.2 : ℝ) * (cardGam S n N' (U q.2) q.1 E₁ E₂).ringHomEqSupport := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hNeInProof) hCastSuccIdentity
    rw [ENNReal.toReal_sum hNeInProof] at h
    simpa only [submonoidEnd.ringHomEqSupport, ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have h2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (elimInProof_15 n U A C q.1 q.2 : ℝ) * (cardGam S n N' (U q.2) q.1 E₁ E₂).ringHomEqSupport ≤
        (elimInProof_15 n U A C q.1 q.2 : ℝ) * weightInner p (gam (U q.2)) (gam (U q.2)) := by
    intro q hq
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hd := cardBound_41 S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
    have hMeasurePrimeGtLab : 0 ≤ weightInner p (gam (U q.2)) (gam (U q.2)) := by
      unfold weightInner
      exact integral_nonneg fun μ => by positivity
    have hk : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    nlinarith
  have hgam : ∀ i μ, (gam (U i) μ : ℝ) ≤ p := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · have h := hUI i hμ
      rw [hW.1 p] at h
      simp only [gam, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (hpos i μ hμ).le]
      exact h.2.le
    · simp [gam, Set.indicator_of_notMem hμ]
  have h3 : ∀ m, ∑ i, (elimInProof_15 n U A C m i : ℝ) * weightInner p (gam (U i)) (gam (U i)) ≤
      ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
    intro m
    have hmeas : ∀ i, Measurable fun μ => (gam (U i) μ : ℝ) * gam (U i) μ := fun i =>
      have h := (Measurable.indicator measurable_real_toNNReal (hU.1 i)).coe_nnreal_real
      h.mul h
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun μ => (elimInProof_15 n U A C m i : ℝ) * ((gam (U i) μ : ℝ) * gam (U i) μ)) (logMeasure p) := by
      intro i _
      refine (Integrable.of_bound (hmeas i).aestronglyMeasurable ((p : ℝ) * p)
        (ae_of_all _ fun μ => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hgam i μ) (hgam i μ) (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    have hptImpl : ∀ μ, ∑ i, (elimInProof_15 n U A C m i : ℝ) * ((gam (U i) μ : ℝ) * gam (U i) μ) =
        (gam_6 U (elimInProof_15 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) := by
      intro μ
      unfold gam_6
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : μ ∈ U i
      · simp only [gam, Set.indicator_of_mem hμ]
        ring
      · simp [gam, Set.indicator_of_notMem hμ]
    have hzeroImpl : ∀ μ, μ ∉ windowRange p → (gam_6 U (elimInProof_15 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) = 0 := by
      intro μ hμ
      rw [gamEqZero_3 _ _ fun i hi => hμ (hUI i hi)]
      simp
    obtain ⟨fMemTop, hBA⟩ := hA.2.1
    obtain ⟨PrimeMatrixCondition, hBC⟩ := hC.2.1
    have hf_int : Integrable (fun μ => (gam_6 U (elimInProof_15 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ)) (logMeasure p) := by
      refine Integrable.of_bound (((measurableGam hU.1 _ m).coe_nnreal_real).mul
        measurable_real_toNNReal.coe_nnreal_real).aestronglyMeasurable ((fMemTop : ℝ) * p) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hμ : μ ∈ windowRange p
      · have h := hμ
        rw [hW.1 p] at h
        have hs := gamLeSub (n := n) (A := A) (C := C) hU.2.1 hpos m μ
        have hs' : (gam_6 U (elimInProof_15 n U A C) m μ : ℝ) ≤ fMemTop := by
          have : gam_6 U (elimInProof_15 n U A C) m μ ≤ fMemTop := hs.trans (tsub_le_self.trans (hBA m μ))
          exact_mod_cast this
        rw [Real.coe_toNNReal _ (by linarith [h.1])]
        exact mul_le_mul hs' h.2.le (by linarith [h.1]) (NNReal.coe_nonneg _)
      · rw [hzeroImpl μ hμ]
        positivity
    have hg_int : IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (windowRange p) (logMeasure p) := by
      show Integrable (fun μ => ((A m μ : ℝ) - C m μ) * μ) ((logMeasure p).restrict (windowRange p))
      refine Integrable.of_bound ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).mul
        measurable_id).aestronglyMeasurable (((fMemTop : ℝ) + PrimeMatrixCondition) * p) ((ae_restrict_iff' hIooIdentity).2 (ae_of_all _ fun μ hμ => ?_))
      have h := hμ
      rw [hW.1 p] at h
      have hA' : ((A m μ : ℝ)) ≤ fMemTop := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ PrimeMatrixCondition := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h0Impl : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h.1] : (0 : ℝ) < μ)]
      have habs : |(A m μ : ℝ) - C m μ| ≤ fMemTop + PrimeMatrixCondition := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs h.2.le (by linarith [h.1]) (by positivity)
    calc ∑ i, (elimInProof_15 n U A C m i : ℝ) * weightInner p (gam (U i)) (gam (U i))
        = ∫ μ, ∑ i, (elimInProof_15 n U A C m i : ℝ) * ((gam (U i) μ : ℝ) * gam (U i) μ) ∂logMeasure p := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ μ, (gam_6 U (elimInProof_15 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p :=
          integral_congr_ae (ae_of_all _ hptImpl)
      _ = ∫ μ in windowRange p, (gam_6 U (elimInProof_15 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroImpl).symm
      _ ≤ ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p := by
          refine setIntegral_mono_on hf_int.integrableOn hg_int hIooIdentity fun μ hμ => ?_
          have h := hμ
          rw [hW.1 p] at h
          have hs := gamLeSub (n := n) (A := A) (C := C) hU.2.1 hpos m μ
          have hs' : (gam_6 U (elimInProof_15 n U A C) m μ : ℝ) ≤ (A m μ : ℝ) - C m μ := by
            rw [← NNReal.coe_sub (hAC m μ hμ).1]
            exact_mod_cast hs
          rw [Real.coe_toNNReal _ (by linarith [h.1])]
          exact mul_le_mul_of_nonneg_right hs' (by linarith [h.1])
  calc (spanRangeElim S n N' U A C E₁ E₂).ringHomEqSupport
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (elimInProof_15 n U A C q.1 q.2 : ℝ) * (cardGam S n N' (U q.2) q.1 E₁ E₂).ringHomEqSupport := h1
    _ ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (elimInProof_15 n U A C q.1 q.2 : ℝ) * weightInner p (gam (U q.2)) (gam (U q.2)) := Finset.sum_le_sum h2
    _ = ∑ m ∈ Finset.range n, ∑ i, (elimInProof_15 n U A C m i : ℝ) * weightInner p (gam (U i)) (gam (U i)) :=
          Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p :=
          Finset.sum_le_sum fun m _ => h3 m

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
