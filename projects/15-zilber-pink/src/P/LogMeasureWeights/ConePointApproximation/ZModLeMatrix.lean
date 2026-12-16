module
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.LogMeasureWeights.ConePointApproximation.MeasurableCondition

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

omit [Fact p.Prime] in
private theorem isFiniteMeasureMeasure_2 : IsFiniteMeasure (logMeasure p) := by
  constructor
  unfold logMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]


private theorem gamLeMatrix_3 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (hF : MatrixCondition_2 E₁ E₂ v L L') :
    cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam U) ≤
      conePairing (submonoidEnd.coeffEqSupport _ (spanRange S n a L ⊞₂ spanRange S n c L')) (cardGam S n N' U m E₁ E₂) := by
  have hb : MeasurableCondition n (coneInProof_2 (m + 1) (gam U)) := measurableConditionGam_2 hW hU hUI (by omega)
  have he : MeasurableCondition n (coneInProof_2 m (gam U)) := measurableConditionGam_2 hW hU hUI hm.le
  have hint : ∀ j, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) j μ ≤ coneInProof_2 (m + 1) (gam U) j μ ∧
      coneInProof_2 (m + 1) (gam U) (j + 1) μ ≤ coneInProof_2 m (gam U) j μ := by
    intro j μ _
    simp only [coneInProof_2]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  have hsum : ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a j ⊓ c j))
      (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) j - coneInProof_2 m (gam U) j)) =
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam U) := by
    rw [Finset.sum_eq_single m]
    · simp [coneInProof_2, MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity hUI]
    · intro j _ hj
      have h0 : coneInProof_2 (m + 1) (gam U) j - coneInProof_2 m (gam U) j = 0 := by
        simp only [coneInProof_2]
        split_ifs <;> first | exact tsub_self _ | (exfalso; omega)
      rw [h0]
      simp [weightInner, ZeroFreeHalfPlane.aevalEqRange]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  have hg := cardLeMatrix S hW hU hUI hm hN' hE (spanRange S n a L ⊞₂ spanRange S n c L')
  have hl : ∀ w ∈ N', cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam U) ≤
      conePairing (spanRange S n a L ⊞₂ spanRange S n c L') (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) := by
    intro w _
    have h := rangeLeMatrix_2 S ha hc hb he hint hE hF w
    rwa [hsum] at h
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc0 : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
  have hk : (N'.card : ℝ)⁻¹ * N'.card = 1 := inv_mul_cancel₀ hc0.ne'
  calc cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam U)
      = (N'.card : ℝ)⁻¹ * (N'.card * (cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam U))) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ _ := hg

private theorem rangeLeMatrix_4 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (hUdImpl : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = windowRange p) (hUI : ∀ i, U i ⊆ windowRange p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (hF : MatrixCondition_2 E₁ E₂ v L L') :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (elimInProof_15 n U A C q.1 q.2 : ℝ) *
        (cardEqT p n (a + c) (coneInProof_2 q.1 (gam (U q.2))) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a q.1 ⊓ c q.1)) (gam (U q.2))) +
      cardEqT p n (a + c) (rangeFilter_4 n U A C) ≤
    conePairing (submonoidEnd.coeffEqSupport _ (spanRange S n a L ⊞₂ spanRange S n c L')) (spanRangeElim S n N' U A C E₁ E₂) := by
  have hφ := measurableConditionRangeFilter hC measurableSetInProof_34 hUdImpl hpos hUc hAC
  unfold spanRangeElim spanRange_12
  refine le_trans ?_ (matrixBound _ _ _)
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (matrixBound_2 _ _ _)
    refine Finset.sum_le_sum fun q hq => ?_
    rw [matrixIdentity_2]
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    exact mul_le_mul_of_nonneg_left (gamLeMatrix_3 S hW hN' hE (measurableSetInProof_34 q.2) (hUI q.2) hm ha hc hF) (NNReal.coe_nonneg _)
  · rw [submonoidEnd.matrixIdentity_67]
    have h := rangeLeMatrix_2 S ha hc hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m))
        (ZeroFreeHalfPlane.aevalEqRange p (rangeFilter_4 n U A C m - rangeFilter_4 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [weightInner, ZeroFreeHalfPlane.aevalEqRange]
    linarith

omit [Fact p.Prime] in
private theorem measureInProof_20 : ∀ᵐ μ : ℝ ∂(logMeasure p), μ < (p : ℝ) := by
  unfold logMeasure
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ using hμ.2

omit [Fact p.Prime] in
private theorem integrableGtMeasure_10 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ : ℝ, μ < (p : ℝ) → g μ ≤ B') : Integrable (fun μ => (f μ : ℝ) * g μ) (logMeasure p) := by
  have := isFiniteMeasureMeasure_2 (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable (B * B') ?_
  filter_upwards [measureInProof_20 (p := p)] with μ hμ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hfB μ) (by exact_mod_cast hgB μ hμ) (by positivity) (by positivity)

private theorem measurePrimeIdentity_37 {κ : Type} (s : Finset κ) (F : ℝ → ℝ≥0) (w : κ → ℝ≥0) (g : κ → ℝ → ℝ≥0)
    (hi : ∀ k ∈ s, Integrable (fun μ => (F μ : ℝ) * g k μ) (logMeasure p)) :
    weightInner p F (fun μ => ∑ k ∈ s, w k * g k μ) = ∑ k ∈ s, (w k : ℝ) * weightInner p F (g k) := by
  unfold weightInner
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun k hk => ((hi k hk).const_mul (w k : ℝ)).congr
    (Filter.Eventually.of_forall fun μ => by dsimp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

private theorem measurePrimeIdentity_31 (F g h : ℝ → ℝ≥0) (hg : Integrable (fun μ => (F μ : ℝ) * g μ) (logMeasure p))
    (hh : Integrable (fun μ => (F μ : ℝ) * h μ) (logMeasure p)) :
    weightInner p F (fun μ => g μ + h μ) = weightInner p F g + weightInner p F h := by
  unfold weightInner
  simp only [NNReal.coe_add, mul_add]
  exact integral_add hg hh

omit [Fact p.Prime] in
private theorem gamLeToNNReal {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (gam U) ∧ ∀ μ : ℝ, μ < (p : ℝ) → gam U μ ≤ (p : ℝ).toNNReal := by
  refine ⟨Measurable.indicator measurable_real_toNNReal hU, fun μ hμ => ?_⟩
  by_cases h : μ ∈ U
  · simp only [gam, Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal hμ.le
  · simp [gam, Set.indicator_of_notMem h]

private theorem rangeIdentity_157 (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (hUdImpl : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = windowRange p) (hUI : ∀ i, U i ⊆ windowRange p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (elimInProof_15 n U A C q.1 q.2 : ℝ) *
        (cardEqT p n (a + c) (coneInProof_2 q.1 (gam (U q.2))) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a q.1 ⊓ c q.1)) (gam (U q.2))) +
      cardEqT p n (a + c) (rangeFilter_4 n U A C) =
    cardEqT p n (a + c) C + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam_6 U (elimInProof_15 n U A C) m) := by
  classical
  set γ := elimInProof_15 n U A C with gcdInProof_6
  have hIooIdentity : MeasurableSet (windowRange p) := hUc ▸ MeasurableSet.iUnion measurableSetInProof_34
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  have hφ := measurableConditionRangeFilter hC measurableSetInProof_34 hUdImpl hpos hUc hAC
  obtain ⟨hMeasurable_5, hMeasurable_4⟩ := hφ.2.1
  have leRflZeroMulLe : ∀ (f : ℝ → ℝ≥0) μ, ZeroFreeHalfPlane.aevalEqRange p f μ ≤ f μ := fun f μ => Set.indicator_le_self _ _ μ
  have hMeasurableEqIndicator : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (ZeroFreeHalfPlane.aevalEqRange p f) := fun hf => hf.indicator hIooIdentity
  have hF : ∀ j, Measurable (ZeroFreeHalfPlane.aevalEqRange p ((a + c) j)) ∧ ∀ μ, ZeroFreeHalfPlane.aevalEqRange p ((a + c) j) μ ≤ MatrixFrameConeData + Bc := fun j =>
    ⟨hMeasurableEqIndicator ((ha.1 j).add (hc.1 j)), fun μ => (leRflZeroMulLe _ μ).trans (add_le_add (hOneLePow j μ) (hBc j μ))⟩
  have hF' : ∀ m, Measurable (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) ∧ ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m) μ ≤ MatrixFrameConeData := fun m =>
    ⟨hMeasurableEqIndicator ((ha.1 m).inf (hc.1 m)), fun μ => (leRflZeroMulLe _ μ).trans (inf_le_left.trans (hOneLePow m μ))⟩
  have hG : ∀ (q : ℕ × ι) j, Measurable (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 q.1 (gam (U q.2)) j)) ∧
      ∀ μ : ℝ, μ < (p : ℝ) → ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 q.1 (gam (U q.2)) j) μ ≤ (p : ℝ).toNNReal := fun q j => by
    have h := gamLeToNNReal (p := p) (measurableSetInProof_34 q.2)
    refine ⟨hMeasurableEqIndicator ?_, fun μ hμ => (leRflZeroMulLe _ μ).trans ?_⟩
    · simp only [coneInProof_2]; split_ifs
      · exact h.1
      · exact measurable_const
    · simp only [coneInProof_2]; split_ifs
      · exact h.2 μ hμ
      · exact zero_le
  have hSubsetAdjoinIdentity : ∀ j, ZeroFreeHalfPlane.aevalEqRange p (C j) = fun μ =>
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 q.1 (gam (U q.2)) j) μ +
        ZeroFreeHalfPlane.aevalEqRange p (rangeFilter_4 n U A C j) μ := fun j => by
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      rw [← rangeFilterIdentity hUdImpl hpos hUc hAC j μ, rangeFilter_2, add_comm, Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hjm : j < m
      · simp [coneInProof_2, hjm, gam_6, gcdInProof_6]
      · simp [coneInProof_2, hjm]
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have hE1 : ∀ j, weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((a + c) j)) (ZeroFreeHalfPlane.aevalEqRange p (C j)) =
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((a + c) j)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 q.1 (gam (U q.2)) j)) +
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((a + c) j)) (ZeroFreeHalfPlane.aevalEqRange p (rangeFilter_4 n U A C j)) := fun j => by
    rw [hSubsetAdjoinIdentity j, measurePrimeIdentity_31, measurePrimeIdentity_37]
    · exact fun q _ => integrableGtMeasure_10 (hF j).1 (hG q j).1 (hF j).2 (hG q j).2
    · refine integrableGtMeasure_10 (hF j).1 (Finset.measurable_sum _ fun q _ => measurable_const.mul (hG q j).1)
        (hF j).2 (B' := ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * (p : ℝ).toNNReal) fun μ hμ => ?_
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ((hG q j).2 μ hμ) (by positivity)
    · exact integrableGtMeasure_10 (hF j).1 (hMeasurableEqIndicator (hφ.1 j)) (hF j).2 (B' := hMeasurable_5)
        fun μ _ => (leRflZeroMulLe _ μ).trans (hMeasurable_4 j μ)
  have hE2Impl : ∀ m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam_6 U γ m) =
      ∑ i, (γ m i : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam (U i)) := fun m =>
    measurePrimeIdentity_37 (p := p) Finset.univ (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (γ m) (fun i => gam (U i))
      fun i _ => integrableGtMeasure_10 (hF' m).1 (gamLeToNNReal (p := p) (measurableSetInProof_34 i)).1 (hF' m).2 (gamLeToNNReal (p := p) (measurableSetInProof_34 i)).2
  simp only [mul_add, Finset.sum_add_distrib, cardEqT, hE1, hE2Impl, Finset.mul_sum]
  rw [Finset.sum_product (s := Finset.range n) (t := Finset.univ)
    (f := fun q : ℕ × ι => (γ q.1 q.2 : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a q.1 ⊓ c q.1)) (gam (U q.2)))]
  rw [Finset.sum_comm (s := Finset.range n ×ˢ Finset.univ) (t := Finset.range n)]
  ring

omit [Fact p.Prime] in
private theorem gamLeB {κ : Type} {f : κ → ℝ → ℝ} {δ' : ℝ} (hLe_2 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : MeasurableSetPairwiseCondition p δ' f U) : ∃ B : ℝ≥0, ∀ μ, gam (windowRange p) μ ≤ B := by
  classical
  choose lo hlo hsub using hU.2.2.2.1
  refine ⟨(∑ i, (1 + δ') * lo i).toNNReal, fun μ => ?_⟩
  by_cases hμ : μ ∈ windowRange p
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    simp only [gam, Set.indicator_of_mem hμ]
    refine Real.toNNReal_le_toNNReal ((hsub i hi).2.trans ?_)
    exact Finset.single_le_sum (f := fun j => (1 + δ') * lo j)
      (fun j _ => mul_nonneg (by linarith) (hlo j).le) (Finset.mem_univ i)
  · simp [gam, Set.indicator_of_notMem hμ]

omit [Fintype J] in
private theorem gamLeMul {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {m : ℕ} (hm : m < n) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    ((A m μ - C m μ : ℝ≥0) : ℝ) - gam_6 U (elimInProof_15 n U A C) m μ ≤ δ' * μ := by
  obtain ⟨hpos, hUI, -⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
  have hμ0 : 0 < μ := hpos i μ hi
  have hAevalIdentity_36 : ∀ μ' ∈ windowRange p, elimIndicator p n A C ρ (Sum.inl ⟨m, hm⟩) μ' = ((A m μ' - C m μ' : ℝ≥0) : ℝ) / μ' := by
    intro μ' hμ'
    simp only [elimIndicator, Sum.elim_inl, Set.indicator_of_mem hμ']
    rw [NNReal.coe_sub (hAC m μ' hμ').1]
  have hSubmoduleIdentity_6 : ∀ μ' ∈ U i, elimIndicator p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤
      elimIndicator p n A C ρ (Sum.inl ⟨m, hm⟩) μ' := by
    intro μ' hμ'
    have h := abs_le.1 (hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi μ' hμ')
    linarith [h.2]
  have hw : elimIndicator p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤ (elimInProof_15 n U A C m i : ℝ) := by
    have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
    have h : (elimIndicator p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ').toNNReal ≤ elimInProof_15 n U A C m i := by
      unfold elimInProof_15
      simp only [hm, ↓reduceIte]
      refine le_ciInf fun μ' => ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have hRenameInjectiveDistinct := hpos i μ' μ'.2
      rw [NNReal.coe_div, Real.coe_toNNReal _ hRenameInjectiveDistinct.le, ← hAevalIdentity_36 μ' (hUI i μ'.2)]
      exact hSubmoduleIdentity_6 μ' μ'.2
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
  rw [gamEqToNNReal hU.2.1 _ _ hi, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hSubEqElimIndicator : ((A m μ - C m μ : ℝ≥0) : ℝ) = elimIndicator p n A C ρ (Sum.inl ⟨m, hm⟩) μ * μ := by
    rw [hAevalIdentity_36 μ hμ, div_mul_cancel₀ _ hμ0.ne']
  rw [hSubEqElimIndicator]
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hμ0.le]

omit [Fintype J] in
private theorem rangeBound_5 {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (hLe_2 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (hc : MeasurableCondition n c) :
    ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam_6 U (elimInProof_15 n U A C) m) +
        δ' * √(n * weightInner p (gam (windowRange p)) (gam (windowRange p))) * √(cardEqT p n a a) := by
  classical
  obtain ⟨hpos, hUI, -⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  have hIooIdentity : MeasurableSet (windowRange p) := hU.2.2.1 ▸ MeasurableSet.iUnion hU.1
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ := gamLeB hLe_2 hU
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨fMemTop, hBA⟩ := hA.2.1
  have hMeasurableEqBy : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (ZeroFreeHalfPlane.aevalEqRange p f) := fun hf => hf.indicator hIooIdentity
  have hPrimes : ∀ {f : ℝ → ℝ≥0} {B : ℝ≥0}, (∀ μ, f μ ≤ B) → ∀ μ, ZeroFreeHalfPlane.aevalEqRange p f μ ≤ B :=
    fun hf μ => (Set.indicator_le_self _ _ μ).trans (hf μ)
  have hgm : Measurable (gam (windowRange p)) := measurable_real_toNNReal.indicator hIooIdentity
  have hMeasurePrimeIdentity : ∀ f g : ℝ → ℝ≥0, 0 ≤ weightInner p f g := fun f g =>
    integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hMeasurable_3 : ∀ μ ∈ windowRange p, 0 < μ := fun μ hμ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    exact hpos i μ hi
  have hcongInProof_3 : ∀ m ∈ Finset.range n,
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam_6 U (elimInProof_15 n U A C) m) +
          δ' * (√(weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m)) (ZeroFreeHalfPlane.aevalEqRange p (a m))) * √(weightInner p (gam (windowRange p)) (gam (windowRange p)))) := by
    intro m hm'
    have hm := Finset.mem_range.1 hm'
    have monicInProof_34 : Measurable (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) := hMeasurableEqBy ((ha.1 m).inf (hc.1 m))
    have modelInProof_49 : ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m) μ ≤ MatrixFrameConeData := hPrimes fun μ => inf_le_left.trans (hOneLePow m μ)
    have hMeasurableIdentity_4 : Measurable (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) := hMeasurableEqBy ((hA.1 m).sub (hC.1 m))
    have complexInProof_24 : ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ ≤ fMemTop := hPrimes fun μ => tsub_le_self.trans (hBA m μ)
    have hMeasurableEqMeasurableGam : Measurable (gam_6 U (elimInProof_15 n U A C) m) := measurableGam hU.1 _ m
    have hGamIdentity : ∀ μ, gam_6 U (elimInProof_15 n U A C) m μ ≤ fMemTop := fun μ =>
      (gamLeSub hU.2.1 hpos m μ).trans (tsub_le_self.trans (hBA m μ))
    have ham : Measurable (ZeroFreeHalfPlane.aevalEqRange p (a m)) := hMeasurableEqBy (ha.1 m)
    have hab : ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (a m) μ ≤ MatrixFrameConeData := hPrimes (hOneLePow m)
    have i1Impl := integrableGtMeasure_10 (p := p) monicInProof_34 hMeasurableIdentity_4 modelInProof_49 fun μ _ => complexInProof_24 μ
    have i2Impl := integrableGtMeasure_10 (p := p) monicInProof_34 hMeasurableEqMeasurableGam modelInProof_49 fun μ _ => hGamIdentity μ
    have i3Impl := integrableGtMeasure_10 (p := p) ham hgm hab fun μ _ => hBg μ
    have key : ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ -
        ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m) μ * gam_6 U (elimInProof_15 n U A C) m μ) ∂logMeasure p ≤
        ∫ μ, δ' * ((ZeroFreeHalfPlane.aevalEqRange p (a m) μ : ℝ) * gam (windowRange p) μ) ∂logMeasure p := by
      refine integral_mono (i1Impl.sub i2Impl) (i3Impl.const_mul δ') fun μ => ?_
      by_cases hμ : μ ∈ windowRange p
      · have hg := gamLeMul hU hAC hm hμ
        have hμ0 := hMeasurable_3 μ hμ
        simp only [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hμ0.le]
        have hFa : ((a m ⊓ c m) μ : ℝ) ≤ a m μ := by exact_mod_cast inf_le_left
        have hF0 : 0 ≤ ((a m ⊓ c m) μ : ℝ) := NNReal.coe_nonneg _
        calc ((a m ⊓ c m) μ : ℝ) * ((A m - C m) μ : ℝ≥0) - ((a m ⊓ c m) μ : ℝ) * gam_6 U (elimInProof_15 n U A C) m μ
            = ((a m ⊓ c m) μ : ℝ) * (((A m μ - C m μ : ℝ≥0) : ℝ) - gam_6 U (elimInProof_15 n U A C) m μ) := by
              rw [Pi.sub_apply]; ring
          _ ≤ ((a m ⊓ c m) μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_left hg hF0
          _ ≤ (a m μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_right hFa (by positivity)
          _ = δ' * ((a m μ : ℝ) * μ) := by ring
      · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_notMem hμ]
    rw [integral_sub i1Impl i2Impl, integral_const_mul] at key
    have elimPos : ∫ μ, (ZeroFreeHalfPlane.aevalEqRange p (a m) μ : ℝ) * gam (windowRange p) μ ∂logMeasure p ≤
        √(weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m)) (ZeroFreeHalfPlane.aevalEqRange p (a m))) * √(weightInner p (gam (windowRange p)) (gam (windowRange p))) := by
      have := isFiniteMeasureMeasure_2 (p := p)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (ZeroFreeHalfPlane.aevalEqRange p (a m) μ))
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (gam (windowRange p) μ))
        (MemLp.of_bound (μ := logMeasure p) ham.coe_nnreal_real.aestronglyMeasurable MatrixFrameConeData
          (Filter.Eventually.of_forall fun μ => by simpa using hab μ))
        (MemLp.of_bound (μ := logMeasure p) hgm.coe_nnreal_real.aestronglyMeasurable KerIsOfFinAddOrderRangeKerData
          (Filter.Eventually.of_forall fun μ => by simpa using hBg μ))
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      simpa [weightInner, _root_.sq] using h
    have keyImpl : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (gam_6 U (elimInProof_15 n U A C) m) ≤
        δ' * ∫ μ, (ZeroFreeHalfPlane.aevalEqRange p (a m) μ : ℝ) * gam (windowRange p) μ ∂logMeasure p := key
    nlinarith [mul_le_mul_of_nonneg_left elimPos hLe_2]
  have hsum := Finset.sum_le_sum hcongInProof_3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  set G : ℕ → ℝ := fun m => weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m)) (ZeroFreeHalfPlane.aevalEqRange p (a m)) with hGdef
  have hG0Impl : ∀ m, 0 ≤ G m := fun m => hMeasurePrimeIdentity _ _
  have transvectionInProof_6 : cardEqT p n a a = ∑ m ∈ Finset.range n, G m := rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m => √(G m)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sq_sqrt (hG0Impl _)] at cs
  have hs0 : 0 ≤ ∑ m ∈ Finset.range n, √(G m) := Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
  have hcs : ∑ m ∈ Finset.range n, √(G m) ≤ √(n : ℝ) * √(cardEqT p n a a) := by
    rw [transvectionInProof_6, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    calc ∑ m ∈ Finset.range n, √(G m) = √((∑ m ∈ Finset.range n, √(G m)) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((∑ m ∈ Finset.range n, G m) * n) := Real.sqrt_le_sqrt cs
  have hK0 : 0 ≤ √(weightInner p (gam (windowRange p)) (gam (windowRange p))) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_right hcs hK0
  have h3 := mul_le_mul_of_nonneg_left h2 hLe_2
  nlinarith

theorem zModLeMatrix_3 (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), MeasurableCondition n a → MeasurableCondition n c → ∀ (v : OnePoint (ZMod p)) (L L' : MixedSampleSpace → ZMod (p ^ n)),
        MatrixCondition_2 E₁ E₂ v L L' →
        cardEqT p n (a + c) C + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
            δ * (√(cardEqT p n a a) + √(cardEqT p n c c)) ≤
          conePairing (submonoidEnd.coeffEqSupport _ (spanRange S n a L ⊞₂ spanRange S n c L')) (spanRangeElim S n N' U A C E₁ E₂) := by
  classical
  set s : ℝ := √(n * weightInner p (gam (windowRange p)) (gam (windowRange p))) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨δ / (s + 1), by positivity, fun δ' hValueNonneg_5 hMinEqBy ι _ U hU a c ha hc v L L' hF => ?_⟩
  obtain ⟨hpos, hUI, -⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  have h1 := rangeLeMatrix_4 S hW hN' hE hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc hF
  have h2 := rangeIdentity_157 (p := p) hA hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc
  have h3 := rangeBound_5 hValueNonneg_5.le hU hA hC hAC ha hc
  have h4 : δ' * s ≤ δ := by
    calc δ' * s ≤ δ / (s + 1) * s := mul_le_mul_of_nonneg_right hMinEqBy hs0
      _ = δ * (s / (s + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
      _ = δ := mul_one δ
  rw [← hs] at h3
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (cardEqT p n a a)),
    mul_nonneg hδ.le (Real.sqrt_nonneg (cardEqT p n c c))]

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
