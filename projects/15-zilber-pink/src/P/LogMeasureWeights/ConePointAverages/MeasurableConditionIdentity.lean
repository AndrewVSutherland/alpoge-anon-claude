module
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.LogMeasureWeights.ConePointAverages.SumEqCard
public import P.LogMeasureWeights.ConePointAverages.AddEqSum
public import P.LogMeasureWeights.ConePointAverages.PowIdentity
public import P.LogMeasureWeights.ConePointAverages.MeasurePrimeIdentity
public import P.LogMeasureWeights.ConePointAverages.SubmoduleMatrix
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
public import P.LogMeasureWeights.ConePointAverages.AddIdentity
public import P.LogMeasureWeights.ConePointAverages.CardIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]


private theorem unfoldSumCongrEq_7 (f g : ℕ → ℝ → ℝ≥0) : cardEqT p n f g = cardEqT p n g f := by
  unfold cardEqT
  exact Finset.sum_congr rfl fun i _ => ConeOnePointTheory.measurePrimeIdentity_2 _ _

private theorem sumIdentity_357 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℕ → ℝ → ℝ≥0)
    {δ F g : ℕ → ℝ → ℝ≥0} (hδ : MeasurableCondition n δ) (hf : ∀ q ∈ t, MeasurableCondition n (f q)) (hg : MeasurableCondition n g)
    (hF : ∀ i, ZeroFreeHalfPlane.aevalEqRange p (F i) = ∑ q ∈ t, w q • ZeroFreeHalfPlane.aevalEqRange p (f q i) + ZeroFreeHalfPlane.aevalEqRange p (g i)) :
    cardEqT p n δ F = ∑ q ∈ t, (w q : ℝ) * cardEqT p n δ (f q) + cardEqT p n δ g := by
  have hi : ∀ i, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (δ i)) (ZeroFreeHalfPlane.aevalEqRange p (F i)) =
      ∑ q ∈ t, (w q : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (δ i)) (ZeroFreeHalfPlane.aevalEqRange p (f q i)) +
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (δ i)) (ZeroFreeHalfPlane.aevalEqRange p (g i)) := by
    intro i
    rw [hF i, measurePrimeIdentity (ConeOnePointTheory.sumMembership_2 t _ fun q hq => (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo (hf q hq) i).smul (w q))
      (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hg i) (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hδ i),
      ConeOnePointTheory.measurePrimeIdentity_18 t w _ (fun q hq => MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo (hf q hq) i)
        (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hδ i)]
  unfold cardEqT
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem addEqSum_14 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (H : ConeOnePointTheory.OnePointZModIooConditionData N n a c U ω) {φ : ℕ → ℝ → ℝ≥0}
    (hφ : MeasurableCondition n φ) (hA : MeasurableCondition n (coneInProof_8 N a c)) (hC : MeasurableCondition n (coneInProof_7 N a c)) :
    cardEqT p n (coneInProof_8 N a c) φ + cardEqT p n (coneInProof_7 N a c) φ = ∑ w ∈ N, (cardEqT p n (a w) φ + cardEqT p n (c w) φ) := by
  have hi : ∀ i, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (φ i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c i)) +
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (φ i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i)) =
        ∑ w ∈ N, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (φ i)) (ZeroFreeHalfPlane.aevalEqRange p (a w i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (φ i)) (ZeroFreeHalfPlane.aevalEqRange p (c w i))) := by
    intro i
    have e1 : ∑ w ∈ N, (ZeroFreeHalfPlane.aevalEqRange p (a w i) + ZeroFreeHalfPlane.aevalEqRange p (c w i)) =
        ∑ w ∈ N, (1 : ℝ≥0) • (ZeroFreeHalfPlane.aevalEqRange p (a w i) + ZeroFreeHalfPlane.aevalEqRange p (c w i)) := by simp
    rw [← measurePrimeIdentity (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hA i) (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hC i) (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hφ i),
      ConeOnePointTheory.addEqSum_5 H i, e1,
      ConeOnePointTheory.measurePrimeIdentity_18 N _ _ (fun w _ => (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo (H.ha w) i).add
        (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo (H.hc w) i)) (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hφ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NNReal.coe_one, one_mul, measurePrimeIdentity (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo (H.ha w) i) (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo (H.hc w) i)
      (MeasurableRealToNNRealToNNRealLeToTheory.indicatorMeasurableSetIoo hφ i)]
  have rhs : ∑ w ∈ N, (cardEqT p n (a w) φ + cardEqT p n (c w) φ) = ∑ w ∈ N, (cardEqT p n φ (a w) + cardEqT p n φ (c w)) :=
    Finset.sum_congr rfl fun w _ => by rw [unfoldSumCongrEq_7 (a w), unfoldSumCongrEq_7 (c w)]
  rw [rhs, unfoldSumCongrEq_7 (coneInProof_8 N a c), unfoldSumCongrEq_7 (coneInProof_7 N a c)]
  unfold cardEqT
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib

theorem measurableConditionIdentity (hW : IooCondition) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, MeasurableCondition n (a v))
    (hc : ∀ v, MeasurableCondition n (c v)) (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) {U : ι → Set ℝ} (measurableSetInProof_34 : ∀ i, MeasurableSet (U i))
    (hUdImpl : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = windowRange p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep (pairVariables E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ MeasurableCondition n φ ∧
      (∀ m, ∀ μ ∈ windowRange p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * gam_6 U γ m μ = toNNRealMin N (a - c) m μ ∧
        rangeFilter_2 n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * gam_6 U γ m μ = coneInProof_7 N a c m μ) ∧
      (spanRange_12 S n N U γ φ E₁ E₂ ⊞₂ subfieldInvFun N y).MatrixSubmonoidEndCondition ∧
      (∀ s : OnePoint (ZMod p), (spanRange_12 S n N U γ φ E₁ E₂ ⊞₂ subfieldInvFun N y).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) =
        labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s ⊞₂ fibZMod p N y s) ∧
      ∀ s : OnePoint (ZMod p), radius (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s ⊞₂ fibZMod p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (cardGam S n N (U q.2) q.1 E₁ E₂)) +
          submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (subfieldInvFun N y) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0,
      ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal := by
    refine ⟨fun v m i => if h : v ∈ N then Classical.choose (hconst v h m i) else 0, ?_⟩
    intro v hvImpl m i μ hμ
    simp only [hvImpl, ↓reduceDIte]
    exact Classical.choose_spec (hconst v hvImpl m i) μ hμ
  have H : ConeOnePointTheory.OnePointZModIooConditionData N n a c U ω := ⟨hW, ha, hc, hac, hk, hUdImpl, hUc, hω⟩
  set γ := ConeOnePointTheory.cardInProof_28 N n ω with gcdInProof_6
  set φ := ConeOnePointTheory.cardGam_2 N n a c U γ with hDerivativeIdentity_4
  have hγ : ∀ m, n ≤ m → γ m = 0 := by
    intro m hm
    funext i
    simp [gcdInProof_6, ConeOnePointTheory.cardInProof_28, not_lt.2 hm]
  have hφ : MeasurableCondition n φ := ConeOnePointTheory.measurableConditionCardGam H measurableSetInProof_34
  have hUI : ∀ i, U i ⊆ windowRange p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hsfin, -, hHsfin, -⟩ := spanRangeSubmoduleMatrix S hW hk hE measurableSetInProof_34 hUdImpl hUI γ hγ hφ
  have hA := measurableCondition_6 (N := N) hW ha hc hac
  have hC := measurableCondition_5 (N := N) hW ha hc hac
  have hCA : ∀ i, ∀ μ ∈ windowRange p, coneInProof_7 N a c i μ ≤ coneInProof_8 N a c i μ := fun i μ hμ =>
    (addBound_50 (N := N) hW ha hc hac i μ hμ).1
  have hSubMemPow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  have subgroupInProof_124 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hMatrixIdentity_4 : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_right hSubMemPow, ← NNReal.coe_le_coe]
    push_cast
    have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) subgroupInProof_124
    linarith
  have hMLeIntermediateField : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hoff : ∀ m μ, μ ∉ windowRange p → gam_6 U γ m μ = 0 := by
    intro m μ hμ
    unfold gam_6
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (ToNNRealLeIffLeCoeMeasurableRealToTheory.gamIdentity (hUI i)) μ
    rw [← h]
    simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  have hInvFun : ∀ j μ, μ ∉ windowRange p → φ j μ = 0 := by
    intro j μ hμ
    simp [hDerivativeIdentity_4, ConeOnePointTheory.cardGam_2, coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, hμ]
  have hCeq : (fun m μ => rangeFilter_2 n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * gam_6 U γ m μ) = coneInProof_7 N a c := by
    funext m μ
    by_cases hμ : μ ∈ windowRange p
    · exact ConeOnePointTheory.rangeFilterIdentity_2 H hμ m
    · simp [rangeFilter_2, hoff _ _ hμ, hInvFun _ _ hμ, coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, hμ]
  have hMvPolynomialIdentity_6 : (fun m μ => rangeFilter_2 n U γ φ m μ + gam_6 U γ m μ - (N.card : ℝ≥0)⁻¹ * gam_6 U γ m μ) =
      coneInProof_8 N a c := by
    funext m μ
    by_cases hμ : μ ∈ windowRange p
    · have hle : (N.card : ℝ≥0)⁻¹ * gam_6 U γ m μ ≤ rangeFilter_2 n U γ φ m μ + gam_6 U γ m μ :=
        (mul_le_of_le_one_left (by positivity) hSubMemPow).trans le_add_self
      have e1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ConeOnePointTheory.cardEqSub H m hμ)
      have e2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ConeOnePointTheory.rangeFilterIdentity_2 H hμ m)
      simp only [NNReal.coe_mul, NNReal.coe_add, ConeOnePointTheory.cardIdentity_19 N hk, NNReal.coe_inv,
        NNReal.coe_natCast] at e1 e2
      rw [ConeOnePointTheory.sumIdentity_48 H m hμ] at e2
      apply NNReal.eq
      rw [NNReal.coe_sub hle, ConeOnePointTheory.sumIdentity_64 H m hμ]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      linear_combination e2 + e1
    · simp [rangeFilter_2, hoff _ _ hμ, hInvFun _ _ hμ, coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, hμ]
  have hT : ∀ s : OnePoint (ZMod p), (spanRange_12 S n N U γ φ E₁ E₂).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) =
      labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s := by
    intro s
    rw [hHsfin s, hMvPolynomialIdentity_6, hCeq]
  have hSubmoduleMatrixEqFix : ∀ s, IsFixedByStabilizer Z (fibZMod p N y s) := fun s => by
    refine IncludeFinTwoArrowEquivTheory.submoduleMatrix_32 (fun v hvImpl => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    simpa only [OnePointMeasurableRealToNNRealTheory.invFunEqU] using hy w hw
  have isCoprimeInProof_29 : ∀ {b e : ℕ → ℝ → ℝ≥0}, MeasurableCondition n b → MeasurableCondition n e → ∀ (t : OnePoint (ZMod p)) (x : W.M.F),
      IsFixedByStabilizer Z x → conePairing (labSpanRange S n b e E₁ E₂ t) x = 0 := fun hb he t x hx =>
    matrixEqZero_3 hZImpl (ConeOnePointTheory.matrixCondition_29 S hb he hE t) (OnePointConeTheory.submoduleMatrix_2.submoduleMatrix_66 S hb he hE t) hx
  have hcondImpl : ∀ s : OnePoint (ZMod p), conePairing ((spanRange_12 S n N U γ φ E₁ E₂).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s))
      ((subfieldInvFun N y).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) ≤ conePairing (spanRange_12 S n N U γ φ E₁ E₂) (subfieldInvFun N y) := by
    intro s
    rw [hT s, subfieldSubmoduleIdentity, isCoprimeInProof_29 hA hC s _ (hSubmoduleMatrixEqFix s), matrixIdentity]
    have hpc : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        0 ≤ conePairing (γ q.1 q.2 • cardGam S n N (U q.2) q.1 E₁ E₂) (subfieldInvFun N y) := by
      intro q hq
      rw [matrixIdentity, matrixIdentity_2, cardGam, matrixIdentity_2]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      refine le_trans (le_of_eq ?_) (matrixBound_45 N y _)
      refine (Finset.sum_eq_zero fun v hvImpl => Finset.sum_eq_zero fun w _ => ?_).symm
      rw [matrixIdentity]
      exact isCoprimeInProof_29 (ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq))
        (ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableConditionGt (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq).le) w _ (hy v hvImpl)
    have hcc : 0 ≤ conePairing (subfieldInvFun N y) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
      rw [matrixIdentity]
      refine le_trans (le_of_eq ?_) (matrixBound_18 N y _)
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      rw [matrixIdentity]
      exact isCoprimeInProof_29 hφ hφ _ _ (hy w hw)
    have prodMulDistribHprod := ConeOnePointTheory.matrixBound_11 (Finset.range n ×ˢ Finset.univ)
      (fun q : ℕ × ι => γ q.1 q.2 • cardGam S n N (U q.2) q.1 E₁ E₂) (subfieldInvFun N y)
    unfold spanRange_12
    refine le_trans (add_nonneg ?_ hcc) (matrixBound _ _ _)
    rw [matrixIdentity]
    exact (Finset.sum_nonneg hpc).trans prodMulDistribHprod
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨ConeOnePointTheory.cardEqSub H m hμ, ConeOnePointTheory.rangeFilterIdentity_2 H hμ m⟩,
    hsfin.box (submonoidEnd_4 N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [submonoidEnd.antisymmMatrixBoundEq_2 _ _ _ (hcondImpl s), hT s, subfieldSubmoduleIdentity]
  have hn : radius (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s ⊞₂ fibZMod p N y s) ^ 2 =
      radius (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s) ^ 2 + radius (fibZMod p N y s) ^ 2 :=
    ConeOnePointTheory.powIdentity_117 hZImpl (ConeOnePointTheory.matrixCondition_29 S hA hC hE s)
      (OnePointConeTheory.submoduleMatrix_2.submoduleMatrix_66 S hA hC hE s) (hSubmoduleMatrixEqFix s)
  have hTT : radius (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s) ^ 2 =
      cardEqT p n (coneInProof_8 N a c) (coneInProof_8 N a c) + cardEqT p n (coneInProof_7 N a c) (coneInProof_7 N a c) := by
    rw [← matrixEqPow]
    exact matrixEqAdd_2 S hA hA hC hC hCA hCA hE s
  have logHeightInProof_8 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), MeasurableCondition n (gam_5 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_16 (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq)
  have hpreimageSub : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), MeasurableCondition n (gam_4 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_18 (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq) hSubMemPow
  have hpiece : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (cardEqT p n (coneInProof_8 N a c) (gam_5 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) +
        cardEqT p n (coneInProof_7 N a c) (gam_4 (U q.2) q.1 (N.card : ℝ≥0)⁻¹)) ≤
      (γ q.1 q.2 : ℝ) * submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (cardGam S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← matrixEqAdd_2 S hA (logHeightInProof_8 q hq) hC (hpreimageSub q hq) hCA (fun i μ _ => ToNNRealLeIffLeCoeMeasurableRealToTheory.unfoldLeRflLe hMatrixIdentity_4 i μ) hE s]
    refine matrixLeSubmonoidEnd S hW (measurableSetInProof_34 q.2) (hUI q.2) (hMLeIntermediateField q hq) hk hE ha hc hac (fun v => ω v q.1 q.2)
      (fun v hvImpl μ hμ => hω v hvImpl q.1 q.2 μ hμ) ?_ hZImpl hy s
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans one_pos (ConeOnePointTheory.oneStrictBound_4 hW (hUI q.2 hμ))
    rw [ConeOnePointTheory.subEqToNNReal N hω q.1 q.2 hμ0 hμ]
    have hg : ConeOnePointTheory.toNNRealMin_2 N ω q.1 q.2 ≠ 0 := by
      intro hg0
      apply h0
      simp only [gcdInProof_6, ConeOnePointTheory.cardInProof_28, hg0, zero_div, ite_self]
    exact mul_pos (pos_iff_ne_zero.2 hg) (Real.toNNReal_pos.2 hμ0)
  have hsum := Finset.sum_le_sum hpiece
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hDrestrict : ∑ w ∈ N, (cardEqT p n (a w) φ + cardEqT p n (c w) φ) ≤ submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
      (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [submonoidEnd.matrixIdentity_49, Finset.sum_map]
    simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [matrixIdentity, ← zModIdentity_31 S hφ hE w]
    refine le_trans (le_of_eq ?_) (matrixBound _ _ _)
    rw [matrixIdentity (labSpanRange S n φ φ E₁ E₂ w), matrixEqAdd_2 S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, isCoprimeInProof_29 hφ hφ w _ (hy w hw), add_zero]
  have hDy : radius (fibZMod p N y s) ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (subfieldInvFun N y) := by
    have h1 : radius (subfieldInvFun N y) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, conePairing (y w) (labSpanRange S n (a v) (c v) E₁ E₂ v) ≤
        submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
            (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (subfieldInvFun N y) :=
      matrixLeSubmonoidEnd_2 N y fun w => labSpanRange S n (a w) (c w) E₁ E₂ w
    have h0 : ∑ v ∈ N, ∑ w ∈ N, conePairing (y w) (labSpanRange S n (a v) (c v) E₁ E₂ v) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        rw [matrixIdentity]
        exact isCoprimeInProof_29 (ha v) (hc v) v _ (hy w hw)
    have hlab : (fun v => y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
            (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) = (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) := funext fun v => boxMidIdentityEq _ _
    have sqrtLog_7 : radius (fibZMod p N y s) = radius (subfieldInvFun N y) := by rw [← subfieldSubmoduleIdentity N y s, submonoidEnd.matrixIdentityMatrixEq]
    rw [hlab, h0, add_zero, ← sqrtLog_7] at h1
    exact h1
  have hSumIdentityIdentity_4 := sumIdentity_357 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => gam_5 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hA logHeightInProof_8 hφ (fun i => ConeOnePointTheory.rangeIdentity_44 H i)
  have hAlgebraMapEqPolynomial_2 := sumIdentity_357 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => gam_4 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hC hpreimageSub hφ (fun i => ConeOnePointTheory.rangeIdentity_49 H i)
  beta_reduce at hSumIdentityIdentity_4 hAlgebraMapEqPolynomial_2
  have hTargetEqBy := addEqSum_14 H hφ hA hC
  rw [hn, hTT]
  linarith

end ZeroFreeHalfPlane.Cone
