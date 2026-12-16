module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ZModEqSpanRange
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.DistLeMatrix
public import P.GaloisPrimeEstimates.TowerConstants.IoiBound
public import P.PrimeDigitModels.FibDistanceBounds.SpanRangeIdentity
public import P.LogMeasureWeights.ConePointAverages.ValuationIdentity
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

open Classical in
theorem univIdentity_46 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (c : Core W) {k : ℕ} (ν : Fin k → ℤ)
    (x : OnePoint (ZMod p) → c.W'.M.F) (z : OnePoint (AlgebraicClosure (ZMod p)) → W.M.F)
    (hz : ∀ v, z (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      c.evalEqZero_2 (x (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))))
    (s : ZMod p) :
    frobeniusLimit p (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p)))) z
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
    c.evalEqZero_2 (fibZMod p (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))) x (s : OnePoint (ZMod p))) := by
  classical
  have hr : ∀ u : ZMod p, onePointEmbedding (K := AlgebraicClosure (ZMod p)) p (u : OnePoint (ZMod p)) =
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := fun u => rfl
  have hri : ∀ i : ℤ, onePointEmbedding (K := AlgebraicClosure (ZMod p)) p ((i : ZMod p) : OnePoint (ZMod p)) =
      ((i : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    intro i
    rw [hr, map_intCast]
  unfold fibZMod
  show _ = FiniteMassSubmoduleSystem.mapFiltration c.φ (c.logLeNatAbs Unit) _
  rw [← appRangeCondition (p := p) (φ := c.φ) (hφ := c.logLeNatAbs Unit), hr s]
  have hN : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))).map
      (onePointEmbedding (K := AlgebraicClosure (ZMod p)) p) =
      Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply rangeConditionOnePointEq
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [hz i]
  have hinv : Function.invFun (onePointEmbedding (K := AlgebraicClosure (ZMod p)) p)
      (((ν i : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      (((ν i : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hri (ν i)]
    exact Function.leftInverse_invFun (onePointEmbedding (K := AlgebraicClosure (ZMod p)) p).injective _
  rw [hinv]
  rfl


theorem distLeSqrt_11 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
    {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
    {m : ℕ} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hptImpl : ∀ i μ, |(a i μ : ℝ) - b i μ| ≤ δ) (hsupp : ∀ i μ, a i μ ≠ b i μ → i < m ∧ μ ∈ Set.Icc A B) :
    dist (spanRange S n a E) (spanRange S n b E) ≤ δ * Real.sqrt (m * Real.log (B / A)) := by
  set L := Real.log (B / A) with hL
  have hL0Impl : 0 ≤ L := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hsq := Cone.distEqFinrankZMod S ha hb hE
  have htermImpl : ∀ i ∈ Finset.range n, ArithmeticProofFramework.PrimePowerModules.hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (b i)) ≤
      if i < m then δ ^ 2 * L else 0 := by
    intro i _
    split_ifs with himImpl
    · exact ZeroFreeHalfPlane.HcposHceilTheory.ioiBound hA hAB hδ (hptImpl i) (fun μ hNeInProof => (hsupp i μ hNeInProof).2)
    · have hab : a i = b i := by
        funext μ
        by_contra hNeInProof
        exact himImpl (hsupp i μ hNeInProof).1
      rw [hab]
      unfold ArithmeticProofFramework.PrimePowerModules.hasSumGtSum
      simp
  have hbound : Cone.finrankZMod p n a b ≤ m * (δ ^ 2 * L) := by
    unfold Cone.finrankZMod
    refine (Finset.sum_le_sum htermImpl).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg δ) hL0Impl)
    have hc : ((Finset.range n).filter fun i => i < m).card ≤ m := by
      calc ((Finset.range n).filter fun i => i < m).card ≤ (Finset.range m).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
        _ = m := Finset.card_range m
    exact_mod_cast hc
  have hd : dist (spanRange S n a E) (spanRange S n b E) ≤ Real.sqrt (m * (δ ^ 2 * L)) := by
    rw [← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (hsq ▸ hbound)
  have he : Real.sqrt (m * (δ ^ 2 * L)) = δ * Real.sqrt (m * L) := by
    rw [show (m : ℝ) * (δ ^ 2 * L) = δ ^ 2 * (m * L) by ring, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ]
  rw [he] at hd
  exact hd



theorem measurableCondition_4 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition m a) (hmn : m ≤ n) : MeasurableCondition n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (le_trans hmn hj)⟩

theorem measurableCondition_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem coneBound_2 {n k : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i μ, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hd : ∀ m μ, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    MeasurableCondition n (a - Cone.toNNRealInProof_6 k a c) ∧ MeasurableCondition n (c + Cone.toNNRealInProof_6 k a c) ∧
      ∀ i μ, (c + Cone.toNNRealInProof_6 k a c) i μ ≤ (a - Cone.toNNRealInProof_6 k a c) i μ ∧
        (a - Cone.toNNRealInProof_6 k a c) (i + 1) μ ≤ (c + Cone.toNNRealInProof_6 k a c) i μ := by
  have h2 : ∀ i μ, c i μ + Cone.toNNRealInProof_6 k a c i μ + Cone.toNNRealInProof_6 k a c i μ ≤ a i μ := by
    intro i μ
    unfold Cone.toNNRealInProof_6
    split_ifs with he
    · simp [he]
    · rcases hd i μ with h | ⟨h1, -⟩
      · exact absurd h he
      · rw [← NNReal.coe_le_coe]
        push_cast
        rcases le_or_gt μ 0 with hμ | hμ
        · rw [Real.toNNReal_of_nonpos hμ]; simp; exact_mod_cast (hac i μ).1
        · rw [Real.coe_toNNReal _ hμ.le]
          have : μ / k + μ / k = 2 * μ / k := by ring
          linarith
  have heightBound_8 : ∀ i μ, c i μ + Cone.toNNRealInProof_6 k a c i μ ≤ a i μ - Cone.toNNRealInProof_6 k a c i μ := by
    intro i μ
    exact le_tsub_of_add_le_right (h2 i μ)
  have hmeas : ∀ m, Measurable (Cone.toNNRealInProof_6 k a c m) := by
    intro m
    unfold Cone.toNNRealInProof_6
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hmeas m), ⟨MatrixFrameConeData, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hmeas m), ⟨MatrixFrameConeData, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun i μ => ⟨heightBound_8 i μ, ?_⟩⟩
  · exact (tsub_le_self).trans (hOneLePow m μ)
  · show a (m + 1) μ - _ ≤ a m μ - _
    exact (tsub_le_self.trans (hac m μ).2).trans (le_add_right le_rfl |>.trans (heightBound_8 m μ))
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    show a m μ - _ = 0
    rw [h0]; simp
  · exact (heightBound_8 m μ).trans (tsub_le_self.trans (hOneLePow m μ))
  · show c (m + 1) μ + _ ≤ c m μ + _
    exact ((heightBound_8 (m + 1) μ).trans (tsub_le_self.trans (hac m μ).2)).trans le_self_add
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    have h1 : c m μ = 0 := by rw [hc.2.2.2 m hm]; rfl
    show c m μ + Cone.toNNRealInProof_6 k a c m μ = 0
    simp [Cone.toNNRealInProof_6, h0, h1]
  · show a (i + 1) μ - _ ≤ c i μ + _
    exact (tsub_le_self.trans (hac i μ).2).trans le_self_add

theorem unfoldFilterFalseOfMem (ω : TotalDegreeRegularCondition) (ε : ℝ) (hε : 0 ≤ ε) (Q : Nat.Primes → Prop)
    (hQ : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Q P) : ω.EvalGtNcardCondition ε Q := by
  classical
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition
  rw [Finset.filter_false_of_mem fun P hP => not_not.2 (hQ P (ω.naturalInProof P hP))]
  simpa using hε

theorem submoduleMatrix_12 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} (Z : MixedSampleSpace → Γ) :
    ResidueGeometry.IsFixedByStabilizer Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [RadialMetricAction.valueEqZero_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [RadialMetricAction.valueEqZero_3]

end ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory
