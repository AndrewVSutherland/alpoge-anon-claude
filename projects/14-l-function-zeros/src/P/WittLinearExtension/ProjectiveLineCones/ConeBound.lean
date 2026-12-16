module
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.LogMeasureWeights.ConePointApproximation.MeasurePrimeBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem distEqMatrix_4 (x y : W.M.F) : dist x y ^ 2 = conePairing x x + conePairing y y - 2 * conePairing x y := by
  simp only [conePairing, dist_self]
  ring

theorem measurePrimeBound_6 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h)
    (coneInProof_47 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) : weightInner p f h ≤ weightInner p g h + √(hasSumGtSum p g f) * √(weightInner p h h) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hd : Measurable fun μ => nndist (g μ) (f μ) := hg.nndist hf
  have hdb : ∃ C : ℝ≥0, ∀ μ, nndist (g μ) (f μ) ≤ C := ⟨B + A, fun μ => by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq]
    push_cast
    have h1 := NNReal.coe_le_coe.2 (hA μ)
    have h2 := NNReal.coe_le_coe.2 (hB μ)
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    rw [abs_le]; constructor <;> linarith⟩
  have key := ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.GeneralPositionImpl.measurePrimeBound_3 (p := p) hd hdb hh coneInProof_47
  have hdd : weightInner p (fun μ => nndist (g μ) (f μ)) (fun μ => nndist (g μ) (f μ)) = hasSumGtSum p g f := by
    unfold weightInner hasSumGtSum
    congr 1
    funext μ
    rw [coe_nndist, NNReal.dist_eq, ← _root_.sq, sq_abs]
  rw [hdd] at key
  have i1Impl := ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.GeneralPositionImpl.integrableGtMeasure_8 (p := p) hf ⟨A, hA⟩ hh coneInProof_47
  have i2Impl := ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.GeneralPositionImpl.integrableGtMeasure_8 (p := p) hg ⟨B, hB⟩ hh coneInProof_47
  have i3Impl := ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.GeneralPositionImpl.integrableGtMeasure_8 (p := p) hd hdb hh coneInProof_47
  have hsub : weightInner p f h - weightInner p g h ≤ weightInner p (fun μ => nndist (g μ) (f μ)) h := by
    unfold weightInner
    rw [← integral_sub i1Impl i2Impl]
    refine integral_mono (i1Impl.sub i2Impl) i3Impl fun μ => ?_
    show (f μ : ℝ) * h μ - g μ * h μ ≤ (nndist (g μ) (f μ) : ℝ) * h μ
    have h1 : (f μ : ℝ) - g μ ≤ (nndist (g μ) (f μ) : ℝ) := by
      rw [coe_nndist, NNReal.dist_eq, abs_sub_comm]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg (h μ))
    have h3 : ((f μ : ℝ) - g μ) * h μ = (f μ : ℝ) * h μ - g μ * h μ := by ring
    linarith
  linarith

theorem rangeBound_71 {r : ℕ} (n : ℕ) {a b : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (coneInProof_47 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (wt : Fin (r + 1) → ℝ) {W : ℝ}
    (hW : ∀ i, |wt i| ≤ W) :
    ∑ i, wt i * ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i j)) h ≤
      ∑ i, wt i * ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) h +
        (r + 1) * n * W * √(weightInner p h h) * √(∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (b i) (a i)) := by
  have hIooIdentity : MeasurableSet (ArithmeticProofFramework.PrimePowerModules.windowRange p) := by unfold ArithmeticProofFramework.PrimePowerModules.windowRange; exact measurableSet_Ioo
  have hcmImpl : ∀ c : FinSignTypeAttributeData r, MeasurableConditionCondition n c → ∀ i j, Measurable (ZeroFreeHalfPlane.aevalEqRange p (c i j)) := fun c hc i j =>
    ((hc i).1 j).indicator hIooIdentity
  have hcb : ∀ c : FinSignTypeAttributeData r, MeasurableConditionCondition n c → ∀ i j, ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (c i j) μ ≤ B := fun c hc i j => by
    obtain ⟨B, hB⟩ := (hc i).2.1
    refine ⟨B, fun μ => ?_⟩
    classical
    unfold ZeroFreeHalfPlane.aevalEqRange
    rw [Set.indicator_apply]
    split_ifs
    exacts [hB j μ, by positivity]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (b i) (a i) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨C, hC⟩ : ∃ C, C = √(weightInner p h h) := ⟨_, rfl⟩
  rw [← hC]
  have hC0Impl : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have hNndist : ∀ i j, 0 ≤ hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) (ZeroFreeHalfPlane.aevalEqRange p (a i j)) := fun i j =>
    integral_nonneg fun μ => sq_nonneg _
  have hle : ∀ i, ∀ j ∈ Finset.range n, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) (ZeroFreeHalfPlane.aevalEqRange p (a i j)) ≤ X := by
    intro i j hj
    rw [hX]
    calc hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) (ZeroFreeHalfPlane.aevalEqRange p (a i j)) ≤ ZeroFreeHalfPlane.Cone.finrankZMod p n (b i) (a i) :=
          Finset.single_le_sum (f := fun j => hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) (ZeroFreeHalfPlane.aevalEqRange p (a i j)))
            (fun j _ => hNndist i j) hj
      _ ≤ ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (b i) (a i) :=
          Finset.single_le_sum (f := fun i => ZeroFreeHalfPlane.Cone.finrankZMod p n (b i) (a i))
            (fun i _ => Finset.sum_nonneg fun j _ => hNndist i j) (Finset.mem_univ i)
  have hΔ : ∀ i, ∀ j ∈ Finset.range n,
      |weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i j)) h - weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) h| ≤ C * √X := by
    intro i j hj
    have h1 := measurePrimeBound_6 (p := p) (hcmImpl a ha i j) (hcb a ha i j) (hcmImpl b hb i j) (hcb b hb i j) hh coneInProof_47
    have h2 := measurePrimeBound_6 (p := p) (hcmImpl b hb i j) (hcb b hb i j) (hcmImpl a ha i j) (hcb a ha i j) hh coneInProof_47
    have hs : hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a i j)) (ZeroFreeHalfPlane.aevalEqRange p (b i j)) = hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) (ZeroFreeHalfPlane.aevalEqRange p (a i j)) := by
      unfold hasSumGtSum; congr 1; funext μ; ring
    rw [hs, ← hC] at h2
    rw [← hC] at h1
    have h3 : √(hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) (ZeroFreeHalfPlane.aevalEqRange p (a i j))) ≤ √X := Real.sqrt_le_sqrt (hle i j hj)
    have h4 := mul_le_mul_of_nonneg_right h3 hC0Impl
    rw [abs_le]; constructor <;> linarith
  have mulLeAdd : ∀ i, wt i * ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i j)) h -
      wt i * ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) h ≤ W * (n * (C * √X)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hW i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hW i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hΔ i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mulLeAdd i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem distEqCone_3 (hZImpl : IsUniformLocal Z) {a b : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) (v : SpecAlgebraicClosureCarrier) :
    dist (coneRev S n a Z v) (coneRev S n b Z v) ^ 2 = ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (a i) (b i) := by
  have hE : IsUniformLocal fun o => Z o 0 := ((iffCardSubmoduleIndep (E := fun i o => Z o i)).1 hZImpl).1 0
  rw [distEqMatrix_4, matrixIdentity_32 S ha ha hZImpl v, matrixIdentity_32 S hb hb hZImpl v, matrixIdentity_32 S ha hb hZImpl v]
  unfold coneInProof_3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ZeroFreeHalfPlane.Cone.distEqFinrankZMod S (ha i) (hb i) hE, distEqMatrix_4, ZeroFreeHalfPlane.Cone.matrixIdentity_47 S (ha i) (ha i) hE,
    ZeroFreeHalfPlane.Cone.matrixIdentity_47 S (hb i) (hb i) hE, ZeroFreeHalfPlane.Cone.matrixIdentity_47 S (ha i) (hb i) hE]

theorem coneBound_5 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : FinSignTypeAttributeData r, MeasurableConditionCondition n a → MeasurableConditionCondition n b →
    coneInProof_9 p n a ≤ coneInProof_9 p n b + K * √(∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (b i) (a i)) := by
  refine ⟨(r + 1) * n * 1 * √(weightInner p (fun _ => 1) (fun _ => 1)), by positivity, fun a b ha hb => ?_⟩
  have hm : ∀ c : FinSignTypeAttributeData r, coneInProof_9 p n c =
      ∑ i, (1 : ℝ) * ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i j)) (fun _ => 1) := by
    intro c
    unfold coneInProof_9 ZeroFreeHalfPlane.Cone.eNNRealLeMetric
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold weightMass weightInner
    simp
  rw [hm a, hm b]
  exact rangeBound_71 n ha hb measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => 1) fun _ => by simp

theorem coneBound_6 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : FinSignTypeAttributeData r, MeasurableConditionCondition n a → MeasurableConditionCondition n b →
    matrixZModRange p n a ≤ matrixZModRange p n b + K * √(∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (b i) (a i)) := by
  have hIooIdentity : MeasurableSet (ArithmeticProofFramework.PrimePowerModules.windowRange p) := by unfold ArithmeticProofFramework.PrimePowerModules.windowRange; exact measurableSet_Ioo
  have hh : Measurable (ZeroFreeHalfPlane.aevalEqRange p fun μ : ℝ => μ.toNNReal) := measurable_real_toNNReal.indicator hIooIdentity
  have coneInProof_47 : ∃ B : ℝ≥0, ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ ≤ B := ⟨(p : ℝ≥0), fun μ => by
    classical
    unfold ZeroFreeHalfPlane.aevalEqRange
    rw [Set.indicator_apply]
    split_ifs with hμ
    · rw [Real.toNNReal_le_iff_le_coe]
      have h2 : μ < p := by simp only [ArithmeticProofFramework.PrimePowerModules.windowRange, Set.mem_Ioo] at hμ; exact hμ.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      push_cast
      linarith
    · exact by positivity⟩
  refine ⟨(r + 1) * n * r * √(weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ : ℝ => μ.toNNReal) (ZeroFreeHalfPlane.aevalEqRange p fun μ : ℝ => μ.toNNReal)),
    by positivity, fun a b ha hb => ?_⟩
  have hd : ∀ c : FinSignTypeAttributeData r, matrixZModRange p n c = ∑ i, (2 * matrixZMod r i) *
      ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ : ℝ => μ.toNNReal) := by
    intro c
    unfold matrixZModRange
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd a, hd b]
  refine rangeBound_71 n ha hb hh coneInProof_47 _ fun i => ?_
  unfold matrixZMod
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hi0Impl : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
