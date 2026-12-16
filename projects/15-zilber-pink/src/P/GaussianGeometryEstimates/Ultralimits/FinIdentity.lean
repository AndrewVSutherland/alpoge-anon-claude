module

public import P.GaussianGeometryMethod.UltralimitSequences.DistNonnegLeOfForallPosLeAddLe
import P.GaussianGeometryMethod.UltralimitSequences.ZModGtSub

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ] {𝔭 : valuationSubringInProof}

theorem Top.logHeightLeFinrank_3 {W : ConeActMulActionDepthData R} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ matrixInProof w Θ) (x : W.X) : W.limUnderAtTop 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + matrixInProof x Θ := by
  set p := W.ν 𝔭 (w ⊞ Θ)
  have hcol : ∀ y y', (W.limUnderAtTop 𝔭 y p - W.D y) + (W.limUnderAtTop 𝔭 y' p - W.D y') ≤
      W.limUnderAtTop 𝔭 (y ⊞ y') p - W.D (y ⊞ y') := by
    intro y y'
    have := W.col (fun _ : Unit => 𝔭) (fun _ => p) y y' (fun _ => hWeightedHomogeneousComponent)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    simp only [Finset.univ_unique, Finset.sum_singleton, hd, one_mul] at this
    linarith
  have hb0Impl : ∀ q, W.limUnderAtTop 𝔭 0 q = 0 := fun q => by
    simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using W.natAbsEqMul 𝔭 0 x q hWeightedHomogeneousComponent
  have hupImpl : ∀ y, W.limUnderAtTop 𝔭 y p - W.D y ≤ idealEqLog y * idealEqLog Θ := by
    intro y
    have hl := W.subLeDist_3 𝔭 y 0 p (W.ν 𝔭 w) hWeightedHomogeneousComponent
    rw [hb0Impl, hb0Impl, sub_zero, sub_zero] at hl
    have hAevalEqPow : dist p (W.ν 𝔭 w) ≤ idealEqLog Θ :=
      (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (by rw [dist_comm]; exact MetricSpaceZeroMulActionCombClass.distBound_71 w Θ)
    have := hw y
    nlinarith [mul_le_mul_of_nonneg_left hAevalEqPow (dist_nonneg : 0 ≤ dist y 0)]
  have hΘ : idealEqLog Θ ^ 2 ≤ W.limUnderAtTop 𝔭 Θ p - W.D Θ := by
    rw [hD, sub_zero, MetricSpaceZeroMulActionCombClass.powEqFinrank]
    refine le_trans ?_ (W.matrixBound_9 𝔭 Θ _ hWeightedHomogeneousComponent)
    have := MetricSpaceZeroMulActionCombClass.hMatrixBound_8 Θ w Θ
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity Θ w] at this
    linarith
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (idealEqLog x ^ 2 / 2) fun ς renamingInProof_10 _ => ?_
  have h1 := hcol Θ (ς • x)
  simp only [W.natAbsEqMul 𝔭 ς x p hWeightedHomogeneousComponent, W.natAbsEqMul_2] at h1
  have h2 := hupImpl (Θ ⊞ ς • x)
  have hn2 : idealEqLog (Θ ⊞ ς • x) ^ 2 = idealEqLog Θ ^ 2 + ς ^ 2 * idealEqLog x ^ 2 + 2 * ς * matrixInProof x Θ := by
    simp only [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, MetricSpaceZeroMulActionCombClass.matrixIdentity_9, MetricSpaceZeroMulActionCombClass.matrixIdentity_90,
      MetricSpaceZeroMulActionCombClass.matrixIdentity Θ x]
    ring
  have hGeomMeanLeArithMeanWeighted : idealEqLog (Θ ⊞ ς • x) * idealEqLog Θ ≤ (idealEqLog (Θ ⊞ ς • x) ^ 2 + idealEqLog Θ ^ 2) / 2 := by
    nlinarith [sq_nonneg (idealEqLog (Θ ⊞ ς • x) - idealEqLog Θ)]
  have hm : (ς : ℝ) * (W.limUnderAtTop 𝔭 x p - W.D x) ≤ ς * (matrixInProof x Θ + ς * (idealEqLog x ^ 2 / 2)) := by nlinarith
  have := le_of_mul_le_mul_left hm (NNReal.coe_pos.2 renamingInProof_10)
  linarith

private theorem distEqMul_7 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z)
    (hc : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * idealEqLog (W.K Z b) := by
  have ht : a + t • b = (a + s • b) + (t - s) • b := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hst]
  have hx := W.addIdentity_24 h (a + s • b) ((t - s) • b)
  rw [W.combIdentityFamEq h, ← ht] at hx
  have hm : ∀ c, W.K Z c ∈ Set.range (W.K Z) := fun c => ⟨c, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans ?_
    rw [hx, ← NNReal.coe_sub hst, ← MetricSpaceZeroMulActionCombClass.valuationIdentity_3]
    exact MetricSpaceZeroMulActionCombClass.distBound_71 _ _
  ·
    have hb0Impl : ∀ p, W.limUnderAtTop 𝔭 0 p = 0 := fun p => by
      simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using W.natAbsEqMul 𝔭 0 (W.K Z b) p hWeightedHomogeneousComponent
    have hl := W.subLeDist_3 𝔭 (W.K Z b) 0 (W.ν 𝔭 (W.K Z (a + t • b))) (W.ν 𝔭 (W.K Z (a + s • b))) hWeightedHomogeneousComponent
    have c1 := hc _ (hm (a + t • b)) _ (hm b)
    have c2 := hc _ (hm (a + s • b)) _ (hm b)
    simp only [ConeActMulActionDepthData.contDiffAtEqFderiv, sub_eq_zero] at c1 c2
    rw [hb0Impl, hb0Impl, c1, c2, sub_zero, sub_zero] at hl
    have hip : matrixInProof (W.K Z (a + t • b)) (W.K Z b) - matrixInProof (W.K Z (a + s • b)) (W.K Z b) =
        (t - s) * idealEqLog (W.K Z b) ^ 2 := by
      rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, ht]
      simp only [W.matrixEqMin h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub hst, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hd : dist (W.K Z b) 0 = idealEqLog (W.K Z b) := rfl
    rw [hip, hd, dist_comm (W.ν 𝔭 _)] at hl
    rcases (dist_nonneg : 0 ≤ dist (W.K Z b) 0).eq_or_lt with h0 | h0
    · rw [hd] at h0; rw [← h0, mul_zero]; exact dist_nonneg
    · rw [sq, ← mul_assoc] at hl
      exact le_of_mul_le_mul_right (by linarith) h0

theorem matrixPos_3 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z)
    (hc : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) (a b) :
    W.SubmoduleMatrixCondition_3 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  let γ : ℝ≥0 → W.B 𝔭 := fun u => W.ν 𝔭 (W.K Z (a + u • b))
  have h0 : γ 0 = W.ν 𝔭 (W.K Z a) := by simp [γ]
  have h1 : γ 1 = W.ν 𝔭 (W.K Z a ⊞ W.K Z b) := by simp [γ, W.addIdentity_24 h]
  have hlowImpl : ∀ T : ℝ≥0, matrixInProof x (W.K Z a) + T * matrixInProof x (W.K Z b) ≤ W.limUnderAtTop 𝔭 x (γ T) := fun T => by
    refine le_trans ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogeneousComponent)
    rw [W.addIdentity_24 h, W.combIdentityFamEq h, ← MetricSpaceZeroMulActionCombClass.matrixIdentity_90]
    exact MetricSpaceZeroMulActionCombClass.hMatrixBound_8 _ _ _
  have key : W.limUnderAtTop 𝔭 x (γ 0) + matrixInProof x (W.K Z b) ≤ W.limUnderAtTop 𝔭 x (γ 1) := by
    refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (W.limUnderAtTop 𝔭 x (γ 0) - matrixInProof x (W.K Z a)) fun ε hε hSubMemPow => ?_
    have he : (ε : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_inv]; exact mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hε.ne')
    have coefficientNormInProof : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε).2 hSubMemPow
    have hIccEqNNReal : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast hSubMemPow⟩
    have hg : γ 1 = IsCompleteCAT0.geodesicPoint (γ 0) (γ ε⁻¹) ε := by
      refine IsCompleteCAT0.pIdentity hIccEqNNReal ?_ ?_
      · show dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) ≤
          ε * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.distEqMul_7 hWeightedHomogeneousComponent h hc a b zero_le_one,
          W.distEqMul_7 hWeightedHomogeneousComponent h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_mul]
        rw [← mul_assoc, he, one_mul]
      · show dist (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ≤
          (1 - ε) * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.distEqMul_7 hWeightedHomogeneousComponent h hc a b coefficientNormInProof, W.distEqMul_7 hWeightedHomogeneousComponent h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
        exact le_of_eq (by linear_combination (idealEqLog (W.K Z b)) * he)
    have hcvImpl := W.distSubZero 𝔭 x hWeightedHomogeneousComponent (γ 0) (γ ε⁻¹) ε hIccEqNNReal
    rw [← hg] at hcvImpl
    have hm := mul_le_mul_of_nonneg_left (hlowImpl ε⁻¹) (NNReal.coe_nonneg ε)
    rw [mul_add, ← mul_assoc, he, one_mul] at hm
    have ha := W.matrixBound_9 𝔭 x (W.K Z a) hWeightedHomogeneousComponent
    linarith
  rwa [h0, h1] at key

end ConeActMulActionDepthData

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c) {σ : Type} [Fintype σ] {𝔭 : valuationSubringInProof}

theorem matrixIdentity_245 (hn : 0 < R.n) {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.logHeightLeFinrank_2 (z α)) {w : σ × Fin R.n → ℝ≥0}
    (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = matrixInProof (W.K Z w) (W.K Z (elimInProof_19 o t)) := by
  rw [W.sumIdentity_75 hn h, W.toConeActMulActionDepthData.matrixEqMin (ConeActMulActionDepthData.FamImpl.famInProof_2 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [eNNRealLeMetric, elimInProof_19, elimInProof_7, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [hj']) (by simp), ← ht α]
  simp only [↓reduceIte]
  rcases le_or_gt (j : ℕ) (o α) with hj | hj
  · rw [min_eq_left hj]; ring
  · rcases hw α j (Fin.lt_def.2 hj) with h0 | h0 <;> simp [h0]

theorem topInProof_21 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 𝔭.depth R = 1) {Z : σ → submoduleProjectiveVarieties} {z}
    (h : R.LocMeasureCondition_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.logHeightLeFinrank_2 (z α)) :
    W.toConeActMulActionDepthData.Top 𝔭 (W.K Z (elimInProof_19 o t)) := by
  intro x
  set w := W.K Z (elimInProof_19 o t)
  have hDw : W.D w = matrixInProof w w := W.matrixIdentity_245 hn h o (fun α => (ht α).2) (w := elimInProof_19 o t)
    fun α j hj => Or.inl (by simp [elimInProof_19, elimInProof_7, ne_of_gt hj])
  have hdefImpl : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - matrixInProof x w) := by
    intro ς
    have hl := W.distNonnegLeOfForallPosLeAddLe h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have hb := MetricSpaceZeroMulActionCombClass.hMatrixBound_8 w w (ς • x)
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity_90, MetricSpaceZeroMulActionCombClass.matrixIdentity w x, MetricSpaceZeroMulActionCombClass.matrixIdentity w (w ⊞ ς • x)] at hb
    rw [W.natAbsEqMul_2, hDw]
    linarith
  have hcd := W.toConeActMulActionDepthData.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) w x _ (Filter.Eventually.of_forall hdefImpl)
    fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hd, one_mul, ConeActMulActionDepthData.contDiffAtEqFderiv] at hcd
  rw [MetricSpaceZeroMulActionCombClass.matrixIdentity w x] at hcd
  linarith

private theorem distLeMul_78 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (o : Fin R.n)
    {Z Y : submoduleProjectiveVarieties} {z}
    (hZImpl : R.MeasureUniformOnCondition Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.logHeightLeFinrank_2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    dist (W.ν 𝔭 (W.toConeActMulActionDepthData.elimInProof_26 o ρ Z)) (W.ν 𝔭 (W.toConeActMulActionDepthData.elimInProof_26 o ρ (Z + (𝔭.finInf ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toConeActMulActionDepthData.z2Impl := by
  have hz : R.FilterLogCondition z := hZImpl.2.1 ()
  have hb' : R.BelowInProof Y fun i => Real.exp (AsymptoticsMeasureRealNonnegTheory.zModGtSub R 𝔭 z ρ i) / R.J i :=
    AsymptoticsMeasureRealNonnegTheory.belowGtExp hb (AsymptoticsMeasureRealNonnegTheory.tendstoGtFilter_2 hWeightedHomogeneousComponent hz ρ) (by nlinarith)
  have hZ' : R.MeasureUniformOnCondition Z (AsymptoticsMeasureRealNonnegTheory.zModGtSub R 𝔭 z 0) := by rwa [AsymptoticsMeasureRealNonnegTheory.zIdentity_31]
  exact W.toConeActMulActionDepthData.distLeMul_23 (o := o) hWeightedHomogeneousComponent (W.univInProof_4 hn hWeightedHomogeneousComponent hd)
    (AsymptoticsMeasureRealNonnegTheory.univInProof W hn hWeightedHomogeneousComponent hd hz hρ) hZ' hY hi hb'

private theorem distLeAdd_43 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R) {r : ℝ≥0}
    (hd : r * (valuationSubringInProof.inf u).depth R = 1) (o : Fin R.n) {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z)
    (hZ' : R.MeasureUniformOnCondition (Z + Y) z) {t : ℝ≥0} (htzImpl : t ≤ R.logHeightLeFinrank_2 z) (hrtImpl : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    dist (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y))) (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toConeActMulActionDepthData.z2Impl := by
  have hd0Impl : 0 < (valuationSubringInProof.inf u).depth R := by
    by_contra hc
    nlinarith [NNReal.coe_nonneg r]
  have hm2Impl : 2 ≤ ⌊r * t⌋₊ := Nat.le_floor (by exact_mod_cast hrtImpl)
  set ρ := ⌊r * t⌋₊ - 2 with hρ
  have primesInProof_24 : (ρ : ℝ) + 2 = ⌊r * t⌋₊ := by rw [hρ, Nat.cast_sub hm2Impl]; push_cast; ring
  have hle : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) ≤ r * t := by
    exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ r * t)
  have hlt : (r * t : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
  push_cast at hle
  have hCardBound_12 : ∀ X, R.MeasureUniformOnCondition X z → dist (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t X))
      (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ X)) ≤ 3 * √W.toConeActMulActionDepthData.z2Impl := by
    intro X hX
    have e1 := W.toConeActMulActionDepthData.mulIdentity_332 (o := o) hX (r * t) 1
    have e2 := W.toConeActMulActionDepthData.mulIdentity_332 (o := o) hX ρ 1
    rw [mul_one] at e1 e2
    refine (W.hDistBound _ _ _ hu).trans ?_
    rw [← W.toConeActMulActionDepthData.mulIdentity_332 hX r t, e1, e2, MetricSpaceZeroMulActionCombClass.distIdentity_41]
    have hn1 := W.toConeActMulActionDepthData.mulBoundInProof_40 (o := o) hX 1
    rw [NNReal.coe_one, one_mul] at hn1
    have habs : |((r * t : ℝ≥0) : ℝ) - ((ρ : ℝ≥0) : ℝ)| ≤ 3 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    exact mul_le_mul habs hn1 (dist_nonneg) (by norm_num)
  have hmid := W.distLeMul_78 hn hu hd0Impl o hZImpl (ρ := ρ) ?_ hY hi hb
  · simp only [valuationSubringInProof.finInf, one_pow, one_smul] at hmid
    calc _ ≤ dist (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y)))
            (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ (Z + Y)))
          + dist (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ (Z + Y))) (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ Z))
          + dist (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ Z)) (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t Z)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 3 * √W.toConeActMulActionDepthData.z2Impl + 4 * (o : ℕ) * √W.toConeActMulActionDepthData.z2Impl + 3 * √W.toConeActMulActionDepthData.z2Impl := by
          refine add_le_add (add_le_add (hCardBound_12 _ hZ') ?_) ?_
          · rw [dist_comm]; exact hmid
          · rw [dist_comm]; exact hCardBound_12 _ hZImpl
      _ = _ := by ring
  · have e : (r : ℝ) * t * (valuationSubringInProof.inf u).depth R = t := by rw [mul_right_comm, hd, one_mul]
    have := mul_le_mul_of_nonneg_right (show (ρ : ℝ) + 1      ≤ r * t - 1 by linarith) hd0Impl.le
    nlinarith

theorem infIdentity_2 (hn : 0 < R.n) (hs : W.toConeActMulActionDepthData.UltrafilterTendstoAtTopRepData) {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R)
    (hd : (valuationSubringInProof.inf u).depth R = 1) (o : Fin R.n) {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z)
    {t : ℝ≥0} (ht : 0 < t)
    (htzImpl : t ≤ R.logHeightLeFinrank_2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y)) = W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o t Z) := by
  have hZ' : R.MeasureUniformOnCondition (Z + Y) z :=
    AsymptoticsMeasureRealNonnegTheory.indMono hZImpl (lt_of_lt_of_le (NNReal.coe_pos.2 ht) htzImpl) hY hi hb
  set A := W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y)
  set B := W.toConeActMulActionDepthData.elimInProof_26 o t Z
  have hAB : idealEqLog A ^ 2 = idealEqLog B ^ 2 := by
    rw [W.toConeActMulActionDepthData.powIdentity_73 hZ' t, W.toConeActMulActionDepthData.powIdentity_73 hZImpl t]
  have hb0Impl : ∀ 𝔮 p, 𝔮.SubringLamCondition R → W.limUnderAtTop 𝔮 0 p = 0 := fun 𝔮 p isPrimeInProof_25 => by
    simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using W.natAbsEqMul 𝔮 0 B p isPrimeInProof_25
  have key : dist (W.ν (.inf u) A) (W.ν (.inf u) B) ^ 2 ≤ 0 := by
    refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (idealEqLog B * ((4 * (o : ℕ) + 6) * √W.toConeActMulActionDepthData.z2Impl) * t)
      fun ε hε hSubMemPow => ?_
    have hLtOfLeOfLtIdentity : 0 < t * ε := mul_pos ht hε
    set r : ℝ≥0 := 2 / (t * ε) with hr
    have hr0 : 0 < r := div_pos two_pos hLtOfLeOfLtIdentity
    have hrrImpl : (r : ℝ) * (t * ε) = 2 := by
      rw [hr, NNReal.coe_div]; push_cast; field_simp
    obtain ⟨v, hvImpl, hValuationPolynomial⟩ := AsymptoticsMeasureRealNonnegTheory.valuationSubringEqS (R := R) (s := 1 / (r : ℝ)) (by positivity)
    have hrd : (r : ℝ) * (valuationSubringInProof.inf v).depth R = 1 := by rw [hValuationPolynomial]; field_simp
    have hrtImpl : 2 ≤ r * t := by
      have : (2 : ℝ) ≤ r * t := by nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg ε]
      exact_mod_cast this
    have hscImpl := W.distLeAdd_43 hn hvImpl hrd o hZImpl hZ' htzImpl hrtImpl hY hi hb
    have hS : ∀ x w, W.limUnderAtTop (.inf u) x (W.ν (.inf u) w) =
        (1 / (r : ℝ)) * W.limUnderAtTop (.inf v) x (W.ν (.inf v) (r • w)) := by
      intro x w
      have := hs u v 1 r x w hu hvImpl (by rw [hd, hValuationPolynomial, NNReal.coe_one]; field_simp)
      rwa [hd, one_mul, one_smul, hValuationPolynomial] at this
    have hlip := W.subLeDist_3 (.inf v) B 0 (W.ν (.inf v) (r • B)) (W.ν (.inf v) (r • A)) hvImpl
    rw [hb0Impl _ _ hvImpl, hb0Impl _ _ hvImpl, sub_zero, sub_zero, dist_comm (W.ν _ (r • B))] at hlip
    have hq : (1 / (r : ℝ)) * (W.limUnderAtTop (.inf v) B (W.ν (.inf v) (r • B)) -
        W.limUnderAtTop (.inf v) B (W.ν (.inf v) (r • A))) ≤
        (1 / (r : ℝ)) * (idealEqLog B * ((4 * (o : ℕ) + 6) * √W.toConeActMulActionDepthData.z2Impl)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hscImpl dist_nonneg))
        (by positivity)
    have hsq := W.hDistBound_4 (.inf u) B (W.ν (.inf u) A) hu
    rw [W.hDistIdentity_3 _ _ hu, hS B A] at hsq
    have htargetInProof := W.matrixBound_9 (.inf u) B B hu
    rw [hS B B, ← MetricSpaceZeroMulActionCombClass.powEqFinrank] at htargetInProof
    have hKerSubschemeIsoScheme : 2 * (1 / (r : ℝ)) = t * ε := by
      field_simp; linarith [hrrImpl]
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := W.ν (.inf u) A) (y := W.ν (.inf u) B)])

theorem finIdentity_3 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R) {o : Fin R.n}
    (ho : (o : ℕ) = 0) {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z) (hz : 2 * (valuationSubringInProof.fin u).depth R < R.logHeightLeFinrank_2 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    W.ν (.fin u) (W.toConeActMulActionDepthData.elimInProof_26 o 1 (Z + coeffEqSupport u • Y)) = W.ν (.fin u) (W.toConeActMulActionDepthData.elimInProof_26 o 1 Z) := by
  have hdist := W.distLeMul_78 (Fin.pos o) hu hd o hZImpl (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Nat.cast_zero, mul_zero, zero_mul] at hdist
  simp only [Nat.cast_one, pow_one, valuationSubringInProof.finInf] at hdist
  exact (dist_le_zero.1 hdist).symm

end DistGtValuationSubringFilterDepth
end ArithmeticProofFramework.Ultralimits
