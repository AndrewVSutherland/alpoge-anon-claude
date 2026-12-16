module

public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction L2Filtration RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]
structure BotTopRankBoundIntegralEqIntegral (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  rankBound_2 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => rankDistance (x i) y) atTop (𝓝 0) →
    (∀ i, D (x i) ≤ c) → D y ≤ c
structure BotTopEvalBoundIntegralEqIntegral (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  evalBoundInProof : ∀ x y, f x - f y ≤ N * rankDistance x y
namespace BotTopEvalBoundIntegralEqIntegral
variable {N : ℝ} {f : L → ℝ} {x y : L2Filtration L} {R : ℝ}
private theorem antitoneGtStep_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2Filtration L) :
    Antitone fun a => f (x.step a) + N * val (x.step a) := fun a b h => by
  have := hf.evalBoundInProof (x.step b) (x.step a)
  rw [subIdentity_3 (x.anti h)] at this
  linarith
theorem measurableGtStep (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2Filtration L) : Measurable fun a => f (x.step a) := by
  convert (hf.antitoneGtStep_2 x).measurable.sub
    ((Antitone.measurable fun _ _ h => RealValuedLattice.strictMonotoneLe (x.anti h)).const_mul N) using 1
  ext; simp
theorem intervalIntegrableGtStep_3 (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2Filtration L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  convert ((hf.antitoneGtStep_2 x).intervalIntegrable (a := a) (b := b)).sub
    ((intervalIntegrableGtStep_2 x a b).const_mul N) using 1
  ext; simp
theorem supportSubsetIoc_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepCondition x R) :
    (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := fun a ha =>
  ⟨lt_of_not_ge fun h => ha (by simp [hx.stepEqTop_2 h, hf.top]),
    le_of_not_gt fun h => ha (by simp [hx.2 a h, hf.bot])⟩
theorem integrableGtStep_4 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepCondition x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.supportSubsetIoc_2 hx)).1
    (hf.intervalIntegrableGtStep_3 x (-R) R).1
private theorem ioiDegEqStep_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepCondition x R) :
    integratedDegree (fun S => -f S) x = -∫ a, f (x.step a) := by
  have hi := hf.integrableGtStep_4 hx
  rw [integratedDegree, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  simp [hf.top, integral_neg, add_comm]
private theorem stepDist (hf : BotTopEvalBoundIntegralEqIntegral N f) (hN : 0 ≤ N) (hm : totalRank L = 1)
    (hx : StepCondition x R) (hy : StepCondition y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR := hx.valueNonneg_3 hm
  have e : ∀ z : L2Filtration L, StepCondition z R → ∫ a, f (z.step a) = ∫ a in -R..R, f (z.step a) := by
    intro z hz
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        Function.notMem_support.1 fun h' => ha (hf.supportSubsetIoc_2 hz h')]
  rw [e x hx, e y hy, ← intervalIntegral.integral_sub (hf.intervalIntegrableGtStep_3 x _ _)
    (hf.intervalIntegrableGtStep_3 y _ _)]
  have hI := (hf.intervalIntegrableGtStep_3 x (-R) R).sub (hf.intervalIntegrableGtStep_3 y (-R) R)
  have hV := ((intervalIntegrableGtStep_2 y (-R) R).sub
    (intervalIntegrableGtStep_2 x _ _)).const_mul N
  calc _ ≤ ∫ a in -R..R, N * (val (y.step a) - val (x.step a)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hI.abs hV fun a _ => ?_)
        have h₂ := hf.evalBoundInProof (y.step a) (x.step a)
        rw [supCommInfCommEq] at h₂
        rw [← subIdentity_3 (h a), abs_le]
        constructor <;> linarith [hf.evalBoundInProof (x.step a) (y.step a)]
    _ ≤ N * dist y x := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (stepLeDist_2 hm hR hx hy) hN
theorem stepBoundInProof_55 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hN : 0 ≤ N) (hm : totalRank L = 1) (hx : StepCondition x R)
    (hy : StepCondition y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.valueNonneg_3 hm
  have key : ∀ δ (hδ : 0 < δ), ∫ a, f ((x ⊞₂ y).step a) ≤
      (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := fun δ hδ => by
    have wxImpl := hx.inlBound hδ; have wyImpl := hy.inlBound hδ
    have hc := ioiDegBound_3 (fun S => -f S) (by simp [hf.bot])
      (fun a b => by linarith [hf.sub a b]) (hx.rangeInlBound_2 hδ) (hy.rangeInlBound_2 hδ)
    rw [ioiDegEqStep_2 hf wxImpl, ioiDegEqStep_2 hf wyImpl, ioiDegEqStep_2 hf (wxImpl.eqTopIffLeIInf wyImpl)] at hc
    have d : ∀ z : L2Filtration L, N * dist z (z.discretize δ 0 hδ) ≤ N * δ := fun z =>
      mul_le_mul_of_nonneg_left (by simpa [hm] using distLeMul hδ z) hN
    have e₁ := hf.stepDist hN hm wxImpl (hx.negLeNegTransLt (by linarith)) (stepBoundInProof_7 hδ x)
    have e₂ := hf.stepDist hN hm wyImpl (hy.negLeNegTransLt (by linarith)) (stepBoundInProof_7 hδ y)
    have e₃ := hf.stepDist hN hm (wxImpl.eqTopIffLeIInf wyImpl) ((hx.eqTopIffLeIInf hy).negLeNegTransLt (by linarith))
      (stepBoundInProof_32 (stepBoundInProof_7 hδ x) (stepBoundInProof_7 hδ y))
    have d₃ := mul_le_mul_of_nonneg_left (distBound x y (x.discretize δ 0 hδ) (y.discretize δ 0 hδ)) hN
    rw [abs_le] at e₁ e₂ e₃
    linarith [d x, d y]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (4 * N)
  linarith [key δ hδ]
end BotTopEvalBoundIntegralEqIntegral
def eNNRealOfReal (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * rankDistance x y)
theorem iInfLeOfLeLe (D : L → ℝ≥0∞) (N : ℕ) (x : L) : eNNRealOfReal D N x ≤ D x :=
  (iInf_le (fun y => D y + ENNReal.ofReal (N * rankDistance x y)) x).trans (by simp [valueEqZero_30])
theorem monotoneGt_3 (D : L → ℝ≥0∞) (x : L) : Monotone fun N => eNNRealOfReal D N x := fun _ _ h =>
  iInf_mono fun y => add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (valueNonneg_8 x y)))
theorem eNNRealBound_12 (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    eNNRealOfReal D N x ≤ eNNRealOfReal D N x' + ENNReal.ofReal (N * rankDistance x x') := by
  rw [eNNRealOfReal, eNNRealOfReal, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [relBound_4 x x' y]) N.cast_nonneg
namespace BotTopRankBoundIntegralEqIntegral
variable {D : L → ℝ≥0∞}
theorem neTopOfLeNeTopBotNe (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x : L) : eNNRealOfReal D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * rankDistance x y)) ⊥)
private theorem addBound_343 (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x x' : L) :
    eNNRealOfReal D N (x ⊔ x') + eNNRealOfReal D N (x ⊓ x') ≤ eNNRealOfReal D N x + eNNRealOfReal D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' =>
    (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ENNReal.ofReal_add
    (mul_nonneg N.cast_nonneg (valueNonneg_8 _ _)) (mul_nonneg N.cast_nonneg (valueNonneg_8 _ _)),
    ← mul_add]
  refine add_le_add (hD.sub y y') ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (addBound_35 x y x' y') N.cast_nonneg)).trans ?_)
  rw [mul_add]; exact ENNReal.ofReal_add_le
theorem toRealGt (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) : BotTopEvalBoundIntegralEqIntegral N fun x => (eNNRealOfReal D N x).toReal where
  bot := by simp only [le_zero_iff.1 ((iInfLeOfLeLe D N ⊥).trans_eq hD.bot), ENNReal.toReal_zero]
  top := by simp only [le_zero_iff.1 ((iInfLeOfLeLe D N ⊤).trans_eq hD.top), ENNReal.toReal_zero]
  sub a b := by
    have t := hD.neTopOfLeNeTopBotNe N
    rw [← ENNReal.toReal_add (t _) (t _)]
    exact ENNReal.toReal_le_add (hD.addBound_343 N a b) (t _) (t _)
  evalBoundInProof a b := by
    have h := ENNReal.toReal_le_add (eNNRealBound_12 D N a b) (hD.neTopOfLeNeTopBotNe N b)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (valueNonneg_8 a b))] at h
    linarith
theorem leAntisymmISupLeEq (hD : BotTopRankBoundIntegralEqIntegral D) (x : L) : ⨆ N, eNNRealOfReal D N x = D x := by
  set c := ⨆ N, eNNRealOfReal D N x
  refine le_antisymm (iSup_le fun N => iInfLeOfLeLe D N x)
    (ENNReal.le_of_forall_pos_le_add fun ε hε hc => ?_)
  have := fun N : ℕ => iInf_lt_iff.1 ((le_iSup (fun N => eNNRealOfReal D N x) N).trans_lt
    (ENNReal.lt_add_right hc.ne (ENNReal.coe_ne_zero.2 hε.ne')))
  choose y hy using this
  refine hD.rankBound_2 y x _ ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => valueNonneg_8 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (c + ε).toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg N.cast_nonneg (valueNonneg_8 _ _))
    (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)).1
    (le_add_self.trans_lt (hy N))
  rw [supCommInfCommEq, le_div_iff₀ (by positivity)]
  linarith
private theorem measurableGtStep_5 (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x : L2Filtration L) :
    Measurable fun a => eNNRealOfReal D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal, hD.neTopOfLeNeTopBotNe] using
    ((hD.toRealGt N).measurableGtStep x).ennreal_ofReal
theorem measurableGtStep (hD : BotTopRankBoundIntegralEqIntegral D) (x : L2Filtration L) : Measurable fun a => D (x.step a) := by
  simpa only [hD.leAntisymmISupLeEq] using Measurable.iSup fun N => hD.measurableGtStep_5 N x
private theorem stepEqENNReal (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) {x : L2Filtration L} {R : ℝ} (hx : StepCondition x R) :
    ∫⁻ a, eNNRealOfReal D N (x.step a) = ENNReal.ofReal (∫ a, (eNNRealOfReal D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.toRealGt N).integrableGtStep_4 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, hD.neTopOfLeNeTopBotNe]
theorem stepBoundInProof_24 (hD : BotTopRankBoundIntegralEqIntegral D) (hm : totalRank L = 1) {x y : L2Filtration L} {R : ℝ}
    (hx : StepCondition x R) (hy : StepCondition y R) :
    ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have e : ∀ z : L2Filtration L, ∫⁻ a, D (z.step a) = ⨆ N, ∫⁻ a, eNNRealOfReal D N (z.step a) := fun z => by
    simp_rw [← hD.leAntisymmISupLeEq]
    exact lintegral_iSup (fun N => hD.measurableGtStep_5 N z) fun N M h a => monotoneGt_3 D _ h
  rw [e, e, e]
  refine iSup_le fun N => le_trans ?_ (add_le_add (le_iSup _ N) (le_iSup _ N))
  rw [hD.stepEqENNReal N (hx.eqTopIffLeIInf hy), hD.stepEqENNReal N hx, hD.stepEqENNReal N hy]
  exact (ENNReal.ofReal_le_ofReal
    ((hD.toRealGt N).stepBoundInProof_55 (Nat.cast_nonneg N) hm hx hy)).trans ENNReal.ofReal_add_le
end BotTopRankBoundIntegralEqIntegral

end ArithmeticProofFramework.ResidueGeometry
