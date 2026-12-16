module

public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

private def aevalEqRange (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem iocIdentity (s a : ℝ) :
    aevalEqRange s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |aevalEqRange s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [aevalEqRange, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem integrableIoc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem ioiEqPow (s : ℝ) : ∫ a, aevalEqRange s a = s ∧ ∫ a, |aevalEqRange s a| = |s| := by
  simp only [↓(iocIdentity _ _).2, (iocIdentity _ _).1,
    integral_sub (integrableIoc 0 s) (integrableIoc s 0),
    integral_add (integrableIoc 0 s) (integrableIoc s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem integrableGtProd (x y : L2Filtration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => aevalEqRange q.1.1 q.2 * q.1.2) ((jointRankMeasure x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p => ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((integrableIoc 0 p.1).sub (integrableIoc p.1 0)).congr
      (.of_forall fun a => (iocIdentity _ a).1.symm)).mul_const p.2
  refine (integrableGtMeasure_4 x y).norm.congr (.of_forall fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (ioiEqPow _).2]

private theorem stepEqIntegral (x y : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) = ∫ p, aevalEqRange p.1 a * p.2 ∂jointRankMeasure x y := by
  have hi : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointRankMeasure x y) :=
    (integrableGtMeasure_2 x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p => by split_ifs <;> simp)
  rw [matrixEqMeasure_2]
  split_ifs with h
  on_goal 1 => rw [measureIdentity_6 x y, ← integral_sub hi (integrableGtMeasure_2 x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p => by
    simp only [aevalEqRange, h, ↓reduceIte]; split_ifs <;> ring)

theorem integrableGtStep_2 (x y : L2Filtration L) :
    Integrable fun a => conePairing (ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0 :=
  (integrableGtProd x y).integral_prod_right.congr (.of_forall fun a => (stepEqIntegral x y a).symm)

theorem integrableEqStep (x y : L2Filtration L) :
    conePairing x y = ∫ a, (conePairing (ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0) := by
  simp only [stepEqIntegral, lowIdentity x y]
  rw [← integral_integral_swap (integrableGtProd x y)]
  simp only [integral_mul_const, (ioiEqPow _).1]

theorem integrableGtStep (S : L) (x : L2Filtration L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [matrixIdentity_29, matrixIdentityEq, inf_comm] using integrableGtStep_2 x (ofLatticeElement S)

theorem stepIdentity_3 (S : L) (x : L2Filtration L) :
    conePairing (ofLatticeElement S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [RadialMetricAction.matrixIdentity, integrableEqStep]
  simp only [matrixIdentity_29, matrixIdentityEq, inf_comm]

theorem distIdentity_19 (S T : L) : dist (ofLatticeElement S) (ofLatticeElement T) ^ 2 = RealValuedLattice.rankDistance S T := by
  rw [RadialMetricAction.integrableOnEqIoi, powIdentity_5, powIdentity_5, matrixIdentity_29, RealValuedLattice.addIdentity_27]

theorem tendstoGtStep (x : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have ballContinuousAt := CompleteRankLattice.isGLBGt (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at ballContinuousAt
  refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b (hb : b < a) =>
    hc.trans_le (RealValuedLattice.strictMonotoneLe (x.anti hb.le)), fun c hc => ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := ballContinuousAt.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (RealValuedLattice.strictMonotoneLe (x.anti hb.1.le)).trans_lt hb₀

theorem tendstoGtStep_3 (x : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => ofLatticeElement (x.step b)) (𝓝[<] a) (𝓝 (ofLatticeElement (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendstoGtStep x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  rw [← RealValuedLattice.subIdentity_3 (x.anti hb.le), RealValuedLattice.supCommInfCommEq, ← distIdentity_19, Real.sqrt_sq dist_nonneg]

private theorem valueEqZero_727 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null : volume (Ioo b₀ a) = 0 := measure_mono_null (fun b hb => hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

theorem matrixIdentity_373 {V y z : L2Filtration L} (h : conePairing V (y ⊞₂ z) = conePairing V y + conePairing V z) (a : ℝ) :
    conePairing (ofLatticeElement (V.step a)) (y ⊞₂ z) = conePairing (ofLatticeElement (V.step a)) y + conePairing (ofLatticeElement (V.step a)) z := by
  have hy := integrableGtStep_2 V y
  have hz := integrableGtStep_2 V z
  have hyz := integrableGtStep_2 V (y ⊞₂ z)
  have e (b : ℝ) : (conePairing (ofLatticeElement (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).firstMoment else 0) -
      ((conePairing (ofLatticeElement (V.step b)) y - if b ≤ 0 then y.firstMoment else 0) +
        (conePairing (ofLatticeElement (V.step b)) z - if b ≤ 0 then z.firstMoment else 0)) =
      conePairing (ofLatticeElement (V.step b)) (y ⊞₂ z) - (conePairing (ofLatticeElement (V.step b)) y + conePairing (ofLatticeElement (V.step b)) z) := by
    simp only [addIdentity]; split_ifs <;> ring
  refine sub_eq_zero.1 (valueEqZero_727 ((integral_eq_zero_iff_of_nonneg
    (fun b => sub_nonneg.2 (RadialMetricAction.matrixBound _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← integrableEqStep, ← integrableEqStep, ← integrableEqStep, h, sub_self])
  have hOnGoal (w : L2Filtration L) :
      Tendsto (fun b => conePairing (ofLatticeElement (V.step b)) w) (𝓝[<] a) (𝓝 (conePairing (ofLatticeElement (V.step a)) w)) := by
    simp only [RadialMetricAction.matrixIdentity _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b => dist_nonneg)
      (fun b => (Real.dist_eq _ _).trans_le (RadialMetricAction.matrixLeDist_2 w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (tendstoGtStep_3 V a)).const_mul (radius w)
  exact (hOnGoal _).sub ((hOnGoal y).add (hOnGoal z))

end L2Filtration
end ArithmeticProofFramework
