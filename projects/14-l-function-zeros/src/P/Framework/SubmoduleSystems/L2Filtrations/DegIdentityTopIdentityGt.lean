module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

private def aevalEqRange (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem iocIdentity (s : ℝ) :
    (aevalEqRange s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |aevalEqRange s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a => ?_, fun a => ?_⟩ <;>
    simp only [aevalEqRange, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem integrableIoc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem ioiEqLog (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrableGtVolume (s : ℝ) : Integrable (aevalEqRange s) := by
  rw [(iocIdentity s).1]; exact (integrableIoc _ _).sub (integrableIoc _ _)

private theorem ioiEqPow (s : ℝ) : ∫ a, aevalEqRange s a = s := by
  rw [(iocIdentity s).1, integral_sub (integrableIoc _ _) (integrableIoc _ _), ioiEqLog,
    ioiEqLog, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem integralIdentity_6 (s : ℝ) : ∫ a, |aevalEqRange s a| = |s| := by
  simp only [(iocIdentity s).2]
  rw [integral_add (integrableIoc _ _) (integrableIoc _ _), ioiEqLog, ioiEqLog, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrableGtProd (x y : L2Filtration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => aevalEqRange q.1.1 q.2 * q.1.2) ((jointRankMeasure x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => aevalEqRange q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (integrableGtVolume p.1).mul_const p.2, ?_⟩
  refine (integrableGtMeasure_4 x y).abs.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integralIdentity_6, abs_mul]

private theorem stepEqIntegral (x y : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) = ∫ p, aevalEqRange p.1 a * p.2 ∂jointRankMeasure x y := by
  have h1 : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointRankMeasure x y) := by
    refine ((integrableGtMeasure_2 x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => if a ≤ 0 then p.2 else 0) (jointRankMeasure x y) := by
    split_ifs
    exacts [integrableGtMeasure_2 x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      aevalEqRange p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold aevalEqRange; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, matrixEqMeasure_2, measureIdentity_6 x y]
  split_ifs <;> simp

theorem integrableGtStep_2 (x y : L2Filtration L) :
    Integrable fun a => conePairing (ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0 :=
  (integrableGtProd x y).integral_prod_right.congr (ae_of_all _ fun a => (stepEqIntegral x y a).symm)

theorem integrableEqStep (x y : L2Filtration L) :
    conePairing x y = ∫ a, (conePairing (ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0) := by
  calc conePairing x y = ∫ p, p.1 * p.2 ∂jointRankMeasure x y := lowIdentity x y
    _ = ∫ p, (∫ a, aevalEqRange p.1 a * p.2) ∂jointRankMeasure x y := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [integral_mul_const, ioiEqPow]
    _ = ∫ a, ∫ p, aevalEqRange p.1 a * p.2 ∂jointRankMeasure x y := integral_integral_swap (integrableGtProd x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a => (stepEqIntegral x y a).symm)

theorem integrableGtStep (S : L) (x : L2Filtration L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [matrixIdentity_29, matrixIdentityEq, inf_comm] using integrableGtStep_2 x (ofLatticeElement S)

theorem stepIdentity_3 (S : L) (x : L2Filtration L) :
    conePairing (ofLatticeElement S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [matrixIdentity, integrableEqStep]
  simp only [matrixIdentity_29, matrixIdentityEq, inf_comm]

theorem distIdentity_19 (S T : L) : dist (ofLatticeElement S) (ofLatticeElement T) ^ 2 = RealValuedLattice.rankDistance S T := by
  have h := matrixIdentity_29 S T
  simp only [RadialMetricAction.conePairing] at h
  rw [RealValuedLattice.addIdentity_27]
  linarith [powIdentity_5 S, powIdentity_5 T]

private theorem stepLtU (x : L2Filtration L) (a : ℝ) {u : ℝ} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := RealValuedLattice.down (fun n : ℕ => x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h => x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact padicValRatNonneg _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((strictMonotoneLe hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem tendstoGtStep (x : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu => eventually_nhdsWithin_of_forall fun b hb =>
    hu.trans_le (strictMonotoneLe (x.anti (le_of_lt hb))), fun u hu => ?_⟩
  obtain ⟨b, hb, hbu⟩ := stepLtU x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (strictMonotoneLe (x.anti hc.1.le)).trans_lt hbu

theorem tendstoGtStep_3 (x : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => ofLatticeElement (x.step b)) (𝓝[<] a) (𝓝 (ofLatticeElement (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendstoGtStep x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
  have hle : x.step a ≤ x.step b := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := ofLatticeElement (x.step b))), distIdentity_19, RealValuedLattice.rankDistance,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem tendstoGtStep_7 (x y : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => conePairing (ofLatticeElement (x.step b)) y) (𝓝[<] a) (𝓝 (conePairing (ofLatticeElement (x.step a)) y)) := by
  have h := tendstoGtStep_3 x a
  simp only [RadialMetricAction.conePairing, RadialMetricAction.radius]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem tendstoGtStep_5 (S : L) (x : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [matrixIdentity_29, inf_comm] using tendstoGtStep_7 x (ofLatticeElement S) a

theorem uLeV_2 {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, hmuImpl⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds hmuImpl)))
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

theorem leAntisymmMonoEq {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (uLeV_2 (ae.mono fun _ h _ => h.le) hf hg)
    (uLeV_2 (ae.mono fun _ h _ => h.ge) hg hf)

theorem fEqVolume {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem degIdentity_2 {deg : L → ℝ} {x : L2Filtration L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integratedDegree, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem topIdentity_3 (x : L2Filtration L) : conePairing (ofLatticeElement ⊤) x = x.firstMoment := by
  rw [topEqConst, matrixEqMul, one_mul]

theorem degIdentityTopIdentityGt (z x : L2Filtration L) : conePairing z x = integratedDegree (fun S => conePairing (ofLatticeElement S) x) z := by
  have h := degIdentity_2 (deg := fun S => conePairing (ofLatticeElement S) x) (x := z)
    (by simpa only [topIdentity_3] using integrableGtStep_2 z x)
  simp only [topIdentity_3] at h
  rw [h, integrableEqStep]

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
