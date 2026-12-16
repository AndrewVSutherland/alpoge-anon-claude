module

public import P.Framework.SubmoduleSystems.L2Filtrations.PowEqMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem ioiNonneg (x y : L2Filtration L) : 0 ≤ l2Dist x y := Real.sqrt_nonneg _

theorem supIdentityIff_3 {x y : L2Filtration L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : integratedRelativeRank x y r = 0 := by
  simp [L2Filtration.integratedRelativeRank, RealValuedLattice.relEqZero (h _)]

theorem valueEqZero_312 (x : L2Filtration L) : l2Dist x x = 0 := by
  rw [l2Dist, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) => by
    rw [supIdentityIff_3 fun a => x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

theorem addBound_146 (x y z : L2Filtration L) (r r' : ℝ) : integratedRelativeRank x z (r + r') ≤ integratedRelativeRank x y r + integratedRelativeRank y z r' := by
  have h2 := (integrableGtRel y z r').comp_sub_right r
  unfold L2Filtration.integratedRelativeRank
  rw [← integral_sub_right_eq_self (fun a => RealValuedLattice.rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrableGtRel x y r) h2]
  refine integral_mono (integrableGtRel x z _) ((integrableGtRel x y r).add h2) fun a => ?_
  simpa only [sub_sub] using RealValuedLattice.relBound_2 (x.step a) (y.step (a - r)) (z.step (a - r - r'))

theorem ioiBound_3 (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), integratedRelativeRank x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), integratedRelativeRank x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), integratedRelativeRank y z r := by
  have key : ∀ (u v : L2Filtration L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), integratedRelativeRank u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), integratedRelativeRank u v r := fun u v c hc => by
    rw [integral_comp_mul_left_Ioi (integratedRelativeRank u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : L2Filtration L) {c : ℝ}, 0 < c → IntegrableOn (fun r => integratedRelativeRank u v (c * r)) (Ioi 0) :=
    fun u v c hc => (integrableOn_Ioi_comp_mul_left_iff (integratedRelativeRank u v) 0 hc).2 (by
      simpa using integrableOnIoi u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrableOnIoi x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have e := addBound_146 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

theorem ioiBound_8 (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    l2Dist x z ^ 2 ≤ s⁻¹ * l2Dist x y ^ 2 + t⁻¹ * l2Dist y z ^ 2 := by
  simp only [powEqIoi]
  linarith [ioiBound_3 x y z hs ht h, ioiBound_3 z y x ht hs (by linarith)]

private theorem stepBoundInProof_62 {x y : L2Filtration L} (h : l2Dist x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
    (fun p => sq_nonneg _) (memLpGtMeasure_3 x y).integrable_sq).1 (by rw [← powEqMeasure, h]; norm_num)
  have hd : jointRankMeasure x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp =>
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact RealValuedLattice.aLeB (ENNReal.ofReal_eq_zero.1 ((measureEqENNReal x y a a).symm.trans hd))

theorem xEqY_36 {x y : L2Filtration L} (h : l2Dist x y = 0) : x = y :=
  L2Filtration.ext (funext fun a => le_antisymm (stepBoundInProof_62 h a)
    (stepBoundInProof_62 (by simpa only [l2Dist, add_comm] using h) a))

theorem addBound_142 (x y z : L2Filtration L) : l2Dist x z ≤ l2Dist x y + l2Dist y z := by
  rcases (ioiNonneg x y).eq_or_lt with h0 | ha
  · simp [xEqY_36 h0.symm, valueEqZero_312]
  rcases (ioiNonneg y z).eq_or_lt with h0 | hb
  · simp [xEqY_36 h0.symm, valueEqZero_312]
  have hab := add_pos ha hb
  have key := ioiBound_8 x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (l2Dist x y), sq (l2Dist y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [ioiNonneg x z]

theorem measurableGtStep_2 (x y : L2Filtration L) : Measurable fun a => rankDistance (x.step a) (y.step a) := by
  simpa only [relIdentity_2, sub_zero, Pi.add_def] using (measurableGtRel x y 0).add (measurableGtRel y x 0)

private theorem eNNRealIdentity_19 (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem eNNRealIdentity_11 (x y : L2Filtration L) :
    ∫⁻ a, ENNReal.ofReal (rankDistance (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointRankMeasure x y := by
  have e1 := eNNRealIdentity_7 x y 0
  have e2 := eNNRealIdentity_7 y x 0
  have h0 := measurableGtRel x y 0
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [measureIdentity_8, lintegral_map hm measurable_swap] at e2
  simp_rw [relIdentity_2, eNNRealIdentity_19, ENNReal.ofReal_add (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem integrableGtStep_9 (x y : L2Filtration L) : Integrable fun a => rankDistance (x.step a) (y.step a) := by
  exact ((integrableGtRel x y 0).add (integrableGtRel y x 0)).congr
    (.of_forall fun a => by simp [relIdentity_2])

theorem stepEqMeasure (x y : L2Filtration L) : ∫ a, rankDistance (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointRankMeasure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => valueNonneg_8 _ _)
      (measurableGtStep_2 x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ => abs_nonneg (p.1 - p.2)) (by fun_prop), eNNRealIdentity_11]

theorem integralLeReal_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω => m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

theorem integrableLeDist (x y : L2Filtration L) : ∫ a, rankDistance (x.step a) (y.step a) ≤ √(totalRank L) * l2Dist x y := by
  have h := integralLeReal_3 (memLpGtMeasure_3 x y).norm
  simp only [Real.norm_eq_abs, sq_abs, measureIdentity_5] at h
  rw [← powEqMeasure] at h
  rw [← Real.sqrt_sq (ioiNonneg x y), ← Real.sqrt_mul CompleteRankLattice.ordNonneg, stepEqMeasure]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end ArithmeticProofFramework.IntegrableSqMeasureTheory
