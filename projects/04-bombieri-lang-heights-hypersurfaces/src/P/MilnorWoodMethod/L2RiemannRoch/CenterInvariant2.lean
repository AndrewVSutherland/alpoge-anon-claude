import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace measurableSpaceInProof

lemma evalIff (c d : ℂ) (hc : c ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ENNReal.ofReal (‖c‖ ^ 2) * ∫⁻ x : ℂ, g (x * c + d) = ∫⁻ w, g w := by
  set f : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ c).restrictScalars ℝ with hf
  have hdetImpl : LinearMap.det f = ‖c‖ ^ 2 := by
    rw [hf, LinearMap.det_restrictScalars, LinearMap.det_mulLeft, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq]
  have hpos : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have hmapImpl := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := f) (by rw [hdetImpl]; exact hpos.ne')
  have h1 : ∫⁻ x : ℂ, g (x * c + d) = ∫⁻ x : ℂ, (fun y => g (y + d)) (f x) := by
    refine lintegral_congr fun x => ?_
    simp [hf, mul_comm]
  have hm : Measurable (fun y => g (y + d)) := hg.comp (measurable_add_const d)
  rw [h1, ← lintegral_map hm (LinearMap.continuous_of_finiteDimensional f).measurable, hmapImpl,
    lintegral_smul_measure, lintegral_add_right_eq_self (fun y => g y) d, hdetImpl, smul_eq_mul,
    ← mul_assoc, abs_of_pos (inv_pos.2 hpos),
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

lemma valuationBound_6 (R : ℝ) (c d : ℂ) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in closedBall (0 : ℂ) R, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2) ≤ ∫⁻ w, g w := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ∫⁻ x in closedBall (0 : ℂ) R, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2)
      ≤ ∫⁻ x, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ w, g w := by
        have hm : Measurable fun x => g (x * c + d) :=
          hg.comp ((measurable_id.mul_const c).add_const d)
        rw [lintegral_mul_const _ hm, mul_comm,
          evalIff c d hc g hg]

lemma centerInvariant (k : ℕ) (R : ℝ) (v : Fin (k + 1) → ℂ) (j : Fin (k + 1)) (g : ℂ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ a, g (∑ i, a i * v i) * ENNReal.ofReal (‖v j‖ ^ 2)
        ∂Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℂ).restrict (closedBall 0 R)) ≤
      (volume (closedBall (0 : ℂ) R)) ^ k * ∫⁻ w, g w := by
  set ν : Measure ℂ := (volume : Measure ℂ).restrict (closedBall 0 R) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]; exact isFiniteMeasure_restrict.2 (measure_closedBall_lt_top).ne
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) j
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) j).symm e
  set F : Space (k + 1) → ℝ≥0∞ := fun a => g (∑ i, a i * v i) * ENNReal.ofReal (‖v j‖ ^ 2)
  have hF : Measurable F := by
    refine (hg.comp ?_).mul_const _
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _
  have hsum : ∀ (x : ℂ) (r : Fin k → ℂ), (∑ i, Fin.insertNth (α := fun _ => ℂ) j x r i * v i) =
      x * v j + ∑ i, r i * v (j.succAbove i) := by
    intro x r
    rw [Fin.sum_univ_succAbove _ j]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding F,
    lintegral_prod_symm (fun p => F (e.symm p)) (hF.comp e.symm.measurable).aemeasurable]
  calc ∫⁻ r, ∫⁻ x, F (e.symm (x, r)) ∂ν ∂Measure.pi (fun _ => ν)
      ≤ ∫⁻ _r, (∫⁻ w, g w) ∂Measure.pi (fun _ : Fin k => ν) := by
        refine lintegral_mono fun r => ?_
        have : ∀ x, F (e.symm (x, r)) = g (x * v j + ∑ i, r i * v (j.succAbove i)) *
            ENNReal.ofReal (‖v j‖ ^ 2) := by
          intro x
          simp only [F, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [← hsum x r]
          rfl
        simp_rw [this]
        exact valuationBound_6 R (v j) _ g hg
    _ = (volume (closedBall (0 : ℂ) R)) ^ k * ∫⁻ w, g w := by
        rw [lintegral_const, Measure.pi_univ, mul_comm]
        simp [hν, Finset.prod_const]

lemma measurableGtCons (n : ℕ) (G : Space (n + 1) → ℝ≥0∞) (hG : Measurable G) :
    Measurable fun p : Space (n + 1) × Space n =>
      G (Fin.cons (p.1 0 + ∑ i, p.1 (Fin.succ i) * p.2 i) p.2) *
        ENNReal.ofReal (1 + detIdentity p.2) := by
  refine (hG.comp (Continuous.measurable ?_)).mul ?_
  · exact Continuous.finCons (by fun_prop) continuous_snd
  · refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold detIdentity
    fun_prop

lemma spaceEqIntegral (n : ℕ) (G : Space (n + 1) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z : Space n, ∫⁻ w : ℂ, G (Fin.cons w z) = ∫⁻ y, G y := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm e
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding G, Measure.volume_eq_prod,
    lintegral_prod_symm (fun p => G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [← Fin.insertNth_zero']
  rfl

lemma univLtTop (n : ℕ) (G : Space (n + 1) → ℝ≥0∞) (hG : Measurable G)
    (hfin : ∫⁻ z, G z < ⊤) (R : ℝ) :
    ∫⁻ a in univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R), ∫⁻ z : Space n,
      G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + detIdentity z) < ⊤ := by
  set ν : Measure ℂ := (volume : Measure ℂ).restrict (closedBall 0 R) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]; exact isFiniteMeasure_restrict.2 (measure_closedBall_lt_top).ne
  have hvImpl : (volume : Measure (Space (n + 1))).restrict
      (univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R)) = Measure.pi (fun _ => ν) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  set C : ℝ≥0∞ := (volume (closedBall (0 : ℂ) R)) ^ n with hC
  have hCt : C ≠ ⊤ := (ENNReal.pow_lt_top measure_closedBall_lt_top).ne
  have hCoeffMemSubring : ∀ z : Space n, Measurable fun w : ℂ => G (Fin.cons w z) := fun z =>
    hG.comp (Continuous.finCons continuous_id continuous_const).measurable
  have hCoeffEqZero := measurableGtCons n G hG
  rw [hvImpl, lintegral_lintegral_swap (f := fun (a : Space (n + 1)) (z : Space n) =>
    G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + detIdentity z))
    hCoeffEqZero.aemeasurable]
  have hptImpl : ∀ z : Space n, ∫⁻ a, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
      ENNReal.ofReal (1 + detIdentity z) ∂Measure.pi (fun _ => ν) ≤
        (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := by
    intro z
    set v : Fin (n + 1) → ℂ := Fin.cons 1 z with hvdef
    have hlinImpl : ∀ a : Space (n + 1), a 0 + ∑ i, a (Fin.succ i) * z i = ∑ i, a i * v i := by
      intro a
      rw [Fin.sum_univ_succ]
      simp [hvdef]
    have hw : ENNReal.ofReal (1 + detIdentity z) = ∑ j, ENNReal.ofReal (‖v j‖ ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Fin.sum_univ_succ]
      simp [hvdef, detIdentity]
    have hrw : ∀ a : Space (n + 1), G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
        ENNReal.ofReal (1 + detIdentity z) =
          ∑ j, G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2) := by
      intro a
      rw [hlinImpl, hw, Finset.mul_sum]
    simp_rw [hrw]
    have hm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), Measurable fun a : Space (n + 1) =>
        G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2) := fun j _ =>
      ((hCoeffMemSubring z).comp (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).mul_const _)).mul_const _
    rw [lintegral_finsetSum _ hm]
    calc ∑ j, ∫⁻ a, G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2)
          ∂Measure.pi (fun _ => ν)
        ≤ ∑ _j : Fin (n + 1), C * ∫⁻ w, G (Fin.cons w z) :=
          Finset.sum_le_sum fun j _ => centerInvariant n R v j _ (hCoeffMemSubring z)
      _ = (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := by
          simp [Finset.sum_const]
  calc ∫⁻ z, ∫⁻ a, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
        ENNReal.ofReal (1 + detIdentity z) ∂Measure.pi (fun _ => ν)
      ≤ ∫⁻ z : Space n, (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := lintegral_mono hptImpl
    _ = (n + 1 : ℝ≥0∞) * (C * ∫⁻ y, G y) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ hCt,
          spaceEqIntegral n G hG]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hCt.lt_top hfin)

end measurableSpaceInProof

theorem measurableSpaceInProof : SpaceMeasurableCondition := by
  intro n G hG hfin
  have monicInProof_34 : Measurable fun a : Space (n + 1) => ∫⁻ z : Space n,
      G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + detIdentity z) :=
    (measurableSpaceInProof.measurableGtCons n G hG).lintegral_prod_right'
  have prodMulDistribHprod : ∀ R : ℕ, ∀ᵐ a : Space (n + 1),
      a ∈ univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R) →
        ∫⁻ z : Space n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
          ENNReal.ofReal (1 + detIdentity z) < ⊤ := by
    intro R
    have hlt := measurableSpaceInProof.univLtTop n G hG hfin R
    exact (ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)).1
      (ae_lt_top monicInProof_34 hlt.ne)
  filter_upwards [ae_all_iff.2 prodMulDistribHprod] with a ha
  obtain ⟨R, hR⟩ := exists_nat_ge ‖a‖
  refine ha R ?_
  simp only [Set.mem_univ_pi, mem_closedBall, dist_zero_right]
  exact fun i => (norm_le_pi_norm a i).trans hR

end Arithmetic.MilnorWood.CountImpl
