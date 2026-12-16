import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace evalIdentityFilter

theorem detIdentityNonneg {m : ℕ} (v : Space m) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem continuousDetIdentity_2 {m : ℕ} : Continuous (detIdentity : Space m → ℝ) := by
  unfold detIdentity
  fun_prop

theorem detIdentityBound_9 {n : ℕ} (w : Space (n + 1)) :
    detIdentity (fun _ : Fin 1 => w (Fin.last n)) ≤ detIdentity w := by
  unfold detIdentity
  rw [Fin.sum_univ_one]
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ _)

theorem logDetIdentityLe {X : Type} {n : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (L : Space (n + 1) × Space (n + 1)) (x : X) : (V.aevalNeIdeal L).α x ≤ V.α x := by
  show Real.log (1 + detIdentity (fun _ : Fin 1 => V.p x (Fin.last n))) ≤ Real.log (1 + detIdentity (V.p x))
  have h0 := detIdentityNonneg (fun _ : Fin 1 => V.p x (Fin.last n))
  have h1 := detIdentityBound_9 (V.p x)
  exact Real.log_le_log (by linarith) (by linarith)

theorem sumLeSumOfSubsetOfNonnegLogNonnegLe {X : Type} {n : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData X n) {g h : X → ℝ≥0∞}
    (hgh : ∀ x, g x ≤ h x) : V.eNNRealLeMetric g ≤ V.eNNRealLeMetric h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

end evalIdentityFilter

theorem evalIdentityFilter : ModelConditionCondition_89 := by
  intro hL hS n
  induction n with
  | zero =>
    intro X _ U φ _ _ hm
    simp only [evalIdentity_9, Filter.eventually_pure]
    rw [(hL.line 0).2.2.2.1 X U]
    simpa using hm
  | succ n ih =>
    intro X _ U φ hU hφ hm
    have hslImpl := hL.slice (n + 1) X U hU
    have hcp : ContinuousOn U.p U.Ω := (hL.fderivIdentity_2 (n + 2) X U hU).1
    have hg : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (φ x))) U.Ω :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    have hsmImpl := hS (n + 1) X U _ hU hg hm
    rw [evalIdentity_9, Filter.eventually_bind]
    filter_upwards [hslImpl.1, hsmImpl] with a ha charZeroSubEqZero
    rw [Filter.eventually_map]
    have hsub : (U.slice a).Ω ⊆ U.Ω := sep_subset _ _
    have hcont : ContinuousOn (fun x => φ x + (U.slice a).α x) (U.slice a).Ω := by
      refine (hφ.mono hsub).add ?_
      have ht : Continuous (fun v : Space (n + 1 + 1) => Fin.tail v) :=
        continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ
      have hptImpl : ContinuousOn (fun x => Fin.tail (U.p x)) U.Ω := ht.comp_continuousOn hcp
      have hn : ContinuousOn (fun x => 1 + detIdentity (Fin.tail (U.p x))) U.Ω :=
        continuousOn_const.add (evalIdentityFilter.continuousDetIdentity_2.comp_continuousOn hptImpl)
      refine (hn.log fun x _ => ?_).mono hsub
      have := evalIdentityFilter.detIdentityNonneg (Fin.tail (U.p x))
      exact ne_of_gt (by linarith)
    have hENNRealGt : (U.slice a).eNNRealLeMetric
        (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) < ⊤ := by
      have hfunImpl : (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) =
          fun x => ENNReal.ofReal (Real.exp (φ x)) *
            ENNReal.ofReal (1 + detIdentity ((U.slice a).p x)) := by
        funext x
        have hp : 0 < 1 + detIdentity ((U.slice a).p x) := by
          have := evalIdentityFilter.detIdentityNonneg ((U.slice a).p x)
          linarith
        rw [Real.exp_add, SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_log hp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hfunImpl]
      exact charZeroSubEqZero
    have key := ih X (U.slice a) _ (hslImpl.2 a ha).1 hcont hENNRealGt
    filter_upwards [key] with L hLLeM
    rw [← (hL.line n).2.2.2.2.1 X U a L]
    refine lt_of_le_of_lt (evalIdentityFilter.sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun x => ?_) hLLeM
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := evalIdentityFilter.logDetIdentityLe (U.slice a) L x
    push_cast
    linarith

end Arithmetic.MilnorWood.CountImpl
