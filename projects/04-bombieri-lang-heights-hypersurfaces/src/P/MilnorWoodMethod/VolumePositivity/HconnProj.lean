import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound
import P.MilnorWoodMethod.VolumePositivity.DifferentiableOn
import P.MilnorWoodMethod.VolumePositivity.EncardEqE
import P.MilnorWoodMethod.VolumePositivity.DegCard

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)
open MetricBallTheory.TopologicalSpaceSpaceCondition.HasStrictDerivAtPowHasStrictDerivTheory MetricBallTheory.TopologicalSpaceSpaceCondition.EncardNeZeroNatCastLtNatCastTheory MetricBallTheory.TopologicalSpaceSpaceCondition.CardNthRootsFinsetDegPosTheory

private theorem SpaceMvPolynomialIsCoveringMapOnData.isPreconnectedMembership (hS : FderivMvPolynomialCondition) {X : Type} [TopologicalSpace X] {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n)
    (hU : U.MvPolynomialEvalCondition) (mvPowerSeriesPderiv : IsOpen U.Ω) {x : X} (hx : x ∈ U.Ω) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x := by
  obtain ⟨hpc, -, hsh, logHeightLeFinrank, -⟩ := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ζ : Hyperbolic.Space n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, depGt_2⟩ := Metric.isOpen_iff.mp hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hsh (Metric.ball (U.p x) r) Metric.isOpen_ball (convex_ball _ r) fun ζ hζ => depGt_2 hζ
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hr)).surjOn (show x ∈ U.detLogIff (U.p x) from ⟨hx, rfl⟩)
  replace hi : σ i (U.p x) = x := hi
  have cardInProof_127 : ContinuousAt (σ i) (U.p x) :=
    (hσ i).2.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hN' : σ i ⁻¹' N ∈ 𝓝 (U.p x) := cardInProof_127.preimage_mem_nhds (by rwa [hi])
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' (Metric.ball_mem_nhds (U.p x) hr))
  have hsr : Metric.ball (U.p x) s ⊆ Metric.ball (U.p x) r := fun ζ hζ => (hsN hζ).2
  have sizedInProof_31 : U.IsOpenDifferentiableOnCondition (Metric.ball (U.p x) s) (σ i) :=
    ⟨Metric.isOpen_ball, (hσ i).2.1.mono hsr, fun ζ hζ => (hσ i).2.2 ζ (hsr hζ)⟩
  refine ⟨σ i '' Metric.ball (U.p x) s, ?_, (convex_ball _ s).isPreconnected.image _ sizedInProof_31.2.1, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hsN hζ).1
  · have h1 := logHeightLeFinrank _ _ sizedInProof_31 (U.p x) (Metric.mem_ball_self hs)
    rw [hi, nhdsWithin_eq_nhds.mpr (mvPowerSeriesPderiv.mem_nhds hx)] at h1
    have h2 : ∀ᶠ x' in 𝓝 x, U.p x' ∈ Metric.ball (U.p x) s :=
      (hpc.continuousAt (mvPowerSeriesPderiv.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hs)
    filter_upwards [h1, h2] with x' h1Impl h2'
    exact ⟨U.p x', h2', h1Impl⟩

theorem hconnProj : ModelConditionCondition_23 := by
  intro hL hC n d m X _ U y hU mvPowerSeriesPderiv hy hm
  obtain ⟨hspImpl, hconn⟩ := hU
  set E := degCard (d + 2) m hm with hBallIdentity_2
  obtain ⟨-, -, -, -, hE, -⟩ := hC n d X U y hspImpl hy
  obtain ⟨hEcImpl, hHconn_3⟩ := hE E
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨z₀, hz₀⟩ : ((E.proj y) ⁻¹' {x₀}).Nonempty := by
    rw [← Set.encard_pos, hHconn_3.2 x₀ hx₀]
    exact_mod_cast E.deg_pos
  have hProjEqBy : E.proj y z₀ ∈ U.Ω := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
    rw [hz₀]; exact hx₀
  obtain ⟨e, he, hcov, hcard⟩ := encardEqE (E.proj y) U.Ω E.deg mvPowerSeriesPderiv hconn
    (fun x hx N hN => SpaceMvPolynomialIsCoveringMapOnData.isPreconnectedMembership hL.fderivIdentity_2 U hspImpl mvPowerSeriesPderiv hx hN) hHconn_3.1 hHconn_3.2 z₀
    hProjEqBy
  set C := connectedComponentIn (E.proj y ⁻¹' U.Ω) z₀ with hCdef
  set π : C → X := E.proj y ∘ Subtype.val with mvPolynomialSubalgebraOpens
  have hContinuousEqContinuousOnUniv : Continuous π := hEcImpl.comp continuous_subtype_val
  have hHcardIdentity : U.ChartMvPolynomialChartAtSourceData π e := ⟨hcov, hcard⟩
  have hsub : ∀ w : C, π w ∈ U.Ω := fun w => (connectedComponentIn_subset (E.proj y ⁻¹' U.Ω) z₀ w.2 : _)
  have hyi : ∀ i, U.OpensDifferentiableAtToMulData fun x => y x i := fun i => (hy.2.2 i).1
  refine ⟨C, inferInstance, π, e, he, hHcardIdentity, hContinuousEqContinuousOnUniv, ⟨(hL.cover n X C U π e hspImpl hHcardIdentity).1, ?_⟩, ?_, ?_⟩
  · have : (U.pull π).Ω = Set.univ := Set.eq_univ_of_forall hsub
    rw [this]
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
      (isConnected_connectedComponentIn_iff.mpr hProjEqBy)
    exact isConnected_univ
  · refine ⟨E, fun w => w.1.1.2, by fun_prop, fun w => w.1.2.symm, fun w w' hw => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)))
  · intro i j hij
    have oneLeExpExp : ∀ w : C, (w.1.1.2 : LamCountableCondition (d + 2) m).1.2 ⟨(i, j), hij⟩ ^ m = y (π w) i - y (π w) j := by
      intro w
      have h1 := (w.1.1.2 : LamCountableCondition (d + 2) m).2 ⟨(i, j), hij⟩
      have h2 : y w.1.1.1 = E.q w.1.1.2 := w.1.2
      rw [h1]
      exact congrArg₂ (· - ·) (congrFun h2 i).symm (congrFun h2 j).symm
    have hrc : Continuous fun w : C => (w.1.1.2 : LamCountableCondition (d + 2) m).1.2 ⟨(i, j), hij⟩ :=
      (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp ((continuous_subtype_val : Continuous (Subtype.val : E.Over y → X × E.E)).comp
          continuous_subtype_val))))
    have hNeInProof : ∀ x, y x i - y x j ≠ 0 := fun x h => hij ((hy.2.1 x).1 (sub_eq_zero.mp h))
    refine ⟨fun w => (w.1.1.2 : LamCountableCondition (d + 2) m).1.2 ⟨(i, j), hij⟩, ⟨?_, ?_⟩, fun w _ => oneLeExpExp w⟩
    · intro O σ hσ
      have hs : U.IsOpenDifferentiableOnCondition O (π ∘ σ) := ⟨hσ.1, hContinuousEqContinuousOnUniv.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact differentiableOnInProof_6 hm hσ.1 (hrc.comp_continuousOn hσ.2.1)
        ((hyi i O _ hs).sub (hyi j O _ hs)) (fun ξ _ => oneLeExpExp (σ ξ)) (fun ξ _ => hNeInProof _)
    · obtain ⟨aevalEqEvalEval, hring, heq, -⟩ := hL.detIdentityZeroLeOne n X U hspImpl
      have hneg : U.MvPolynomialEvalCondition_3 fun _ => -1 := by simpa using aevalEqEvalEval (MvPolynomial.C (-1))
      have hg : U.MvPolynomialEvalCondition_3 fun x => y x i - y x j :=
        heq _ _ (hring _ _ (hy.2.2 i) (hring _ _ hneg (hy.2.2 j)).2).1 (fun x _ => by
          simp only [Pi.add_apply, Pi.mul_apply]; ring)
      obtain ⟨b, K', hK'⟩ := (aevalEqEvalEval U.Δ).2
      obtain ⟨a, K, hK⟩ := hg.2
      refine ⟨a, max 1 K' ^ a + K, fun w hw => ?_⟩
      have hw' : π w ∈ U.Ω := hw
      change ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ ^ a * ‖_‖ ≤ _ * (1 + detIdentity (U.p (π w))) ^ (a * (U.Δ.totalDegree + 1))
      set t := ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ with ht
      set P := 1 + detIdentity (U.p (π w)) with hP
      set D := U.Δ.totalDegree
      have hP1 : 1 ≤ P := by
        have : 0 ≤ detIdentity (U.p (π w)) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hQ1Impl : 1 ≤ P ^ (D + 1) := one_le_pow₀ hP1
      have ht0Impl : 0 ≤ t := norm_nonneg _
      have htbImpl : t ^ b * t ≤ K' * P ^ (b * (D + 1)) := hK' _ hw'
      have hQMembership : t ≤ max 1 K' * P ^ (D + 1) := by
        rcases le_or_gt t (P ^ (D + 1)) with h | h
        · exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hQb : P ^ (b * (D + 1)) ≤ t ^ b := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h.le b
          have hPowEqPowPos_35 : 0 < t ^ b := pow_pos (lt_of_le_of_lt (by positivity) h) b
          have hAddNonnegIdentity : 0 ≤ K' := by
            by_contra hFderivEqBy
            replace hFderivEqBy := not_le.mp hFderivEqBy
            have : K' * P ^ (b * (D + 1)) < 0 := mul_neg_of_neg_of_pos hFderivEqBy (by positivity)
            nlinarith [mul_nonneg hPowEqPowPos_35.le ht0Impl]
          have : t ≤ K' := by
            by_contra hlt
            replace hlt := not_le.mp hlt
            have := mul_lt_mul_of_pos_left hlt hPowEqPowPos_35
            nlinarith [mul_le_mul_of_nonneg_left hQb hAddNonnegIdentity]
          exact this.trans ((le_max_right 1 K').trans (le_mul_of_one_le_right (by positivity) hQ1Impl))
      have hr : ‖(w.1.1.2 : LamCountableCondition (d + 2) m).1.2 ⟨(i, j), hij⟩‖ ≤ 1 + ‖y (π w) i - y (π w) j‖ := by
        rcases le_or_gt ‖(w.1.1.2 : LamCountableCondition (d + 2) m).1.2 ⟨(i, j), hij⟩‖ 1 with h | h
        · linarith [norm_nonneg (y (π w) i - y (π w) j)]
        · have := le_self_pow₀ h.le hm.ne'
          rw [← norm_pow, oneLeExpExp w] at this
          linarith
      have hEvalEqZero : t ^ a * ‖y (π w) i - y (π w) j‖ ≤ K * P ^ (a * (D + 1)) := hK _ hw'
      have addBoundCls : t ^ a ≤ max 1 K' ^ a * P ^ (a * (D + 1)) := by
        rw [mul_comm a, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ ht0Impl hQMembership a
      calc t ^ a * ‖(w.1.1.2 : LamCountableCondition (d + 2) m).1.2 ⟨(i, j), hij⟩‖
          ≤ t ^ a * (1 + ‖y (π w) i - y (π w) j‖) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = t ^ a + t ^ a * ‖y (π w) i - y (π w) j‖ := by ring
        _ ≤ max 1 K' ^ a * P ^ (a * (D + 1)) + K * P ^ (a * (D + 1)) := add_le_add addBoundCls hEvalEqZero
        _ = (max 1 K' ^ a + K) * P ^ (a * (D + 1)) := by ring

end Arithmetic.MilnorWood.VolumePositivity
