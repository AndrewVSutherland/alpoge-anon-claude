import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.InlInrSymConditionCondition
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
import P.SiegelModularVarieties.UniformizingMaps.MaxIdentityConn
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem expConditionGtSum {κ : Type} [Fintype κ] (t : κ → ℂ) (F : κ → ℂ → ℂ) (h : ∀ k, ExpCondition_11 (F k)) :
    ExpCondition_11 fun u => ∑ k, t k * F k u := by
  choose C hC using h
  refine ⟨∑ k, (‖t k‖ + 1) * |C k|, fun u h1 h2 => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : |C k| ≤ ∑ k, (‖t k‖ + 1) * |C k| :=
    (le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans
      (Finset.single_le_sum (f := fun k => (‖t k‖ + 1) * |C k|) (fun k _ => by positivity) (Finset.mem_univ k))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (by simp) ((hC k u h1 h2).trans ?_) (norm_nonneg _) (by positivity)
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) (by linarith))) (Real.exp_pos _).le (abs_nonneg _)

theorem SubmoduleCompletionMeasureCondition.lift {g r : ℕ} {m : Type} [Fintype m] {U : IooCarrierCondition (g + r) m} (hU : SubmoduleCompletionMeasureCondition U) {β : ℂ → submoduleInProof_9 (g + r)}
    (hβ : AnalyticOnNhdMapsToCondition_4 U β) : ∃ C : ℝ, ∀ u ∈ HsInProof, ∀ i j, |(ssImpl (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
  obtain ⟨C, hC⟩ := hU.matrixEqFinitePlace
  obtain ⟨-, hm, C', hC'⟩ := hβ
  refine ⟨|C| * (2 + |C'|), fun u hu i j => (hC _ (hm hu) i j).trans ?_⟩
  have hy : 0 < u.im := hu
  have h0 := norm_nonneg (U.x (β u))
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_self (show 0 ≤ 2 + |C'| by positivity)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (by nlinarith) (Real.log_nonneg (by linarith)) (abs_nonneg _)

def mulMemE {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    (n × n → ℂ) ≃L[ℂ] (n × n → ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y x => (A * of fun i j => y (i, j)) x.1 x.2
    map_add' := fun y y' => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c y => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
        mul_left_comm]
    invFun := fun y x => (A⁻¹ * of fun i j => y (i, j)) x.1 x.2
    left_inv := fun y => by
      funext x
      exact congrFun (congrFun (nonsing_inv_mul_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2
    right_inv := fun y => by
      funext x
      exact congrFun (congrFun (mul_nonsing_inv_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2 }

theorem rootFix : CoefficientNormCondition := by
  intro _ c1 coreInProof_11 b2Impl t1 coreRoot root goodSubmodule_2 fix existsMatrixFinrank valuationBound_25 existsMatrixCast top g r m d _ _ _ U v1 C Q D a s idealIdentity A hU hF hS c H hdn hMulIdentity_16 hom
  obtain ⟨⟨hIsOpenEqIsOpenBall, hDrestrict, ha⟩, ⟨hs, hg⟩, aevalElim_16, honeImpl⟩ := hS
  have hD : ∀ᶠ w in 𝓝 a, w ∈ D := hIsOpenEqIsOpenBall.mem_nhds ha
  have hW : ∀ w ∈ D, s w ∈ C.W := fun w hw => hF.all.1 ▸ (aevalElim_16 w hw).1.2.1
  have differentiableAtInProof_33 : ∀ w ∈ D, (C.subgroupInProof_15 (s w)).det ≠ 0 := fun w hw => (C.ne _ (hW w hw)).2
  have hA : A.det ≠ 0 := fun h0 => differentiableAtInProof_33 a ha (by rw [← honeImpl, det_mul, h0, zero_mul])
  have hG : C.G = C.subgroupInProof_15 := funext fun v => by simp [submonoidMatrix.G, hF.all.2]
  have hFactorialBound : AnalyticOnNhdMatrixCondition ℂ (fun w => A * idealIdentity w) D := fun i j w hw =>
    analyticAtGtMul (f := fun _ => A) (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) i j
  have hc : AnalyticOnNhdMatrixCondition ℂ c D := fun i j w hw => analyticAtGtMul (fun i j => hFactorialBound i j w hw)
    (analyticAtGt_19 (fun i j => AnalyticAt.comp (g := fun v => C.subgroupInProof_15 v i j) (C.subgroupInProof_30 i j _ (C.sub (hW w hw))) (hs w hw))
      (differentiableAtInProof_33 w hw)) i j
  have hcd : ∀ w ∈ D, (c w).det ≠ 0 := fun w hw => by
    simp only [c, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero hA (aevalElim_16 w hw).2) (inv_ne_zero (differentiableAtInProof_33 w hw))
  have hc1 : c a = 1 := by
    simp only [c, honeImpl]
    exact mul_nonsing_inv _ (differentiableAtInProof_33 a ha).isUnit
  have hHt := b2Impl d _ c D H hIsOpenEqIsOpenBall hDrestrict hc hcd hom ⟨a, ha, hc1⟩
  let σ : (d → ℂ) → ZModTailDistSigData (g + r) (nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r)) := fun w => (s w, fun e => idealIdentity w e.1 e.2)
  have hσ : ∀ w ∈ D, AnalyticAt ℂ σ w := fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun e => hg e.1 e.2 w hw)
  have hsh : ∀ w ∈ D, (w, σ w) ∈ openPartialHomeomorphEqTarget U Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (hIsOpenEqIsOpenBall.mem_nhds hw) fun y hy => (aevalElim_16 y hy).1⟩
  obtain ⟨Γ, hΓ, hEqnCondition⟩ := coreInProof_11 _ _ _ Q.h _ U.Γ (c1 _ m _ _ U Q) (a, σ a) (hsh _ ha)
  set S0 := connectedComponentIn (openPartialHomeomorphEqTarget U Q) (a, σ a) with hS0
  have hgr : ∀ w ∈ D, (w, σ w) ∈ S0 := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' D) := hDrestrict.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a, σ a)) ⟨_, ha, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hsh w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have arithmeticLevelSeven_35 : ∀ p ∈ S0, SubMatrixRelEqCases U Q p.1 p.2 := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    exact h2 ▸ h3.self_of_nhds
  set L := mulMemE A hA.isUnit with hL
  have hcov := coreRoot _ _ _ Q.h S0 Γ L hEqnCondition
  set S := (fun p : inrIdentitySubmodule (g + r) d (nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r)) => (p.1, p.2.1, L p.2.2)) '' S0 with hSd
  have hconn : IsConnected S := (isConnected_connectedComponentIn_iff.2 (hsh _ ha)).image _ (by fun_prop)
  have mvPowerSeriesPderiv : ∀ p ∈ S, p.2.1 ∈ U.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (arithmeticLevelSeven_35 p hp).2.1
  have hsecImpl : ∀ w ∈ D, (w, s w, fun x : nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r) => (A * idealIdentity w) x.1 x.2) ∈ S := fun w hw =>
    ⟨_, hgr w hw, rfl⟩
  have hlift : ∀ β, Lift Q.h S β → AnalyticOnNhdMapsToCondition_4 U (fun u => (β u).2.1) ∧ ∀ x, ExpCondition_11 fun u => (β u).2.2 x := fun β hβ => by
    have h0 := root _ m d _ U Q S0 (fun u => ((β u).1, (β u).2.1, L.symm (β u).2.2)) arithmeticLevelSeven_35
      ⟨fun u hu => (analyticAt_fst.comp (hβ.analyticAtGtPolynomial u hu)).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp (hβ.analyticAtGtPolynomial u hu))).prod
          ((L.symm.analyticAt _).comp (analyticAt_snd.comp (analyticAt_snd.comp (hβ.analyticAtGtPolynomial u hu))))), fun u hu => by
        obtain ⟨p, hp, h⟩ := hβ.mem u hu
        simpa only [← h, ContinuousLinearEquiv.symm_apply_apply] using hp, hβ.powDvdIdeal⟩
    refine ⟨h0.1, fun x => ?_⟩
    have := expConditionGtSum (fun k => A x.1 k) _ fun k => h0.2 (k, x.2)
    convert this using 2 with u
    exact congrFun (L.apply_symm_apply (β u).2.2).symm x
  have hM : MvPolynomialSubgroupConnToCData Q.h S Γ := ⟨hcov, hconn, fun γ hγ => (hU.baseVarInProof_4 γ (hΓ hγ)).1, fun p hp => hU.mem _ (mvPowerSeriesPderiv p hp),
    fun β hβ => hU.lift (hlift β hβ).1⟩
  obtain ⟨𝔩, 𝔫, hn⟩ := goodSubmodule_2 g r d _ Q.h S Γ hM
  have hT : sym (s a) ∈ (fun p : inrIdentitySubmodule (g + r) d (nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r)) => sym p.2.1) '' S := ⟨_, hsecImpl a ha, rfl⟩
  have hsingImpl : ∀ {F : (d → ℂ) → matrixSymplecticGroup (g + r) ℂ}, AnalyticOnNhdMatrixCondition ℂ F D → AnalyticOnNhdMatrixCondition ℂ F {a} := fun h i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact h i j a ha
  have groupInProof_3 := t1 _ m d U v1 C Q.h S Γ H s (fun w => A * idealIdentity w) a hcov hconn.isPreconnected hΓ mvPowerSeriesPderiv
    (hs a ha).continuousAt (hsingImpl hFactorialBound) (by rw [hG]; exact honeImpl)
    (hD.mono fun w hw => ⟨hsecImpl w hw, hW w hw, by rw [hG]; exact hHt w hw⟩)
  have hcst := existsMatrixFinrank _ d Q.h S Γ C.subgroupInProof_15 s (fun w => A * idealIdentity w) a hcov hconn.isPreconnected
    (fun p hp => ⟨fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact C.subgroupInProof_30 i j _ (mvPowerSeriesPderiv p hp), fun γ hγ =>
      (hF.sign γ (hΓ hγ)).imp fun ε h => ⟨h.1, h.2 _ (mvPowerSeriesPderiv p hp)⟩⟩)
    (fun β hβ i j => ⟨hF.powDvdIdeal i j _ (hlift β hβ).1, (hlift β hβ).2 _⟩) (hs a ha) (hsingImpl hFactorialBound) honeImpl
    (by rw [honeImpl]; exact differentiableAtInProof_33 a ha) (hD.mono hsecImpl) hdn
  have hupImpl := existsMatrixCast g r d 𝔫 c a (hsingImpl hc) hc1 (hD.mono fun w hw => by
    have := valuationBound_25 g r Γ _ 𝔫 _ hcst (hn.inlEqMvPolynomial _ hT).2.2.1.1
      (fun γ hγ => ⟨hM.baseVarInProof_4 γ hγ, fix g r _ Γ 𝔩 𝔫 hn ⟨_, hT⟩ γ hγ (hU.baseVarInProof_4 γ (hΓ hγ)).2⟩) _ ⟨_, hsecImpl w hw, rfl⟩ (differentiableAtInProof_33 w hw)
    convert this using 1
    simp only [c, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
    rfl)
  refine ⟨S, Γ, 𝔩, 𝔫, hM, hn, hsecImpl, fun E hE => Submodule.finrank_mono (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨x, hx, h⟩ := top g r _ Γ 𝔩 𝔫 H hn hMulIdentity_16 groupInProof_3 hupImpl _ hT B hB
  exact (show ev _ (OptimalSubvarieties.toC B) ∈ E from h ▸ hE x hx)

end OptimalSubvarieties.UniformizingMaps
