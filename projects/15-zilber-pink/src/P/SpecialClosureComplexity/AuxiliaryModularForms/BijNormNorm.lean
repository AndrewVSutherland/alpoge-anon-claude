import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.SpecialClosureComplexity.AuxiliaryModularForms.AddIdentityLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open Matrix MvPolynomial Filter Topology Asymptotics

section bijInProof
open Complex Metric
open SubgroupZModCondition (ValuationLamCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem sumIdentity_701 {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def ContinuousAtTendstoCondition (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem ContinuousAtTendstoCondition.mul (h : ContinuousAtTendstoCondition φ v m) (c : ContinuousAt ψ v) : ContinuousAtTendstoCondition (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem ContinuousAtTendstoCondition.evalLePow (h : ContinuousAtTendstoCondition (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : ContinuousAtTendstoCondition φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem ContinuousAtTendstoCondition.succAevalIff (h : ContinuousAtTendstoCondition φ v (m + 1)) : ContinuousAtTendstoCondition φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem normLePow_67 (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, tendstoGtAtTop, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, tendstoGtAtTop, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem addIffFderiv_2 (a : AnalyticAt ℂ φ v) :
    ContinuousAtTendstoCondition φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, ContinuousAtTendstoCondition (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, tendstoGtAtTop, C0, b⟩ := normLePow_67 a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos tendstoGtAtTop)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have ackBound_4 := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self ackBound_4)).2 _
        (s w (mem_ball_self ackBound_4))))) ackBound_4).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (sumIdentity_701 fun i => (h i).norm_left)
    obtain ⟨r, C, tendstoGtAtTop, C0, b⟩ := normLePow_67 a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v tendstoGtAtTop) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem iffBijCompTendsto (h : v ∈ c.Ω) : ValuationLamCondition D f (c.pt v) m ↔ ContinuousAtTendstoCondition (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.analyticAtGtPolynomial.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.analyticAtGtPolynomial.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  have d := ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (F.restrictScalars ℝ) _).comp (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.analyticAtGtSym_2 hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.analyticAtGtPolynomial.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
end bijInProof

section bijInProof_2
variable {D : Dt}

theorem arithmeticActionEqY_7 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by
  unfold arithmeticAction
  rw [mulVec_mulVec]
  have e : (γ⁻¹).1.map (Int.cast : ℤ → ℝ) * γ.1.map (Int.cast : ℤ → ℝ) = 1 := by
    have := (Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℝ)).symm
    rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  rw [e, one_mulVec]

theorem sumIdentity_574 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {β : Fin (W.existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (hβ : W.BsImpl D β)
    {ω : Fin (W.existsFderivContDiff D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) (z : Fin ch.N → ℂ) :
    ∃ c : Fin (W.existsFderivContDiff D) → ℂ, z = ∑ b, c b • ω b := by
  obtain ⟨li, hN⟩ := linearIndependentIdentity_3 ch hc ce hβ hω
  let linearCombinationInProof_3 : (Fin (W.existsFderivContDiff D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective linearCombinationInProof_3 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  obtain ⟨c, hc'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj z
  exact ⟨c, by rw [← hc']; exact Fintype.linearCombination_apply ℂ ω c⟩

theorem singleIdentity_144 {N : ℕ} (L : (Fin N → ℂ) →L[ℂ] ℂ) (x : Fin N → ℂ) : L x = ∑ i, x i * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem addIff_45 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) {β : Fin (W.existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ}
    (hβ : W.BsImpl D β) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    SubgroupZModCondition.ValuationLamCondition D f y 0 ∧ ∀ j, SubgroupZModCondition.ValuationLamCondition D f y (j + 1) ↔ f y = 0 ∧ ∀ a, SubgroupZModCondition.ValuationLamCondition D (W.pderivEqTotalDegree D (β a) f) y j := by
  obtain ⟨ω, hω⟩ := existsBij ch hc ce hβ
  have hvImpl := (ch.bij.2 y hy).1
  have eyImpl := (ch.bij.2 y hy).2.1
  have afImpl := (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv f).1 hf
  have ord : ∀ (g : MatrixMvPolynomialCondition D.n ℝ → ℂ) m, SubgroupZModCondition.ValuationLamCondition D g y m ↔ ContinuousAtTendstoCondition (fun w => g (ch.pt w)) (ch.cd y) m := fun g m => by
    rw [← iffBijCompTendsto ch hc ce hvImpl (f := g) (m := m), eyImpl]
  have hBij : ∀ a, (fun w => W.pderivEqTotalDegree D (β a) f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)]
      fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a) := fun a => by
    filter_upwards [ch.op.1.mem_nhds hvImpl] with w hw
    have hw' := ch.bij.1 w hw
    rw [← hω a, fderivIdentity_36 ch hw'.1 _ (by rw [hw'.2]; exact (afImpl w hw).differentiableAt), hw'.2]
  refine ⟨?_, fun j => ?_⟩
  · rw [ord]
    exact ((afImpl _ hvImpl).continuousAt.tendsto.isBigO_one ℝ).congr_right fun w => (pow_zero _).symm
  · rw [ord, addIffFderiv_2 (afImpl _ hvImpl)]
    simp only [ord, eyImpl]
    refine and_congr Iff.rfl ⟨fun h a => ?_, fun h i => ?_⟩
    · refine (isBigO_congr (hBij a) EventuallyEq.rfl).2 ?_
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a)) =
          fun w => ∑ i, ω a i * fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1) :=
        funext fun w => singleIdentity_144 _ _
      rw [e]
      exact sumIdentity_701 fun i => (h i).mul continuousAt_const
    · obtain ⟨c, hc'⟩ := sumIdentity_574 ch hc ce hβ hω (Pi.single i 1)
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1)) =
          fun w => ∑ b, c b * fderiv ℂ (fun w => f (ch.pt w)) w (ω b) := funext fun w => by
        rw [hc', map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      rw [e]
      exact sumIdentity_701 fun b => ContinuousAtTendstoCondition.mul ((isBigO_congr (hBij b) EventuallyEq.rfl).1 (h b)) continuousAt_const

theorem valueEqZero_1298 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hf : D.OpensDifferentiableAtToMulData f) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (h : ∀ j, SubgroupZModCondition.ValuationLamCondition D f y j) : ∀ x ∈ D.X, f x = 0 := by
  have hvImpl := (ch.bij.2 y hy).1
  have afImpl := (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.differentiableAtGtTop ch differentiableAtGtFderiv f).1 hf
  have hMvPolynomialIdentity_33 : ∀ j, ContinuousAtTendstoCondition (fun w => f (ch.pt w)) (ch.cd y) j := fun j => by
    have := (iffBijCompTendsto ch hc ce hvImpl (f := f) (m := j)).1
    rw [(ch.bij.2 y hy).2.1] at this
    exact this (h j)
  obtain ⟨p, hp⟩ := afImpl _ hvImpl
  have primrecGtEncode : ∀ n (z : Fin ch.N → ℂ), (p n fun _ => z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ k hk =>
      have hPartialSumIdentity : p.partialSum (k + 1) = fun z => p k fun _ => z := by
        funext z
        refine Finset.sum_eq_single _ (fun b hb hnb => ?_) fun hn => ?_
        · have := Finset.mem_range_succ_iff.mp hb
          simp only [hk b (this.lt_of_ne hnb)]
        · exact False.elim (hn (Finset.mem_range.mpr (lt_add_one k)))
      have h1 := hp.isBigO_sub_partialSum_pow (k + 1)
      rw [hPartialSumIdentity] at h1
      have t : Tendsto (fun z : Fin ch.N → ℂ => ch.cd y + z) (𝓝 0) (𝓝 (ch.cd y)) := by
        have := (tendsto_const_nhds (x := ch.cd y)).add (tendsto_id (x := 𝓝 (0 : Fin ch.N → ℂ)))
        rw [add_zero] at this
        exact this
      have h2 : (fun z => f (ch.pt (ch.cd y + z))) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1) := by
        exact ((hMvPolynomialIdentity_33 (k + 1)).comp_tendsto t).congr (fun _ => rfl) fun z => by simp
      have h3 := h2.sub h1
      simp only [sub_sub_cancel] at h3
      exact h3.continuousMultilinearMap_apply_eq_zero
  have ev : (fun w => f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)] 0 := by
    filter_upwards [hp.eventually_hasSum_sub] with w hw
    have : HasSum (fun n => p n fun _ => w - ch.cd y) 0 := by simp only [primrecGtEncode]; exact hasSum_zero
    exact hw.unique this
  have eq := afImpl.eqOn_zero_of_preconnected_of_eventuallyEq_zero ch.op.2.1.isPreconnected hvImpl ev
  intro x hx
  have := eq (ch.bij.2 x hx).1
  simpa [(ch.bij.2 x hx).2.1] using this

theorem arithmeticActionInProof_18 (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {Γ : Subgroup (memPts D.n)} (hΓ : Γ ≤ D.subMembership 3) {k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (hf : SpecialClosureComplexity.ArithmeticActionCastGtCondition D Γ k f) {γ : memPts D.n} (hγ : γ ∈ Γ) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {j : ℕ} (h : SubgroupZModCondition.ValuationLamCondition D f y j) :
    SubgroupZModCondition.ValuationLamCondition D f (arithmeticAction γ y) j := by
  have gi := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (hΓ (inv_mem hγ))
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (hΓ hγ)
  have back := arithmeticActionEqY_7 γ y
  have cont : Continuous (arithmeticAction γ⁻¹) := by
    unfold arithmeticAction; exact continuous_const.matrix_mulVec continuous_id
  have tendstoGtHyperfilter : Tendsto (arithmeticAction γ⁻¹) (𝓝[D.X] (arithmeticAction γ y)) (𝓝[D.X] y) := by
    have := tendsto_nhdsWithin_iff.2 ⟨(cont.continuousAt (x := arithmeticAction γ y)).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => MonodromyFramework.AlgImpl.arithmeticActionMembership gi hz⟩
    rwa [back] at this
  have MatrixSuccCondition : ContinuousWithinAt (fun x => D.castGt (γ.1.map (Int.cast : ℤ → ℂ)) x) D.X y := by
    have analyticAtGtPolynomial := analyticAtGtCastGt_2 ch γ (ch.bij.2 y hy).1
    refine (analyticAtGtPolynomial.continuousAt.comp_continuousWithinAt (ch.analyticAtGtPolynomial.2 y hy)).congr (fun x hx => ?_) ?_
    · simp only [Function.comp_apply, (ch.bij.2 x hx).2.1, idealIdentityCast]
    · simp only [Function.comp_apply, (ch.bij.2 y hy).2.1, idealIdentityCast]
  have subringInProof_8 : ∀ z ∈ D.X, f z = D.castGt (γ.1.map (Int.cast : ℤ → ℂ)) (arithmeticAction γ⁻¹ z) ^ k * f (arithmeticAction γ⁻¹ z) := fun z hz => by
    have := hf.2 γ hγ _ (MonodromyFramework.AlgImpl.arithmeticActionMembership gi hz)
    rw [show arithmeticAction γ (arithmeticAction γ⁻¹ z) = z by simpa using arithmeticActionEqY_7 γ⁻¹ z] at this
    exact this
  let M := (γ⁻¹).1.map (Int.cast : ℤ → ℝ)
  have lin : (fun z => arithmeticAction γ⁻¹ z - y) =O[𝓝[D.X] (arithmeticAction γ y)] fun z => z - arithmeticAction γ y := by
    have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).isBigO_comp (fun z => z - arithmeticAction γ y) (𝓝[D.X] (arithmeticAction γ y))
    refine this.congr_left fun z => ?_
    conv_rhs => rw [← back]
    simp [M, arithmeticAction, mulVec_sub]
  have b1Impl := ((MatrixSuccCondition.tendsto.comp tendstoGtHyperfilter).pow k).isBigO_one ℝ
  have b2Impl := (h.comp_tendsto tendstoGtHyperfilter).trans (lin.norm_norm.pow j)
  refine ((b1Impl.mul b2Impl).congr' ?_ (Eventually.of_forall fun z => one_mul _)).trans (isBigO_refl _ _)
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [subringInProof_8 z hz]; rfl

end bijInProof_2

theorem addIffArithmeticAction (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (differentiableAtGtFderiv : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2) : SubMembershipCondition_3 := fun D => by
  obtain ⟨ch⟩ := MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.ex hc ce differentiableAtGtFderiv D
  refine ⟨fun β f hβ hf y hy => addIff_45 ch hc ce differentiableAtGtFderiv hβ hf hy, fun f hf y hy h => valueEqZero_1298 ch hc ce differentiableAtGtFderiv hf hy h,
    fun Γ hΓ k f hf γ hγ y hy j => ⟨fun h => ?_, fun h => arithmeticActionInProof_18 ch hΓ hf hγ hy h⟩⟩
  have := arithmeticActionInProof_18 ch hΓ hf (inv_mem hγ) (MonodromyFramework.AlgImpl.arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (hΓ hγ)) hy) h
  rwa [arithmeticActionEqY_7] at this

theorem lieInProof_18 : SubMembershipCondition_3 := addIffArithmeticAction PureShimura.L.lieInProof_3 PureShimura.L.lieInProof_6 OptimalSubvarieties.UniformizingMaps.Q.differentiableAtGtFderiv

end PureShimura.AuxiliaryModularForms
