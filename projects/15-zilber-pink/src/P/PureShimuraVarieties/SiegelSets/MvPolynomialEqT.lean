import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul
import P.SiegelModularVarieties.UniformizingMaps.Chart
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.subringInProof
open Matrix Filter Topology Metric PureShimura.Dt PureShimura.H PureShimura.L PureShimura.AdelicGaloisAction
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {M : ℕ} {D : Dt} {γ : memPts D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {κ I : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {z : I → MatrixMvPolynomialCondition D.n ℝ} {c₀ : κ} {u : κ → ℂ}

theorem invNeZeroDivEqInvMul {x : MatrixMvPolynomialCondition D.n ℝ} (h : IdealIndRenameBindData (θ x) (θ y)) : totalDegreeEqAeval θ c₀ y = totalDegreeEqAeval θ c₀ x := funext (mulDivMulLeftMulNeZeroIffLeftEq h c₀)
theorem tendstoGtArithmeticAction {l : Filter I} (g : γ ∈ D.subMembership M) (t : Tendsto z l (𝓝[D.X] y)) :
    Tendsto (fun i => arithmeticAction γ (z i)) l (𝓝[D.X] arithmeticAction γ y) :=
  (((continuous_const.matrix_mulVec continuous_id : Continuous (arithmeticAction γ)).continuousWithinAt).tendsto_nhdsWithin
    fun _ => addSubgroupMembership g).comp t
theorem subMembershipIff {N : ℕ} {β : memPts D.n} (g : γ ∈ D.subMembership N) (b : β ∈ D.subMembership N) : γ * β⁻¹ ∈ D.subMembership M ↔ expSym M γ.1 β.1 := by
  refine ⟨fun h => ?_, fun h => subMembershipMembership_2 (mul_mem g (inv_mem b)) ?_⟩
  · have := expSym_5 (zModEqOne h) (expSym_3 (A := β.1))
    rwa [one_mul, ← Units.val_mul, inv_mul_cancel_right] at this
  · have := expSym_5 h (expSym_3 (A := β⁻¹.1))
    rwa [β.mul_inv] at this
theorem idealInclusion (M0 : 0 < M) (𝒰 : Ultrafilter I) {g : I → memPts D.n} (h : ∀ᶠ i in (𝒰 : Filter I), g i ∈ D.subMembership 3) :
    ∃ γ ∈ D.subMembership 3, ∀ᶠ i in (𝒰 : Filter I), γ * (g i)⁻¹ ∈ D.subMembership M := by
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨t, e⟩ := (𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M))).eq_pure_of_finite
  have k : ∀ᶠ i in (𝒰 : Filter I), (g i).1.map (Int.castRingHom (ZMod M)) = t :=
    show {t} ∈ 𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M)) by rw [e]; exact Ultrafilter.mem_pure.2 rfl
  obtain ⟨j, a, b⟩ := (h.and k).exists
  exact ⟨g j, a, (h.and k).mono fun i c => (subMembershipIff a c.1).2 (expSymIffCastRingHom.2 (b.trans c.2.symm))⟩
variable (c : MatrixIsOpenConvexIsConnectedData D) (h : D.Base M θ 𝒯)
include c h
theorem mvPolynomialEqSubtype : ContinuousOn θ D.X := continuousOn_pi.2 fun k =>
  (((AutomorphicForms.P.pullIff c).1 (h.differentiableAtGtTop k).1).continuousOn.comp c.analyticAtGtPolynomial.2 fun y m => (c.bij.2 y m).1).congr fun y m =>
    (congrArg (θ · k) (c.bij.2 y m).2.1).symm
theorem mulDistinct_3 {l : Filter I} [l.NeBot] {x : I → MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) (t : Tendsto z l (𝓝[D.X] y))
    (n : ∀ᶠ i in l, θ (x i) c₀ ≠ 0 ∧ IdealIndRenameBindData (θ (x i)) (θ (z i))) (r : Tendsto (fun i => totalDegreeEqAeval θ c₀ (x i)) l (𝓝 u)) :
    θ y c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ y = u := by
  have t1 := (mvPolynomialEqSubtype c h y m).tendsto.comp t
  have e : θ y = θ y c₀ • u := tendsto_nhds_unique_of_eventuallyEq t1 ((tendsto_pi_nhds.1 t1 c₀).smul r)
    (n.mono fun i a => funext fun b => (mul_div_cancel₀ _ ((parNeZero a.2 c₀).2 a.1)).symm.trans (congrArg _ (mulDivMulLeftMulNeZeroIffLeftEq a.2 c₀ b)))
  have n0 : θ y c₀ ≠ 0 := fun w => h.model.ne y m (by rw [e, w, zero_smul])
  exact ⟨n0, funext fun b => (div_eq_iff n0).2 ((congrFun e b).trans (mul_comm _ _))⟩
theorem memPtsDistinct (M0 : 0 < M) (𝒰 : Ultrafilter I) (n : ∀ᶠ i in (𝒰 : Filter I), z i ∈ D.X ∧ θ (z i) c₀ ≠ 0)
    (r : Tendsto (fun i => totalDegreeEqAeval θ c₀ (z i)) 𝒰 (𝓝 u)) {T : Finset κ} (hT : T ∈ 𝒯) (u0 : ∏ k ∈ T, u k ≠ 0) :
    ∃ (g : I → memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ), y ∈ D.X ∧ (∀ᶠ i in (𝒰 : Filter I), g i ∈ D.subMembership M) ∧
      Tendsto (fun i => arithmeticAction (g i) (z i)) 𝒰 (𝓝[D.X] y) ∧ θ y c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ y = u := by
  obtain ⟨C, hC⟩ := ((eventually_all_finset T).2 fun k a => (tendsto_id.atTop_mul_const
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 u0 k a))).eventually_gt_atTop ‖u‖).exists
  obtain ⟨𝒞, fin, evalEqFderiv, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => MonodromyFramework.evalLeK (θ := θ) c M0 hT subset_rfl C x.1 x.2
  obtain ⟨b₀, b1Impl⟩ := (fin.image b).bddAbove
  have k : ∀ᶠ i in (𝒰 : Filter I), ∃ γ, γ ∈ D.subMembership M ∧ arithmeticAction γ (z i) ∈ closedBall 0 b₀ ∩ D.X := by
    filter_upwards [n, (eventually_all_finset T).2 fun k a => r.norm.eventually_lt
      ((tendsto_pi_nhds.1 r k).norm.const_mul C) (hC k a)] with i a e
    obtain ⟨γ, g, s, s1, s2⟩ := evalEqFderiv _ a.1
    have p : IdealIndRenameBindData (totalDegreeEqAeval θ c₀ (z i)) (θ (z i)) := ⟨_, a.2, funext fun b => (mul_div_cancel₀ _ a.2).symm⟩
    exact ⟨γ, g, mem_closedBall_zero_iff.2 ((hb s s1 _ s2 fun k w => (MonodromyFramework.normIff_9 (arithmeticActionInProof_2 h g a.1)).2
      ((MonodromyFramework.normIff_9 p).2 (e k w).le)).trans (b1Impl ⟨s, s1, rfl⟩)), addSubgroupMembership g a.1⟩
  obtain ⟨g, hg⟩ := k.choice
  obtain ⟨y, m, t⟩ := ((isCompact_closedBall 0 b₀).inter_right (lieInProof_3 _ _ _ D.mem).2.2.2.1).ultrafilter_le_nhds
    (𝒰.map fun i => arithmeticAction (g i) (z i)) (le_principal_iff.2 (hg.mono fun _ a => a.2))
  have t' : Tendsto (fun i => arithmeticAction (g i) (z i)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨t, hg.mono fun _ a => a.2.2⟩
  exact ⟨g, y, m.2, hg.mono fun _ a => a.1, t', mulDistinct_3 c h m.2 t'
    ((n.and hg).mono fun i a => ⟨a.1.2, arithmeticActionInProof_2 h a.2.1 a.1.1⟩) r⟩
omit c h

theorem mvPolynomialEqT (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (ci : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) : CardAlgOfSizeCondition := by
  intro D M κ _ θ 𝒯 M0 _ h c c₀ v hvImpl h0
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (differentiableAtGtTop _).1 (h.differentiableAtGtTop k).1
  obtain ⟨f, hf⟩ := MonodromyFramework.chartImpl h hA hvImpl h0
  obtain ⟨ψ, a1, a2, -⟩ := ci _ (fun y p => totalDegreeEqAeval θ c₀ (c.pt y) (f p)) v
    (analyticAt_pi_iff.2 fun p => (hA _ v hvImpl).div (hA _ v hvImpl) h0) hf
  refine ⟨fun u => ψ (u ∘ f), AnalyticAt.comp (g := ψ) (f := fun u : κ → ℂ => u ∘ f) a1 (analyticAt_pi_iff.2 fun p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) (f p)).analyticAt _), a2, mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  by_cases e : ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), ∃ x, x ∈ D.X ∧ θ x c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ x = u
  swap
  · exact (Ultrafilter.eventually_not.2 e).mono fun u a b => absurd b a
  obtain ⟨z, hz⟩ := e.choice
  obtain ⟨m, b0Impl⟩ := c.bij.1 v hvImpl
  obtain ⟨T, hT, t0⟩ := h.model.aevalIdentity_3 _ m
  obtain ⟨g, y, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := memPtsDistinct c h M0 𝒰 (hz.mono fun _ a => ⟨a.1, a.2.1⟩)
    ((tendsto_id'.2 le).congr' (hz.mono fun u a => a.2.2.symm)) hT
    (Finset.prod_ne_zero_iff.2 fun k a => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 k a) h0)
  obtain ⟨β, b1Impl, b2Impl⟩ := (h.sep _ y1Impl _ m).1 (lamInProof_9 maxInProof h0 fun b => (congrFun ofRealInv b).symm)
  have t := tendstoGtArithmeticAction b1Impl hRLeY
  rw [← b2Impl] at t
  have t' := (c.analyticAtGtPolynomial.2 _ m).tendsto.comp t
  rw [b0Impl] at t'
  change ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), _ → totalDegreeEqAeval θ c₀ (c.pt (ψ (u ∘ f))) = u
  filter_upwards [hz, y2, t'.eventually a2] with u a b d _
  have w := addSubgroupMembership b a.1
  have k := (invNeZeroDivEqInvMul (arithmeticActionInProof_2 h b1Impl w)).trans ((invNeZeroDivEqInvMul (arithmeticActionInProof_2 h b a.1)).trans a.2.2)
  have p := (c.bij.2 _ (addSubgroupMembership b1Impl w)).2.1
  change ψ (totalDegreeEqAeval θ c₀ (c.pt (c.cd (arithmeticAction β (arithmeticAction (g u) (z u))))) ∘ f) = c.cd (arithmeticAction β (arithmeticAction (g u) (z u))) at d
  rw [p, k] at d
  exact (congrArg (fun s => totalDegreeEqAeval θ c₀ (c.pt s)) d).trans ((congrArg _ p).trans k)

end PureShimura.Z.subringInProof
