import P.PureShimuraVarieties.ShimuraDatumOperations.FillRenameEq
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
namespace TorCondition
open SiegelModularVarieties.F

theorem metricPos {m : ℕ} {κ : Type} [Fintype κ] {g : (Fin m → ℂ) → κ → ℂ} {r : ℝ} (tendstoGtAtTop : 0 < r) {c₀ : κ}
    (d : DifferentiableOn ℂ g (Metric.ball 0 r)) (h0 : g 0 c₀ ≠ 0)
    (i : Function.Injective (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) 0)) :
    ∃ r' ≤ r, 0 < r' ∧ (∀ w ∈ Metric.ball 0 r', g w c₀ ≠ 0) ∧
      DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 r') ∧
      Function.Injective (fderiv ℂ (fun w c => g w c / g w c₀) 0) := by
  have d0 := d.differentiableAt (Metric.ball_mem_nhds 0 tendstoGtAtTop)
  have supportEqUpdate := differentiableAt_pi.1 d0 c₀
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (supportEqUpdate.continuousAt.eventually_ne h0)
  have nz : ∀ w ∈ Metric.ball (0 : Fin m → ℂ) (min r ε), g w c₀ ≠ 0 := fun w h =>
    he w (Metric.ball_subset_ball (min_le_right _ _) h)
  have d1 := differentiableOn_pi.1 (d.mono (Metric.ball_subset_ball (min_le_left r ε)))
  have d2 : DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 (min r ε)) :=
    differentiableOn_pi.2 fun c => ((d1 c).mul ((d1 c₀).inv nz)).congr fun _ _ => div_eq_mul_inv _ _
  have nb := Metric.ball_mem_nhds (0 : Fin m → ℂ) (lt_min tendstoGtAtTop e0)
  refine ⟨_, min_le_left _ _, lt_min tendstoGtAtTop e0, nz, d2, (injective_iff_map_eq_zero _).2 fun v hvImpl => ?_⟩
  have e1 := ((supportEqUpdate.hasFDerivAt.smul (d2.differentiableAt nb).hasFDerivAt).congr_of_eventuallyEq (f₁ := g)
    (Filter.mem_of_superset nb fun w h => funext fun c => (mul_div_cancel₀ _ (nz w h)).symm)).fderiv
  let τ : (Fin (m + 1) → ℂ) →L[ℂ] Fin m → ℂ := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  have e2 : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) _ 0 :=
    ((hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add (1 : ℂ)).smul
      (HasFDerivAt.comp (g := g) 0 d0.hasFDerivAt τ.hasFDerivAt)
  rw [e2.fderiv] at i
  have z := (injective_iff_map_eq_zero _).1 i (Fin.cons (-(fderiv ℂ (fun w => g w c₀) 0 v / g 0 c₀)) v) (by
    have t : ∀ a : ℂ, τ (Fin.cons a v) = v := fun a => rfl
    funext c
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, t, e1]
    simp [hvImpl, show Fin.tail (0 : Fin (m + 1) → ℂ) = 0 from rfl]
    field_simp
    ring)
  exact funext fun j => congrFun z j.succ

theorem vanishingIdealIff (fill : SiegelModularVarieties.IdealMvPolynomialCondition_4) (valuationBoundContainsSpecialLe : SiegelModularVarieties.DifferentiableOnMetricCondition) (k1Impl : submoduleMatrix_9) (k2Impl : ModelClosedConditionCondition_2) (kroneckerMapEqTrace : ModelClosedConditionCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition)
    (fkImpl : F.IsCompactRelBoundCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (isUnitComap : mvPolynomialInProof_2.BaseConditionMinpolyIdentity) (lo : mvPolynomialInProof_2.IsCompactSpanBoundCondition) (rk : F.MinpolyIdentityMvPolynomialCondition) : CharZeroFamCondition := by
  intro D M κ _ θ 𝒯 m0 maxLeMaxRightMap b U y o
  have auImpl : ∀ γ ∈ D.subMembership M, ArithmeticActionCondition_2 D.L D.y₀ γ := fun γ h => (((lv D M).1 γ).1 h).1
  have sub : fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) ⊆ D.X := by rintro _ ⟨γ, h, x, hx, rfl⟩; exact aevalMemO (auImpl γ h) hx.1
  have pa : ∀ γ ∈ D.subMembership M, ∀ x ∈ D.X, IdealIndRenameBindData (θ x) (θ (arithmeticAction γ x)) := fun γ h x hx =>
    (b.sep x hx _ (aevalMemO (auImpl γ h) hx)).2 ⟨γ, h, rfl⟩
  have st : ∀ γ ∈ D.subMembership M, ∀ x ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y), arithmeticAction γ x ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) := by
    rintro γ h _ ⟨δ, h', x, hx, rfl⟩
    exact ⟨γ * δ, mul_mem h h', x, hx, (arithmeticActionIdentity _ _ _).symm⟩
  have totalDegreeIffEval : ∀ c₀, ∀ z ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y), θ z c₀ ≠ 0 → ∃ x ∈ D.submoduleSubmodule U y, θ x c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ z = totalDegreeEqAeval θ c₀ x := by
    rintro c₀ _ ⟨γ, h, x, hx, rfl⟩ z0
    obtain ⟨s, s0, e⟩ := pa γ h x hx.1
    exact ⟨x, hx, fun h => z0 (by rw [e, Pi.smul_apply, h, smul_zero]), funext fun c => by
      rw [totalDegreeEqAeval, e]; exact mul_div_mul_left _ _ s0⟩
  obtain ⟨k, -, primeInProof⟩ := b.full
  have valueNonpos : ∀ f ∈ isHomogeneousIdentity θ, D.OpensDifferentiableAtToMulData f ∧ ((∀ x ∈ D.submoduleSubmodule U y, f x = 0) → ∀ x ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y), f x = 0) := by
    rintro _ ⟨j, P, hP, -, rfl⟩
    refine ⟨((primeInProof j _).2 ⟨P, hP, fun _ _ => rfl⟩).1.1, ?_⟩
    rintro h _ ⟨γ, a, x, hx, rfl⟩
    obtain ⟨s, -, e⟩ := pa γ a x hx.1
    change eval _ P = 0
    rw [e, hsmImpl hP]; exact mul_eq_zero_of_right _ (h x hx)
  refine aevalEqZero_6 fill valuationBoundContainsSpecialLe k1Impl k2Impl kroneckerMapEqTrace b.model sub ⟨y, xInclusion _ _ (yMemSubmoduleSubmodule o.1)⟩
    (fun f a f' a' h => ((addBound_3 D U y o).2.2.2.2.2.2.2.1 f f' (valueNonpos f a).1 (valueNonpos f' a').1 fun x hx =>
      h x (xInclusion _ _ hx)).imp (valueNonpos f a).2 (valueNonpos f' a').2) (fun z hz x hx p => ?_) (fun c₀ q => ?_)
    (fun c₀ T hT x hx h => ?_) ?_
  · obtain ⟨δ, h, rfl⟩ := (b.sep z (sub hz) x hx).1 p
    exact st δ h z hz
  · obtain ⟨R, a, h⟩ := rk D M κ θ 𝒯 m0 maxLeMaxRightMap b U y c₀ o q
    refine ⟨R, a, evalEqZero_31.2 fun z hz z0 => ?_⟩
    obtain ⟨x, hx, x0, e⟩ := totalDegreeIffEval c₀ z hz z0
    rw [e]; exact h x hx x0
  · have p0 := norm_pos_iff.2 h
    obtain ⟨K, kX, toSubringInProof, hK⟩ := lo D M κ θ 𝒯 m0 maxLeMaxRightMap b (‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1)) (by positivity)
    have sigInProof : ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) * ‖x‖ ^ T.card < ‖∏ i ∈ T, x i‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) p0
    generalize ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) = ε at hK sigInProof
    have sc : IsCompact (K ∩ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) := by
      have := toSubringInProof.inter_right ((((fkImpl D U y o).1 K kX toSubringInProof).subset
        (Set.sep_subset _ fun Z => ∃ γ ∈ D.subMembership M, Z = arithmeticAction γ '' D.submoduleSubmodule U y)).isClosed_sUnion (by
          rintro _ ⟨-, γ, a, rfl⟩
          rw [(algebraicIndependentEqZero lv mulVecLinArithmeticAction (auImpl γ a) o).2.1]; exact isClosedSubmoduleSubmodule (ch D).2.2.1))
      convert this using 1
      refine Set.ext fun v => and_congr_right fun hvImpl => ⟨?_, ?_⟩
      · rintro ⟨γ, a, w, hw, rfl⟩
        exact ⟨_, ⟨⟨⟨γ, auImpl γ a, rfl⟩, _, ⟨w, hw, rfl⟩, hvImpl⟩, γ, a, rfl⟩, w, hw, rfl⟩
      · rintro ⟨_, ⟨-, γ, a, rfl⟩, w, hw, rfl⟩
        exact ⟨γ, a, w, hw, rfl⟩
    have := isCompact_iff_compactSpace.1 sc
    have addBound_2 : ∀ c, Continuous fun p : ↥(K ∩ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) × (κ → ℂ) => θ p.1 c := fun c =>
      (((ho D).2.1 _ (b.differentiableAtGtTop c).1).1.mono fun v hvImpl => kX hvImpl.1).restrict.comp continuous_fst
    have cbImpl := isClosedMap_snd_of_compactSpace _
      (isClosed_eq (continuous_pi addBound_2) ((addBound_2 c₀).smul continuous_snd))
    have op : IsOpen {z : κ → ℂ | ε * ‖z‖ ^ T.card < ‖∏ i ∈ T, z i‖} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨⟨v, _⟩, e, rfl⟩ := closure_minimal (by
      rintro _ ⟨h1, z, ⟨hz, z0⟩, rfl⟩
      have ez : θ z = θ z c₀ • totalDegreeEqAeval θ c₀ z := funext fun c => (mul_div_cancel₀ _ z0).symm
      obtain ⟨δ, a, v, hvImpl, rfl⟩ := hK T hT z (sub hz) (by
        have pr : ∏ i ∈ T, θ z i = θ z c₀ ^ T.card * ∏ i ∈ T, totalDegreeEqAeval θ c₀ z i := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => congrFun ez i
        rw [pr, congrArg norm ez, norm_smul, mul_pow, norm_mul, norm_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity))
      obtain ⟨s, s0, e⟩ := pa δ a v (kX hvImpl)
      have := st _ (inv_mem a) _ hz
      rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval] at this
      refine ⟨(⟨v, hvImpl, this⟩, totalDegreeEqAeval θ c₀ (arithmeticAction δ v)), smul_right_injective _ s0 ?_, rfl⟩
      change s • θ v = s • θ v c₀ • totalDegreeEqAeval θ c₀ (arithmeticAction δ v)
      rw [smul_smul, ← e]
      exact ez.trans (congrArg (· • totalDegreeEqAeval θ c₀ (arithmeticAction δ v)) (congrFun e c₀))) cbImpl (op.inter_closure ⟨sigInProof, hx⟩)
    have e' : θ v = θ v c₀ • _ := e
    have v0 : θ v c₀ ≠ 0 := fun z => b.model.ne v (kX v.2.1) (by rw [e', z, zero_smul])
    exact ⟨v, ⟨v.2.2, v0⟩, funext fun c => by rw [totalDegreeEqAeval, congrFun e' c]; exact mul_div_cancel_left₀ _ v0⟩
  · rintro c₀ _ ⟨z, ⟨hz, z0⟩, rfl⟩
    obtain ⟨x, hx, x0, e⟩ := totalDegreeIffEval c₀ z hz z0
    obtain ⟨o', em⟩ := (dimInProof_3 D U y o).1 x hx
    obtain ⟨r, Φ, tendstoGtAtTop, p0, mem, differentiableOnGtEval, inj⟩ := isUnitComap D M κ θ 𝒯 m0 maxLeMaxRightMap b U x o'
    rw [matrixIdentity_28 hx.2] at mem
    rw [← p0] at e x0
    rw [← em]
    obtain ⟨r', le, p, nz, d, i⟩ := metricPos (g := fun w => θ (Φ w)) tendstoGtAtTop
      (differentiableOn_pi.2 fun c => differentiableOnGtEval _ (b.differentiableAtGtTop c).1) x0 (inj 1 one_ne_zero)
    exact ⟨_, r', p, e.symm, d, i, fun w h =>
      ⟨Φ w, ⟨xInclusion _ _ (mem w (Metric.ball_subset_ball le h)), nz w h⟩, rfl⟩⟩
end TorCondition

end PureShimura
