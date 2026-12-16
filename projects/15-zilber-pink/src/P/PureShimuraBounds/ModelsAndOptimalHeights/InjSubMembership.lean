import P.PureShimuraBounds.ModelsAndOptimalHeights.MvPolynomialEvalCondition
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory.ContinuousAtSndContinuousAtFstTheory
open PureShimura SepSmulRightInjectiveTheory Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms.P (valuationSubringValuation arithmeticActionMembership)

theorem injSubMembership (cn : AutomorphicForms.BasisAevalIdentityCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (li : NeIffEvalMvPolynomialTheory.BaseConditionAnalyticOnNhdCondition) : SubmonoidEndAnalyticOnNhdCondition := by
  rintro D M k r θ 𝒯 M0 M3Impl b wt j N m u Γ o j0Impl ⟨⟨mu, sh⟩, inj, le, -, tr⟩ boundedDegreePolynomial c
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have la : ∀ {γ}, γ ∈ D.subMembership M → ArithmeticActionCondition_2 D.L D.y₀ γ := fun g => (((lv D M).1 _).1 g).1
  have nz : ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ (k * (l + 1)) ≠ 0 := fun γ g y hy => pow_ne_zero _ (valuationSubringValuation cn (la g) hy).1
  have hA : ∀ p i, ∃ a : Fin m → ℂ, ∀ y ∈ D.X, ∀ q, a ⬝ᵥ u y q = θ y p ^ l * θ y i := fun p i => by
    have f : D.subringInProof_4 M (k * (l + 1)) fun y => θ y p ^ l * θ y i := (wt.2 _ _).2 ⟨MvPolynomial.X p ^ l * MvPolynomial.X i, by
      simpa using ((MvPolynomial.isHomogeneous_X ℂ p).pow l).mul (MvPolynomial.isHomogeneous_X ℂ i), fun y _ => by simp⟩
    obtain ⟨a, h⟩ := boundedDegreePolynomial.2.2 _ f.1 fun γ g => f.2 γ (le g)
    refine ⟨a, fun y hy q => ?_⟩
    obtain ⟨γ, g, e⟩ := tr q
    have z : a ⬝ᵥ u (arithmeticAction γ y) o = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ (k * (l + 1)) * (θ y p ^ l * θ y i) :=
      (h _ (arithmeticActionMembership (la g) hy)).symm.trans (f.2 γ g y hy)
    rw [e y hy, dotProduct_smul, smul_eq_mul] at z
    exact mul_left_cancel₀ (nz γ g y hy) z
  choose B hB using hA
  obtain ⟨T, hT⟩ : ∃ T : Fin r → ((Fin m → ℂ) →L[ℂ] (Fin r → ℂ)), ∀ p, ∀ y ∈ D.X, ∀ q (s : ℂ), T p (s • u y q) = (s * θ y p ^ l) • θ y :=
    ⟨fun p => LinearMap.toContinuousLinearMap (Matrix.of (B p)).mulVecLin, fun p y hy q s => funext fun i => by
      show B p i ⬝ᵥ (s • u y q) = s * θ y p ^ l * θ y i
      rw [dotProduct_smul, hB p i y hy q, smul_eq_mul, mul_assoc]⟩
  have pa : ∀ p, ∀ y ∈ D.X, ∀ z, IdealIndRenameBindData (u y o) z → T p z p ≠ 0 → IdealIndRenameBindData (θ y) (T p z) := by
    rintro p y hy _ ⟨s, -, rfl⟩ n
    rw [hT p y hy] at n ⊢
    exact ⟨s * θ y p ^ l, fun e => n (mul_eq_zero_of_left e (θ y p)), rfl⟩
  have bs : ∀ p, ∀ x ∈ D.X, θ x p ≠ 0 → ∀ z, IdealIndRenameBindData (u x o) z →
      T p z p ≠ 0 ∧ ∀ q, q ≠ o → θ x p ^ (l + 1) • z ≠ T p z p • u x q := by
    rintro p x hx n _ ⟨s, s0, rfl⟩
    have e : T p (s • u x o) p = θ x p ^ (l + 1) * s := by rw [hT p x hx, Pi.smul_apply, smul_eq_mul]; ring
    have n' := mul_ne_zero (pow_ne_zero (l + 1) n) s0
    rw [e, smul_smul]
    exact ⟨n', fun q h g => h (inj x hx (smul_right_injective _ n' g)).symm⟩
  have co : ∀ p, ∀ x ∈ D.X, ∀ y ∈ D.X, ∀ z, IdealIndRenameBindData (u y o) z → T p z p ≠ 0 → IdealIndRenameBindData (θ x) (T p z) →
      (∀ q, q ≠ o → θ x p ^ (l + 1) • z ≠ T p z p • u x q) → ∃ β ∈ D.subMembership M, y = arithmeticAction β x ∧ SubgroupEquivSubmoduleCondition D (k * (l + 1)) u β o o := by
    rintro p x hx y hy z h n ⟨t, t0, e⟩ d
    obtain ⟨t', t1, e'⟩ := pa p y hy z h n
    obtain ⟨β, g, rfl⟩ := (b.sep x hx y hy).1 ⟨t'⁻¹ * t, mul_ne_zero (inv_ne_zero t1) t0, by rw [mul_smul, ← e, e', inv_smul_smul₀ t1]⟩
    obtain ⟨σ, hσ⟩ := sh β g
    obtain ⟨s, -, rfl⟩ := h
    have zMod_11 : σ o = o := by_contra fun q => d _ q (by
      rw [hσ o x hx, smul_smul s, hT p x hx, Pi.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)
    exact ⟨β, g, rfl, by have := hσ o; rwa [zMod_11] at this⟩
  have analyticAtGtPolynomial : ∀ q, AnalyticOnNhd ℂ (fun v => u (c.pt v) q) c.Ω := fun q v hvImpl =>
    analyticAt_pi_iff.2 fun a => ((finsuppAntidiagIffDegree D c).choose_spec.2.2.2 _).1 (mu q a).1 v hvImpl
  obtain ⟨hSubalgebraEqAevalIdentity, hCastGtIdentity_2, -⟩ := li D M _ θ 𝒯 M0 M3Impl b c
  have q := c.bij.1
  refine ⟨analyticAtGtPolynomial o, fun v hvImpl z₀ h₀ => ?_, fun v hvImpl v' hv' h => ?_⟩
  · obtain ⟨p, n⟩ := Function.ne_iff.1 (b.model.ne _ (q v hvImpl).1)
    obtain ⟨n₀, d₀⟩ := bs p _ (q v hvImpl).1 n z₀ h₀
    have p₀ := pa p _ (q v hvImpl).1 z₀ h₀ n₀
    obtain ⟨Ψ, a, h2, h3⟩ := hCastGtIdentity_2 v hvImpl _ p₀
    have e : Ψ (T p z₀) = v := h3.self_of_nhds p₀
    have a' : AnalyticAt ℂ (fun z => Ψ (T p z)) z₀ := a.comp ((T p).analyticAt z₀)
    have addBound_2 : ContinuousAt (fun z => T p z p) z₀ := ((continuous_apply p).comp (T p).continuous).continuousAt
    have fderivEqAdd : Tendsto (fun z => Ψ (T p z)) (𝓝 z₀) (𝓝 v) := a'.continuousAt.tendsto.mono_right (congrArg 𝓝 e).le
    refine ⟨_, a', ?_, ?_⟩
    · have d : ∀ᶠ z in 𝓝 z₀, ∀ q', q' ≠ o → θ (c.pt (Ψ (T p z))) p ^ (l + 1) • z ≠ T p z p • u (c.pt (Ψ (T p z))) q' :=
        eventually_all.2 fun q' => eventually_all.2 fun h => by
          have f1 : Tendsto (fun z => θ (c.pt (Ψ (T p z))) p ^ (l + 1) • z) (𝓝 z₀) (𝓝 (θ (c.pt v) p ^ (l + 1) • z₀)) :=
            ((tendsto_pi_nhds.1 ((hSubalgebraEqAevalIdentity v hvImpl).continuousAt.tendsto.comp fderivEqAdd) p).pow _).smul tendsto_id
          have f2 : Tendsto (fun z => T p z p • u (c.pt (Ψ (T p z))) q') (𝓝 z₀) (𝓝 (T p z₀ p • u (c.pt v) q')) :=
            addBound_2.tendsto.smul ((analyticAtGtPolynomial q' v hvImpl).continuousAt.tendsto.comp fderivEqAdd)
          exact ((f1.sub f2).eventually_ne (sub_ne_zero.2 (d₀ q' h))).mono fun _ => sub_ne_zero.1
      filter_upwards [d, addBound_2.eventually_ne n₀, (T p).continuous.continuousAt.eventually h2, fderivEqAdd.eventually (c.op.1.eventually_mem hvImpl)]
        with z totalDegreeEqElim n' hz idealMvPolynomial ⟨w, hw, h⟩
      obtain ⟨β, g, e, mv⟩ := co p _ (q _ idealMvPolynomial).1 _ (q w hw).1 z h n' (hz ⟨w, hw, pa p _ (q w hw).1 z h n'⟩) totalDegreeEqElim
      obtain ⟨s, s0, e'⟩ := h
      exact ⟨_, mul_ne_zero s0 (nz β g _ (q _ idealMvPolynomial).1), e'.trans ((congrArg (s • u · o) e).trans
        ((congrArg (s • ·) (mv _ (q _ idealMvPolynomial).1)).trans (smul_smul _ _ _)))⟩
    have t2 : Tendsto (fun z : (Fin c.N → ℂ) × (Fin m → ℂ) => (z.1, T p z.2)) (𝓝 (v, z₀)) (𝓝 (v, T p z₀)) :=
      (continuous_fst.prodMk ((T p).continuous.comp continuous_snd)).tendsto (v, z₀)
    filter_upwards [t2.eventually h3, (continuousAt_fst (p := (v, z₀))).eventually (c.op.1.eventually_mem hvImpl),
      (continuousAt_snd (p := (v, z₀))).eventually (addBound_2.eventually_ne n₀)] with z h idealMvPolynomial n' s using h (pa p _ (q _ idealMvPolynomial).1 _ s n')
  obtain ⟨p, n⟩ := Function.ne_iff.1 (b.model.ne _ (q v hvImpl).1)
  obtain ⟨n₀, d₀⟩ := bs p _ (q v hvImpl).1 n _ h
  obtain ⟨β, g, e, mv⟩ := co p _ (q v hvImpl).1 _ (q v' hv').1 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n₀ (pa p _ (q v hvImpl).1 _ h n₀) d₀
  refine ⟨_, c.differentiableAtGtTop β (la g), (congrArg c.cd e).symm.trans (q v' hv').2, fun w m' => ?_⟩
  have n' := c.bij.2 _ (arithmeticActionMembership (la g) (q w m').1)
  exact ⟨n'.1, _, nz β g _ (q w m').1, (congrArg (u · o) n'.2.1).trans (mv _ (q w m').1)⟩
end PureShimuraBounds.RelIndexSepTheory.ContinuousAtSndContinuousAtFstTheory
