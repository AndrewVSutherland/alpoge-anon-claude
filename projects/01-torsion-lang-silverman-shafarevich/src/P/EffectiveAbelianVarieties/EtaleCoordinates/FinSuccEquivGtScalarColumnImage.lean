import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.EtaleCoordinates.MatrixFrameCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.AnalyticOnNhdGtSum

namespace TotalDegreeMatrixCondition.DiffNegOneZsmulTheory

open AllData Matrix Complex Filter Topology Polynomial
open submoduleInProof_12 (SubmoduleCondition_40)
variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A] [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem invNeZeroSmulSmul_2 {x y : ι → ℂ} (h : SubmoduleCondition_40 x y) : SubmoduleCondition_40 y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem mulNeZeroSmulSmul_3 {x y z : ι → ℂ} (h : SubmoduleCondition_40 x y) (k : SubmoduleCondition_40 y z) : SubmoduleCondition_40 x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem smulSmulSmulApplyEq_2 {x y : ι → ℂ} (h : SubmoduleCondition_40 x y) (i : ι) : (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem analyticAtDistinct_2 (h : RankMatrixCondition π f) (z₀ : ν → ℂ) : ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have afImpl : AnalyticAt ℂ f z₀ :=
    ThetaCharacteristics.K.analyticOnNhdInProof isOpen_univ h.diff.differentiableOn z₀ trivial
  have algebraicIndependentElim : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 afImpl i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (algebraicIndependentElim.inv hi).smul afImpl
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [algebraicIndependentElim.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (algebraicIndependentElim.differentiableAt.hasFDerivAt.fun_smul ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.imm z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have reprInProof : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have matrixIdentityToLieHom : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have algebraMapInProof : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := reprInProof.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, algebraMapInProof.localInverse matrixIdentityToLieHom n0 ∘ L, hi, ?_, ?_⟩
  · have := (algebraMapInProof.to_localInverse matrixIdentityToLieHom n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (algebraMapInProof.hasStrictFDerivAt' matrixIdentityToLieHom n0).eventually_left_inverse
    subst hch
    exact this

theorem RankMatrixCondition.finSuccEquivGtScalarColumnImage (h : RankMatrixCondition π f) : MatrixFrameCondition π := by
  obtain ⟨i, G, -, -, e⟩ := analyticAtDistinct_2 h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [smulSmulSmulApplyEq_2 ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end TotalDegreeMatrixCondition.DiffNegOneZsmulTheory
