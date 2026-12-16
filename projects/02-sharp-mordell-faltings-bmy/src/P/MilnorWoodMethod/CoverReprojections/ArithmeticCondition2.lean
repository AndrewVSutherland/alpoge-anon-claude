import P.MilnorWoodMethod.CoverReprojections.DimKerProjInjOnPreimageMemNhdsData
import P.MilnorWoodMethod.CoverReprojections.ArithmeticCondition
import P.MilnorWoodMethod.CoverReprojections.IntegralBound

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace Arithmetic.MilnorWood.FormsL2Norm.OrderLaurentSeriesTheory
open PointedCurveAlgebra
open Hyperbolic (Space)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type}

private theorem evalIdentity_386 {V : SpaceMvPolynomialIsCoveringMapOnData Y 1} {x : Y → A →ₐ[ℂ] ℂ} {ψ : A}
    (hp : ∀ z ∈ V.Ω, V.p z 0 = x z ψ) (hi : InjOn x V.Ω) (hc : (x '' V.Ω)ᶜ.Finite) (a : A) (D : ℂ[X]) :
    ballDetIdentity ψ a D = V.eNNRealLeMetric fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2 := by
  have e : ballDetIdentity ψ a D = ∫⁻ ξ : Space 1, ∑' w : pts ψ (ξ 0), ‖w.1 a / D.eval (ξ 0)‖ₑ ^ 2 :=
    ((volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      fun T => ∑' w : pts ψ T, ‖w.1 a / D.eval T‖ₑ ^ 2).symm
  rw [e]
  refine lintegral_congr_ae ?_
  have hN : volume ((fun w _ => w ψ : (A →ₐ[ℂ] ℂ) → Space 1) '' (x '' V.Ω)ᶜ) = 0 := (hc.image _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  have hb : BijOn x (V.detLogIff ξ) (pts ψ (ξ 0)) := by
    refine ⟨fun z hz => (hp z hz.1).symm.trans (congrFun hz.2 0), hi.mono inter_subset_left, fun w hw => ?_⟩
    have hw' : (fun _ => w ψ) = ξ := funext fun i => by rw [Subsingleton.elim i 0]; exact hw
    obtain ⟨z, hz, rfl⟩ : w ∈ x '' V.Ω := by_contra fun h => hξ ⟨w, h, hw'⟩
    exact ⟨z, ⟨hz, funext fun i => by rw [Subsingleton.elim i 0, hp z hz]; exact hw⟩, rfl⟩
  rw [← (hb.equiv x).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [show x z ψ = ξ 0 from hb.mapsTo z.2]
  rfl

private theorem fderivEqDeriv_2 {F : Space 1 → ℂ} {t : ℂ} (hF : DifferentiableAt ℂ F fun _ => t) :
    (fderiv ℂ (fun ξ (_ : Fin 1) => F ξ) fun _ => t).det = deriv (fun s => F fun _ => s) t := by
  have h₁ : HasFDerivAt (fun ξ (_ : Fin 1) => F ξ) (ContinuousLinearMap.pi fun _ => fderiv ℂ F fun _ => t) fun _ => t :=
    hasFDerivAt_pi.2 fun _ => hF.hasFDerivAt
  have h₂ : HasDerivAt (fun s => F fun _ => s) (fderiv ℂ F (fun _ => t) fun _ => 1) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun _ => hasDerivAt_id t)
  rw [h₁.fderiv, h₂.deriv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_unique,
    LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
  congr 1
  ext i
  simp [Subsingleton.elim i default]

variable [TopologicalSpace Y] {U : SpaceMvPolynomialIsCoveringMapOnData Y 1} {x : Y → A →ₐ[ℂ] ℂ} {φ : A}

private theorem isEvenlyCoveredToIsEvenlyCovered : U.ChartMvPolynomialChartAtSourceData id 1 :=
  ⟨fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, trivial, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun z _ => encard_singleton z⟩

private theorem DimKerProjInjOnPreimageMemNhdsData.pEqZero (H : DimKerProjInjOnPreimageMemNhdsData φ U x) {ψ : A} (hψ : ψ.1.order < 0) :
    U.Indep (fun (_ : Fin 1) z => x z ψ) fun _ => 1 := by
  intro Q hQ
  have ev : ∀ t : ℂ, (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]).eval t = MvPolynomial.eval (fun _ => t) Q := fun t => by
    rw [← coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hq : (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]) ≠ 0 := fun h => hQ <| MvPolynomial.funext fun ξ => by
    rw [show ξ = fun _ => ξ 0 from funext fun i => by rw [Subsingleton.elim i 0], ← ev, h, eval_zero, map_zero]
  obtain ⟨z, hz, h⟩ := H.exists_ne_zero _ (aevalNeZero_40 hψ hq)
  exact ⟨z, hz, one_ne_zero, by simpa only [div_one, ← ev, ← aevalEqEval_5] using h⟩

def ArithmeticCondition_596 (U : SpaceMvPolynomialIsCoveringMapOnData Y 1) (σ : Y → Space 1 → Y) : Prop :=
  ∀ z ∈ U.Ω, ∃ O, U.IsOpenDifferentiableOnCondition O (σ z) ∧ U.p z ∈ O ∧ σ z (U.p z) = z

theorem DimKerProjInjOnPreimageMemNhdsData.derivIdentity (L : ModelCondition) (H : DimKerProjInjOnPreimageMemNhdsData φ U x) {σ : Y → Space 1 → Y} (hσ : ArithmeticCondition_596 U σ)
    {ψ : A} (hψ : ψ.1.order < 0) (a : A) {D : ℂ[X]} (hD : D ≠ 0) : ballDetIdentity ψ a D =
      U.eNNRealLeMetric fun z => ‖deriv (fun s => x (σ z fun _ => s) ψ) (U.p z 0) * (x z a / D.eval (x z ψ))‖ₑ ^ 2 := by
  have hU := H.dimKer
  obtain ⟨V, J, hV, hp⟩ := (L.sliceInProof_4 1 Y U _ hU (H.detIdentityZeroLeOne (aeval ψ D))
    (H.exists_ne_zero _ (aevalNeZero_40 hψ hD))).2 _ _ (fun _ => H.detIdentityZeroLeOne ψ) (BranchedCoverAnalysis.cGt_2 1)
      (H.pEqZero hψ)
  simp only [div_one, aevalEqEval_5] at hp
  have hVU : V.Ω ⊆ U.Ω := BranchedCoverAnalysis.sepSubsetSubset hV
  have hc : ∀ y : A, ContinuousOn (fun z => x z y) V.Ω := fun y =>
    ((L.fderivIdentity_2 1 Y U hU.1).2.2.2.2.2.1 _ (H.detIdentityZeroLeOne y).1).mono hVU
  have hfin : (x '' V.Ω)ᶜ.Finite := by
    obtain ⟨-, ⟨z₀, hz₀⟩, ⟨h, hh, mvPowerSeriesPderiv, -⟩, -⟩ := hV
    refine (H.cofinite.union ((H.derivWeierstrassPIdentity h hh ⟨z₀, mvPowerSeriesPderiv.subset hz₀⟩).image x)).subset fun w hw => ?_
    by_cases hw' : w ∈ x '' U.Ω
    · obtain ⟨z, hz, rfl⟩ := hw'
      exact Or.inr ⟨z, ⟨hz, by_contra fun h0 => hw ⟨z, mvPowerSeriesPderiv.superset ⟨hz, h0⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl hw'
  have hg : ContinuousOn (fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2) V.Ω := (ENNReal.continuous_pow 2).comp_continuousOn
    ((hc a).div (D.continuous.comp_continuousOn (hc ψ)) fun z hz => (hp z hz).1).enorm
  rw [evalIdentity_386 (fun z hz => (hp z hz).2.2 0) (H.injOn.mono hVU) hfin]
  refine (((L.change 1 Y U V J hU hV).2.2.2 Y id 1 isEvenlyCoveredToIsEvenlyCovered).2.2.2.1 _ hg).trans ?_
  refine BranchedCoverAnalysis.lintegralCongrAeFilterUpwardsEq (U := U) (BranchedCoverAnalysis.volumeEqZero_2 L.fderivIdentity_2 hU hV) fun z hz => ?_
  have hzV : z ∈ V.Ω := by_contra fun h => hz.2 ⟨hz.1, h⟩
  obtain ⟨O, hO, hzO, subringInProof_506⟩ := hσ z hz.1
  have hJImpl := hV.2.2.2.2.2.2 O (σ z) hO _ hzO (subringInProof_506.symm ▸ hzV)
  have logHeightLeFinrank : V.p ∘ σ z =ᶠ[𝓝 (U.p z)] fun ξ _ => x (σ z ξ) ψ := by
    have := BranchedCoverAnalysis.tendstoInProof_2 hO hzO
    rw [subringInProof_506] at this
    filter_upwards [this (BranchedCoverAnalysis.arithmeticMem_3 L.fderivIdentity_2 hU.1 hV hzV)] with ξ hξ
    exact funext (hp _ hξ).2.2
  have hd := ((H.detIdentityZeroLeOne ψ).1 O _ hO).differentiableAt (hO.1.mem_nhds hzO)
  have hpz : U.p z = fun _ => U.p z 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [logHeightLeFinrank.fderiv_eq, subringInProof_506] at hJImpl
  rw [hpz] at hJImpl hd
  simp only [id, ← hJImpl, enorm_mul, mul_pow]
  rw [fderivEqDeriv_2 (F := fun ξ => x (σ z ξ) ψ) hd]

end Arithmetic.MilnorWood.FormsL2Norm.OrderLaurentSeriesTheory
