import P.ArithmeticHyperbolicity.HyperbolicCones.Regular
import P.ArithmeticHyperbolicity.HyperbolicCones.MvPolynomialIdentity
import P.ArithmeticHyperbolicity.HyperbolicCones.EqnConditionIffEqn

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic.ImageMemToOpenPartialHomeomorphTheory_2

variable {N n : ℕ}

theorem spaceEqCons (C : Cone N n) {y : Space N} (V : Fin n → Space N)
    (hV : C.OrthonormalCondition y (Fin.cons y V)) : ∃ χ : Space n → Space N, AnalyticAt ℂ χ 0 ∧
      spaceInProof χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.OrthonormalCondition (χ t) (spaceInProof χ t) := by
  classical
  obtain ⟨hy, hTendstoIdentity, hFilterIdentity⟩ := hV
  obtain ⟨μ, hμ, hloc⟩ := RankMatrixHcolsTheory.zMemPts C hy
  let g : Fin C.naturalInProof_8 → Space N := fun a => evalLeUniv (C.eqn (μ a)) y
  let F : Space N → Space C.naturalInProof_8 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  choose L hL hAddLeL using fun a => EvalContinuousLinearMapHasStrictTheory.evalGt_7 (C.eqn (μ a)) y
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.pi L) y := hasStrictFDerivAt_pi.2 hL
  obtain ⟨U₀, hU₀⟩ := (Matrix.of g).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (RankMatrixHcolsTheory.surjectiveMatrix g hμ))
  let U : Space C.naturalInProof_8 →L[ℂ] Space N := LinearMap.toContinuousLinearMap U₀
  have hLU : ∀ w, ContinuousLinearMap.pi L (U w) = w := by
    intro w
    funext a
    have h := congr_fun (LinearMap.congr_fun hU₀ w) a
    simpa [hAddLeL, Matrix.mulVec, U, g] using h
  let A : Space n →L[ℂ] Space N := ∑ j, (ContinuousLinearMap.proj j).smulRight (V j)
  have hA : ∀ t, A t = ∑ j, t j • V j := fun t => by simp [A]
  have locInProof_63 : ∀ t, ContinuousLinearMap.pi L (A t) = 0 := by
    intro t
    funext a
    have hT : ∀ j, evalLeUniv (C.eqn (μ a)) y ⬝ᵥ V j = 0 := fun j => by
      simpa using hTendstoIdentity j.succ (μ a)
    simp [hA, map_sum, map_smul, hAddLeL, hT]
  let Φ' : Space n × Space C.naturalInProof_8 →L[ℂ] Space N :=
    A.comp (ContinuousLinearMap.fst ℂ _ _) + U.comp (ContinuousLinearMap.snd ℂ _ _)
  let Φ : Space n × Space C.naturalInProof_8 → Space N := fun p => y + Φ' p
  have hΦ : ∀ p, HasStrictFDerivAt Φ Φ' p := fun p => Φ'.hasStrictFDerivAt.const_add y
  have mvPowerSeriesConstantCoeff_4 : Φ 0 = y := by simp [Φ]
  let Λ : Space n × Space C.naturalInProof_8 → Space n × Space C.naturalInProof_8 := fun p => (p.1, F (Φ p))
  have hF0 : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (Φ 0) := by rw [mvPowerSeriesConstantCoeff_4]; exact hF
  have cardInProof_133 : HasStrictFDerivAt Λ ((ContinuousLinearMap.fst ℂ _ _).prod ((ContinuousLinearMap.pi L).comp Φ')) 0 :=
    hasStrictFDerivAt_fst.prodMk (hF0.comp 0 (hΦ 0))
  let e := ContinuousLinearEquiv.refl ℂ (Space n × Space C.naturalInProof_8)
  have hidImpl : (ContinuousLinearMap.fst ℂ (Space n) (Space C.naturalInProof_8)).prod ((ContinuousLinearMap.pi L).comp Φ') =
      (e : (Space n × Space C.naturalInProof_8) →L[ℂ] (Space n × Space C.naturalInProof_8)) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    simp [Φ', locInProof_63, hLU, e]
  have hΛ : HasStrictFDerivAt Λ (e : (Space n × Space C.naturalInProof_8) →L[ℂ] (Space n × Space C.naturalInProof_8)) 0 := hidImpl ▸ cardInProof_133
  have hMvPolynomialEqZero_3 : F y = 0 := funext fun a => hy.2 (μ a)
  have hValueNonneg_23 : Λ 0 = 0 := by simp [Λ, mvPowerSeriesConstantCoeff_4, hMvPolynomialEqZero_3]
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hs : (0 : Space n × Space C.naturalInProof_8) ∈ P.source := hΛ.mem_toOpenPartialHomeomorph_source
  have ht : (0 : Space n × Space C.naturalInProof_8) ∈ P.target := by
    simpa [hValueNonneg_23] using hΛ.image_mem_toOpenPartialHomeomorph_target
  have hP0 : P.symm 0 = 0 := by
    have := P.left_inv hs
    simpa [P, hValueNonneg_23] using this
  have hAnalyticAtEqBy : AnalyticAt ℂ Λ 0 := by
    refine analyticAt_fst.prod ?_
    have hFa : AnalyticAt ℂ F (Φ 0) := AnalyticAt.pi fun a => EvalContinuousLinearMapHasStrictTheory.analyticAtGtMvPolynomial _ _
    exact hFa.comp (analyticAt_const.add (Φ'.analyticAt _))
  have hsymm : AnalyticAt ℂ P.symm 0 := by
    refine P.analyticAt_symm (i := e) ht ?_ ?_
    · simpa [hP0, P] using hAnalyticAtEqBy
    · simpa [hP0, P] using hΛ.hasFDerivAt.fderiv
  let χ : Space n → Space N := fun t => Φ (P.symm (t, 0))
  have h00Impl : ((0 : Space n), (0 : Space C.naturalInProof_8)) = 0 := rfl
  have hinImpl : Tendsto (fun t : Space n => (t, (0 : Space C.naturalInProof_8))) (𝓝 0) (𝓝 0) := by
    rw [← h00Impl]
    exact (continuous_id.prodMk (continuous_const (y := (0 : Space C.naturalInProof_8)))).tendsto (0 : Space n)
  have hAnalyticAtEqAnalyticAtId_2 : AnalyticAt ℂ (fun t : Space n => (t, (0 : Space C.naturalInProof_8))) 0 := analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℂ (fun t : Space n => P.symm (t, 0)) 0 :=
    AnalyticAt.comp (g := P.symm) (f := fun t : Space n => (t, (0 : Space C.naturalInProof_8))) (x := 0) hsymm hAnalyticAtEqAnalyticAtId_2
  have hEvalSubringEqZero : AnalyticAt ℂ χ 0 := (analyticAt_const.add (Φ'.analyticAt _)).comp hψ
  have hValueEqZero_20 : χ 0 = y := by
    show Φ (P.symm ((0 : Space n), (0 : Space C.naturalInProof_8))) = y
    rw [Prod.mk_zero_zero, hP0, mvPowerSeriesConstantCoeff_4]
  have hinv : HasStrictFDerivAt P.symm (e.symm : (Space n × Space C.naturalInProof_8) →L[ℂ] (Space n × Space C.naturalInProof_8)) 0 := by
    have := hΛ.to_localInverse
    rw [hValueNonneg_23] at this
    exact this
  have hHasFDerivAtEqDifferentiableAt_2 : HasFDerivAt (fun t : Space n => P.symm (t, 0))
      ((e.symm : (Space n × Space C.naturalInProof_8) →L[ℂ] (Space n × Space C.naturalInProof_8)).comp
        (ContinuousLinearMap.inl ℂ (Space n) (Space C.naturalInProof_8))) 0 :=
    have h1 : HasFDerivAt P.symm (e.symm : (Space n × Space C.naturalInProof_8) →L[ℂ] (Space n × Space C.naturalInProof_8))
        ((ContinuousLinearMap.inl ℂ (Space n) (Space C.naturalInProof_8)) 0) := hinv.hasFDerivAt
    h1.comp (0 : Space n) (ContinuousLinearMap.inl ℂ (Space n) (Space C.naturalInProof_8)).hasFDerivAt
  have hD : HasFDerivAt χ (Φ'.comp ((e.symm : (Space n × Space C.naturalInProof_8) →L[ℂ] (Space n × Space C.naturalInProof_8)).comp
      (ContinuousLinearMap.inl ℂ (Space n) (Space C.naturalInProof_8)))) 0 :=
    (hΦ _).hasFDerivAt.comp (0 : Space n) hHasFDerivAtEqDifferentiableAt_2
  have matrixInProof_954 : spaceInProof χ 0 = Fin.cons y V := by
    unfold spaceInProof
    rw [hValueEqZero_20, hD.fderiv]
    congr 1
    funext j
    simp [Φ', e, hA, tendstoGtAtTop_3, Pi.single_apply, ite_smul]
  have hT : ∀ᶠ t in 𝓝 (0 : Space n), ((t, (0 : Space C.naturalInProof_8)) ∈ P.target) :=
    hinImpl.eventually (P.open_target.mem_nhds ht)
  have hFMemDep : ∀ᶠ t in 𝓝 (0 : Space n), F (χ t) = 0 := hT.mono fun t httImpl => by
    have := P.right_inv httImpl
    exact congrArg Prod.snd this
  have hUMembership_2 : Tendsto χ (𝓝 0) (𝓝 y) := hValueEqZero_20 ▸ hEvalSubringEqZero.continuousAt.tendsto
  have hpts : ∀ᶠ t in 𝓝 (0 : Space n), χ t ∈ C.pts :=
    ((hUMembership_2.eventually hloc).and hFMemDep).mono fun t h => h.1 fun a => congrFun h.2 a
  have hcont : ContinuousAt (fun t => spaceInProof χ t) 0 := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [spaceInProof] using hEvalSubringEqZero.continuousAt
    · simpa [spaceInProof] using hEvalSubringEqZero.fderiv.continuousAt.clm_apply continuousAt_const
  have coeFinsetProd_2 : ∀ᶠ t in 𝓝 (0 : Space n), LinearIndependent ℂ (spaceInProof χ t) := by
    have h1 := hcont.tendsto
    rw [matrixInProof_954] at h1
    exact h1.eventually hFilterIdentity.eventually
  refine ⟨χ, hEvalSubringEqZero, matrixInProof_954, ?_⟩
  filter_upwards [hpts.eventually_nhds, hEvalSubringEqZero.eventually_analyticAt, coeFinsetProd_2] with t ht addBoundCls hli
  refine ⟨ht.self_of_nhds, fun a => ?_, hli⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · intro j
    obtain ⟨d, hd⟩ := C.homogeneous j
    simp only [spaceInProof, Fin.cons_zero]
    rw [EvalContinuousLinearMapHasStrictTheory.mvPolynomialIdentity_82 hd, (ht.self_of_nhds).2 j, mul_zero]
  · intro j
    obtain ⟨naturalInProof_57, hBInProof_3, hEvalGtEqn⟩ := EvalContinuousLinearMapHasStrictTheory.evalGt_7 (C.eqn j) (χ t)
    have h1 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (naturalInProof_57.comp (fderiv ℂ χ t)) t :=
      hBInProof_3.hasFDerivAt.comp t addBoundCls.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (0 : Space n →L[ℂ] ℂ) t :=
      (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq (ht.mono fun s hs => hs.2 j)
    have h3 := congrArg (fun D : Space n →L[ℂ] ℂ => D (tendstoGtAtTop_3 i)) (h1.unique h2)
    simp only [spaceInProof, Fin.cons_succ]
    rw [← hEvalGtEqn]
    simpa using h3

end Arithmetic.Hyperbolic.ImageMemToOpenPartialHomeomorphTheory_2
