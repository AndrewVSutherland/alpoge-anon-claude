import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
import P.ShafarevichVarieties.PeriodMaps.LinesCompAdd
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace hMap_102
variable {m n N : ℕ} {J : Type}

theorem centerInvariant {p₁ : E n → E N} (Y₁ : E n → E N) {τ : E m → E n} {s : E m → ℂ} {q : E m → E N} {y : E m} (t : E m) (V : E N)
    (i : AnalyticAtFderivCondition_2 p₁ (τ y)) (analyticAtInProof_75 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p₁ (τ z)) :
    evalEqZero_12 p₁ (fun _ => (s y)⁻¹ • V - Y₁ (τ y)) (τ y) =
      evalEqZero_12 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) - fderiv ℝ τ y (-t) + -evalEqZero_12 p₁ Y₁ (τ y) := by
  have d2 := as.differentiableAt.hasFDerivAt.fun_smul
    (i.1.differentiableAt.hasFDerivAt.comp y analyticAtInProof_75.differentiableAt.hasFDerivAt)
  have d : fderiv ℂ q y t = s y • fderiv ℂ p₁ (τ y) (fderiv ℂ τ y t) + fderiv ℂ s y t • p₁ (τ y) :=
    congrArg (· t) (d2.congr_of_eventuallyEq (e.mono fun _ h => h.2)).fderiv
  have s0 := e.self_of_nhds.1
  have r : fderiv ℝ τ y (-t) = fderiv ℂ τ y (-t) :=
    congrArg (· (-t)) (analyticAtInProof_75.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [r]
  refine (xNeZeroIsHomogeneousXNotMem.degreeEqValuation i _ _).2 fun u => ?_
  have h1 := (xNeZeroIsHomogeneousXNotMem.degreeEqValuation i (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) _).1 rfl u
  have h2 := (xNeZeroIsHomogeneousXNotMem.degreeEqValuation i Y₁ _).1 rfl u
  have h3 := xNeZeroIsHomogeneousXNotMem.subringEqZero_4 (xNeZeroIsHomogeneousXNotMem.matrixPos_6 (xNeZeroIsHomogeneousXNotMem.nz i)).ne' (fderiv ℂ p₁ (τ y) u)
  generalize evalEqZero_12 p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) = a at h1 ⊢
  generalize evalEqZero_12 p₁ Y₁ (τ y) = b at h2 ⊢
  have e1 : (s y)⁻¹ • V - Y₁ (τ y) - fderiv ℂ p₁ (τ y) (a - fderiv ℂ τ y (-t) + -b) =
      ((s y)⁻¹ • (V - fderiv ℂ q y t) - fderiv ℂ p₁ (τ y) a) + ((-1 : ℂ) • (Y₁ (τ y) - fderiv ℂ p₁ (τ y) b) +
        ((s y)⁻¹ * fderiv ℂ s y t) • p₁ (τ y)) := by
    rw [d]
    simp only [map_add, map_sub, map_neg, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, neg_smul]
    abel
  change xNeZeroIsHomogeneousXNotMem.subringInProof_4 (p₁ (τ y)) (p₁ (τ y)) (fderiv ℂ p₁ (τ y) u) _ = 0 at h1 h2 ⊢
  rw [e1, map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem inlEqMvPolynomial {G ξ : J → addSubmonoidInProof N} {p Y : E n → E N} {y : E n} (i : AnalyticAtFderivCondition_2 p y) (c : p y ∈ coneImpl G)
    (sp : ∀ w, instLogDetMax G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u)
    (e : ∀ j, instLogDetMax G (p y) (Y y) j + eval (p y) (ξ j) = 0) : ConeEvalCondition_2 G ξ (p y) (Y y - fderiv ℂ p y (evalEqZero_12 p Y y)) := by
  refine ⟨c, fun j => ?_, fun w h => ?_⟩
  · have h := congrFun ((sp (fderiv ℂ p y (evalEqZero_12 p Y y))).2 ⟨0, _, by rw [zero_smul, zero_add]⟩) j
    have e := e j
    simp only [instLogDetMax, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h e ⊢
    rw [h, sub_zero, e]
  · obtain ⟨a, u, rfl⟩ := (sp w).1 h
    have h := xNeZeroIsHomogeneousXNotMem.fderivIdentity one_ne_zero c.1 (Y y - fderiv ℂ p y (evalEqZero_12 p Y y)) (fderiv ℂ p y u) 0 a
    rw [one_smul, one_smul, one_smul, zero_smul, add_zero, add_comm] at h
    exact h.trans ((xNeZeroIsHomogeneousXNotMem.degreeEqValuation i Y _).1 rfl u)

theorem differentialEqAevalAeval {k N' : ℕ} {Ψ : E N' × E k → E N} {p : E m → E N'} {y : E m} {b : E k} (a : AnalyticAt ℂ Ψ (p y, b))
    (ap : AnalyticAt ℂ p y) (Y : E N') (v : E k) (t : E m) : fderiv ℂ Ψ (p y, b) (Y - fderiv ℂ p y t, v) =
      fderiv ℂ Ψ (p y, b) (Y, v) - fderiv ℂ (fun z => Ψ (p z, b)) y t := by
  have d : HasFDerivAt (fun z => Ψ (p z, b)) _ y := HasFDerivAt.comp y (g := Ψ) (f := fun z => (p z, b))
    a.differentiableAt.hasFDerivAt (ap.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b y))
  rw [d.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  simp

end hMap_102

open hMap_102 in
theorem elimMonoMap : DepConditionSourceData → ProjectiveVarietiesAddSubmonoid → ProjectiveVarietiesCondition_47 → ProjectiveVarietiesCondition_46 := by
  intro o pa valuationLtOne_3 σ J J' _ _ p U G G' P hc G₁ g f₁ elimMono hg y unitGt Z ε X ε₁ ψ v μ ν pj patchInProof_2 mp actionInProof_13 hμ hν
  obtain ⟨w, hw⟩ := valuationLtOne_3 σ J J' p U G G' P hc G₁ g f₁ elimMono hg y unitGt Z ε X ε₁ ψ v μ ν pj patchInProof_2 mp actionInProof_13 hμ hν
  have pa := pa σ J J' p U G G' P hc G₁ g f₁ elimMono hg y unitGt
  refine ⟨((o.submoduleZMod_5.1 _ _ _ _ _ _ X ε₁ patchInProof_2).2.2 ν hν).1, w, fun z => ?_⟩
  obtain ⟨c, p₀, Y, hY⟩ : ∃ (c : EtaleCoordinates (σ.r * σ.n) Z.M), ∃ p₀ Y, Loc (G' y) (elimGt σ.d' G' y v) ε c p₀ Y z := by
    obtain ⟨p₀, hp⟩ := (pj.differentiableAtGtTop _).1 (Z.differentiableAtGtTop z) z (mem_chart_source _ z)
    exact ⟨_, p₀, hμ.2.1 _ p₀ z (Z.differentiableAtGtTop z) hp⟩
  refine ⟨c, _, hμ.2.2 c p₀ Y z hY, fun i => ?_⟩
  obtain ⟨c', p₁, Y₁, hCoeffMemExpBound_2⟩ : ∃ (c' : EtaleCoordinates σ.n X.M), ∃ p₁ Y₁, Loc (G₁ y) (elimGt σ.d G₁ y v) ε₁ c' p₁ Y₁ (ψ i z) := by
    obtain ⟨p₁, hp⟩ := (patchInProof_2.differentiableAtGtTop _).1 (X.differentiableAtGtTop (ψ i z)) _ (mem_chart_source _ _)
    exact ⟨_, p₁, hν.2.1 _ p₁ _ (X.differentiableAtGtTop _) hp⟩
  refine ⟨c', _, hν.2.2 c' p₁ Y₁ _ hCoeffMemExpBound_2, ?_⟩
  have hp := hY.2.1
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) ((P y).h β) ≠ 0 :=
    ((hc.patch y unitGt).pts ℂ (RingHom.id ℂ) (p₀ (c z)) ((o.sourceInProof_3 _ _ _ _).1.2 h0.2.1)).1
  have mvPowerSeriesConstantCoeff_5 : summableBound (ψ i) c c' (c z) = c' (ψ i z) := congrArg (fun x => c' (ψ i x)) (c.left_inv hp.1)
  have addBound_2 : Tendsto (fun y' => ψ i (c.symm y')) (𝓝 (c z)) (𝓝 (ψ i z)) :=
    (actionInProof_13 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
  have cardEqD : ContinuousAt (summableBound (ψ i) c c') (c z) := by
    rw [ContinuousAt, mvPowerSeriesConstantCoeff_5]
    exact (c'.continuousAt hCoeffMemExpBound_2.2.1.1).tendsto.comp addBound_2
  have submoduleGt_4 : ∀ᶠ y' in 𝓝 (c z), eval (p₀ y') ((P y).h β) ≠ 0 :=
    (ContinuousAt.comp (g := fun x => eval x ((P y).h β)) (MvPolynomial.continuous_eval _).continuousAt
      h0.1.1.continuousAt).eventually_ne hβ
  have e1 := addBound_2.eventually (hMap_33.idealMembership_2 hCoeffMemExpBound_2)
  have hAnalyticAtIdentity := pa _ h0.2.1 β i hβ
  have a0 : AnalyticAt ℂ (fun y' => (p₀ y', y)) (c z) := h0.1.1.prod analyticAt_const
  have aMembership : AnalyticAt ℂ (fun y' => push P g β i (p₀ y', y)) (c z) :=
    AnalyticAt.comp (g := push P g β i) (f := fun y' => (p₀ y', y)) hAnalyticAtIdentity.1 a0
  have im : AnalyticAtFderivCondition_2 p₁ (summableBound (ψ i) c c' (c z)) := by
    rw [mvPowerSeriesConstantCoeff_5]
    exact hCoeffMemExpBound_2.2.1.2.self_of_nhds.1
  obtain ⟨analyticAtInProof_75, s, as, mvPolynomialSubring⟩ := (o.hMap_61 _ _ _ p₁ _ _ _ im aMembership).1 cardEqD hAnalyticAtIdentity.2.1.1 (by
    filter_upwards [hp.2, submoduleGt_4, e1] with y' a b l
    have r := l.2.1.2.self_of_nhds.2.2.1
    rw [c'.left_inv l.2.1.1] at r
    exact (mp _ a.2.1 β _ i b a.2.2.1.symm).symm.trans r.symm)
  have matrixInProof_233 : AnalyticAt ℂ (fun y' => fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v)) (c z) :=
    (ContDiffAt.clm_apply (n := ω) (AnalyticAt.comp (g := fderiv ℂ (push P g β i)) (f := fun y' => (p₀ y', y))
      hAnalyticAtIdentity.1.fderiv a0).contDiffAt (hY.2.2.1.prod (analyticAt_const (v := v))).contDiffAt).analyticAt
  have rangeInclusionDep : AnalyticAt ℂ (fun y' => Y₁ (summableBound (ψ i) c c' y')) (c z) :=
    AnalyticAt.comp (g := Y₁) (by rw [mvPowerSeriesConstantCoeff_5]; exact hCoeffMemExpBound_2.2.2.1) analyticAtInProof_75
  have botGt : AnalyticAt ℂ (fun y' => (s y')⁻¹ • fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v) -
      Y₁ (summableBound (ψ i) c c' y')) (c z) := ((as.inv mvPolynomialSubring.self_of_nhds.1).smul matrixInProof_233).sub rangeInclusionDep
  have auImpl := (o.hMap_61 _ _ _ p₁ _ _ _ im botGt).2 analyticAtInProof_75 (by
    filter_upwards [hp.2, submoduleGt_4, e1, mvPolynomialSubring, hY.2.2.2] with y' a b l e r
    have t := ((pa _ a.2.1 β i b).2.2 v _ r).1
    rw [e.2] at t
    exact (l.2.1.2.self_of_nhds.2.2.2 _).1 (hMap_33.aevalNeElim patchInProof_2.form hν.1 e.1 l.2.2.2.self_of_nhds t))
  refine (auImpl.congr ?_).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hp.2, submoduleGt_4, e1, mvPolynomialSubring.eventually_nhds, hY.2.2.2, analyticAtInProof_75.eventually_analyticAt, as.eventually_analyticAt]
    with y' a b l e r analyticAtInProof_75 as
  have t := hw (c.symm y') i (p₀ y') _ β c' p₁ (s y') a.2.2.1.symm (inlEqMvPolynomial a.1 a.2.1 a.2.2.2 r) b l.1 l.2.1 e.self_of_nhds.2
  rw [differentialEqAevalAeval (pa _ a.2.1 β i b).1 a.1.1] at t
  refine (centerInvariant (τ := summableBound (ψ i) c c') Y₁ (evalEqZero_12 p₀ Y y') _ l.2.1.2.self_of_nhds.1 analyticAtInProof_75 as e).trans ?_
  exact congrArg (fun u => u - fderiv ℝ (summableBound (ψ i) c c') y' (-evalEqZero_12 p₀ Y y') + -evalEqZero_12 p₁ Y₁ (summableBound (ψ i) c c' y')) t.symm

end ProjectiveVarieties.Hodge
