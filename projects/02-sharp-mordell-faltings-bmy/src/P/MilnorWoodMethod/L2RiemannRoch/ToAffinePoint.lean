import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace hcardHcomp

variable {n : ℕ}

def natDegreeNeEval (a ξ : Space (n + 1)) : ℂ := ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)

def toAffinePoint_6 : Space (n + 1) := Pi.single 0 1

lemma addEqBox (a ξ : Space (n + 1)) (t : ℂ) : natDegreeNeEval a (ξ + t • toAffinePoint_6) = natDegreeNeEval a ξ + t := by
  simp [natDegreeNeEval, toAffinePoint_6, Fin.succ_ne_zero]
  ring

lemma spaceEqNorm (t : ℂ) : ‖t • (toAffinePoint_6 : Space (n + 1))‖ = ‖t‖ := by
  rw [norm_smul, toAffinePoint_6, Pi.norm_single, norm_one, mul_one]

lemma differentiableInProof_26 (a : Space (n + 1)) : Differentiable ℂ (natDegreeNeEval a) := by
  unfold natDegreeNeEval
  fun_prop

lemma continuousInProof_81 (a : Space (n + 1)) : Continuous (natDegreeNeEval a) := (differentiableInProof_26 a).continuous

lemma xMemAlgebraicIndependent (a : Space (n + 1)) {O : Set (Space (n + 1))} (hO : IsOpen O) {ξ : Space (n + 1)}
    (hξ : ξ ∈ O) : ξ ∈ closure {η ∈ O | natDegreeNeEval a η ≠ 0} := by
  have ht : Tendsto (fun t : ℂ => ξ + t • (toAffinePoint_6 : Space (n + 1))) (𝓝[≠] 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℂ => ξ + t • (toAffinePoint_6 : Space (n + 1))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ξ + t • toAffinePoint_6 ∈ O := ht.eventually (hO.mem_nhds hξ)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ -natDegreeNeEval a ξ := by
    by_cases h : natDegreeNeEval a ξ = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · exact (eventually_ne_nhds (by intro h'; apply h; linear_combination h')).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨h1, ?_⟩
  rw [addEqBox]
  intro h
  exact h2 (by linear_combination h)

lemma valueEqZero_1170 (a : Space (n + 1)) {O : Set (Space (n + 1))} (hO : IsOpen O)
    {G : Space (n + 1) → ℂ} (hG : ContinuousOn G O) (h0 : ∀ η ∈ O, natDegreeNeEval a η ≠ 0 → G η = 0)
    {ξ : Space (n + 1)} (hξ : ξ ∈ O) : G ξ = 0 := by
  have hc : ContinuousWithinAt G {η ∈ O | natDegreeNeEval a η ≠ 0} ξ := (hG ξ hξ).mono (sep_subset _ _)
  have hm := hc.mem_closure_image (xMemAlgebraicIndependent a hO hξ)
  have hsub : G '' {η ∈ O | natDegreeNeEval a η ≠ 0} ⊆ {0} := by
    rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
    exact h0 η h1 h2
  simpa using closure_mono hsub hm

lemma supportBound_4 (a : Space (n + 1)) {ξ : Space (n + 1)} (hl : natDegreeNeEval a ξ = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝 ξ, ‖natDegreeNeEval a z‖ < ρ / 4 ∧ dist z ξ < ρ / 4 := by
  have ht := (continuousInProof_81 a).tendsto ξ
  rw [hl] at ht
  have h1 : ∀ᶠ z in 𝓝 ξ, ‖natDegreeNeEval a z‖ < ρ / 4 := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  exact h1.and (Metric.ball_mem_nhds ξ (by positivity))

lemma coneInProof_12 (a z ξ : Space (n + 1)) {ρ : ℝ} (hNormStrictBound : ‖natDegreeNeEval a z‖ < ρ / 4) (hDistStrictBound : dist z ξ < ρ / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ / 2)) : z + (t - natDegreeNeEval a z) • toAffinePoint_6 ∈ ball ξ ρ := by
  rw [mem_ball, dist_eq_norm] at *
  rw [sub_zero] at ht
  calc ‖z + (t - natDegreeNeEval a z) • toAffinePoint_6 - ξ‖ = ‖(z - ξ) + (t - natDegreeNeEval a z) • toAffinePoint_6‖ := by congr 1; abel
    _ ≤ ‖z - ξ‖ + ‖t - natDegreeNeEval a z‖ := by rw [← spaceEqNorm (n := n)]; exact norm_add_le          _ _
    _ ≤ ‖z - ξ‖ + (‖t‖ + ‖natDegreeNeEval a z‖) := by gcongr; exact norm_sub_le _ _
    _ < ρ / 4 + (ρ / 2 + ρ / 4) := by gcongr
    _ = ρ := by ring

lemma addEqT_2 (a z : Space (n + 1)) (t : ℂ) : natDegreeNeEval a (z + (t - natDegreeNeEval a z) • toAffinePoint_6) = t := by
  rw [addEqBox]; ring

lemma differentiableGtSpace (a z : Space (n + 1)) :
    Differentiable ℂ (fun t : ℂ => z + (t - natDegreeNeEval a z) • (toAffinePoint_6 : Space (n + 1))) := by
  fun_prop

lemma finitePlaceLeLog (a : Space (n + 1)) {O : Set (Space (n + 1))} (hO : IsOpen O)
    {h : Space (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, natDegreeNeEval a η = 0 → h η = 0)
    {ξ : Space (n + 1)} (hξ : ξ ∈ O) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ ball ξ r ∩ {η ∈ O | natDegreeNeEval a η ≠ 0}, ‖h z / natDegreeNeEval a z‖ ≤ M := by
  have hc : ContinuousAt h ξ := hd.continuousOn.continuousAt (hO.mem_nhds hξ)
  by_cases hl : natDegreeNeEval a ξ = 0
  · obtain ⟨R, hR, hAintInProof⟩ := Metric.isOpen_iff.mp hO ξ hξ
    obtain ⟨R', hR', hBmaxInProof⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    set ρ := min R R' with hMaxSqrtEqMax
    have hρ : 0 < ρ := lt_min hR hR'
    have hball : ∀ w ∈ ball ξ ρ, w ∈ O ∧ ‖h w‖ ≤ 1 := by
      intro w hw
      refine ⟨hAintInProof (ball_subset_ball (min_le_left _ _) hw), ?_⟩
      have := hBmaxInProof (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
      rw [dist_eq_norm, hz ξ hξ hl, sub_zero] at this
      exact this.le
    obtain ⟨r, hr, depGt_2⟩ := Metric.eventually_nhds_iff_ball.mp (supportBound_4 a hl hρ)
    refine ⟨r, hr, 1 / (ρ / 2), fun z hz' => ?_⟩
    obtain ⟨hNormStrictBound, hDistStrictBound⟩ := depGt_2 z hz'.1
    set φ : ℂ → ℂ := fun t => h (z + (t - natDegreeNeEval a z) • toAffinePoint_6) with hφ
    have hmem := fun t (ht : t ∈ ball (0 : ℂ) (ρ / 2)) => coneInProof_12 a z ξ hNormStrictBound hDistStrictBound ht
    have hHasDerivAtEqDifferentiableAt : DifferentiableOn ℂ φ (ball 0 (ρ / 2)) :=
      (hd.mono (fun w hw => (hball w hw).1)).comp (differentiableGtSpace a z).differentiableOn hmem
    have hConstantCoeffEqZero : φ 0 = 0 := by
      apply hz _ (hball _ (hmem 0 (mem_ball_self (by positivity)))).1
      exact addEqT_2 a z 0
    have hmaps : MapsTo φ (ball 0 (ρ / 2)) (closedBall (φ 0) 1) := by
      intro t ht
      rw [mem_closedBall, hConstantCoeffEqZero, dist_zero_right]
      exact (hball _ (hmem t ht)).2
    have hinImpl : natDegreeNeEval a z ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.norm_dslope_le_div_of_mapsTo_ball hHasDerivAtEqDifferentiableAt hmaps hinImpl
    rw [dslope_of_ne _ hz'.2.2, slope_def_module, hConstantCoeffEqZero, sub_zero, sub_zero] at key
    have expInProof_152 : φ (natDegreeNeEval a z) = h z := by simp [hφ]
    rw [expInProof_152, smul_eq_mul, inv_mul_eq_div] at key
    exact key
  · have hq : ContinuousAt (fun η => h η / natDegreeNeEval a η) ξ := hc.div (continuousInProof_81 a).continuousAt hl
    have logHeightLeFinrank : ∀ᶠ z in 𝓝 ξ, ‖h z / natDegreeNeEval a z‖ < ‖h ξ / natDegreeNeEval a ξ‖ + 1 :=
      hq.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, depGt_2⟩ := Metric.eventually_nhds_iff_ball.mp logHeightLeFinrank
    exact ⟨r, hr, _, fun z hz' => (depGt_2 z hz'.1).le⟩

lemma differentiableOnEqMul_9 (hrem : SpaceIsOpenCondition_6) (a : Space (n + 1)) {O : Set (Space (n + 1))} (hO : IsOpen O)
    {h : Space (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, natDegreeNeEval a η = 0 → h η = 0) :
    ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = natDegreeNeEval a η * G η := by
  have hDLtQ : DifferentiableOn ℂ (fun η => h η / natDegreeNeEval a η) {η ∈ O | natDegreeNeEval a η ≠ 0} := by
    have : DifferentiableOn ℂ (fun η => h η * (natDegreeNeEval a η)⁻¹) {η ∈ O | natDegreeNeEval a η ≠ 0} :=
      (hd.mono (sep_subset _ _)).mul
        ((differentiableInProof_26 a).differentiableOn.inv (fun η hη => hη.2))
    simpa only [div_eq_mul_inv] using this
  obtain ⟨G, hG, logSc⟩ := hrem (n + 1) O (natDegreeNeEval a) (fun η => h η / natDegreeNeEval a η) hO
    (differentiableInProof_26 a).differentiableOn (fun ξ hξ => xMemAlgebraicIndependent a hO hξ) hDLtQ (by
      intro ξ hξ
      obtain ⟨r, hr, M, hM⟩ := finitePlaceLeLog a hO hd hz hξ
      refine ⟨r, hr, ?_⟩
      calc ∫⁻ z in ball ξ r ∩ {η ∈ O | natDegreeNeEval a η ≠ 0}, ‖h z / natDegreeNeEval a z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ r ∩ {η ∈ O | natDegreeNeEval a η ≠ 0}, ENNReal.ofReal M ^ 2 := by
            apply setLIntegral_mono measurable_const
            intro z hz'
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM z hz')
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp)
              (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top))
  refine ⟨G, hG, fun η hη => ?_⟩
  have := valueEqZero_1170 a hO (G := fun η => h η - natDegreeNeEval a η * G η)
    (hd.continuousOn.sub ((continuousInProof_81 a).continuousOn.mul hG.continuousOn))
    (fun η hη hl => by
      show h η - natDegreeNeEval a η * G η = 0
      rw [logSc ⟨hη, hl⟩]
      field_simp
      ring) hη
  exact sub_eq_zero.mp this

lemma secIdentity (a : Space (n + 1)) {O : Set (Space (n + 1))} (hO : IsOpen O)
    {h : Space (n + 1) → ℂ}
    (hdivImpl : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = natDegreeNeEval a η ^ u * G η)
    {ξ : Space (n + 1)} (hξ : ξ ∈ O) (hl : natDegreeNeEval a ξ = 0) : ∀ᶠ η in 𝓝 ξ, h η = 0 := by
  obtain ⟨R, hR, hAintInProof⟩ := Metric.isOpen_iff.mp hO ξ hξ
  have hd : DifferentiableOn ℂ h O := by
    obtain ⟨G, hG, logSc⟩ := hdivImpl 0
    exact hG.congr (fun η hη => by simpa using logSc η hη)
  filter_upwards [supportBound_4 a hl hR] with z ⟨hNormStrictBound, hDistStrictBound⟩
  set φ : ℂ → ℂ := fun t => h (z + (t - natDegreeNeEval a z) • toAffinePoint_6) with hφ
  have hmem := fun t (ht : t ∈ ball (0 : ℂ) (R / 2)) => hAintInProof (coneInProof_12 a z ξ hNormStrictBound hDistStrictBound ht)
  have hφa : AnalyticOnNhd ℂ φ (ball 0 (R / 2)) :=
    (hd.comp (differentiableGtSpace a z).differentiableOn hmem).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by positivity)
  have htop : analyticOrderAt φ 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr (fun u => ?_)
    rw [natCast_le_analyticOrderAt (hφa 0 h0)]
    obtain ⟨G, hG, logSc⟩ := hdivImpl u
    refine ⟨fun t => G (z + (t - natDegreeNeEval a z) • toAffinePoint_6),
      (hG.comp (differentiableGtSpace a z).differentiableOn hmem).analyticOnNhd isOpen_ball 0 h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [hφ, sub_zero, smul_eq_mul]
    rw [logSc _ (hmem t ht), addEqT_2]
  rw [analyticOrderAt_eq_top] at htop
  have hzeroImpl := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (R / 2)).isPreconnected h0 htop
  have hinImpl : natDegreeNeEval a z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]; linarith
  have := hzeroImpl hinImpl
  simpa [hφ] using this

lemma mvPolynomialIdentity_23 {m : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (F : Fin (n + 1) → MvPolynomial (Fin m) ℂ)
    (η : Space m) : MvPolynomial.eval η (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval η (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma mvPolynomialIdentity_10 {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1))
    (hslImpl : (U.slice a).Δ ≠ 0) : ∃ ξ : Space (n + 1), natDegreeNeEval a ξ = 0 ∧ MvPolynomial.eval ξ U.Δ ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : Space n, MvPolynomial.eval η (U.slice a).Δ ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    exact hslImpl (MvPolynomial.funext (fun η => by simpa using hallImpl η))
  refine ⟨Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η, by simp [natDegreeNeEval], ?_⟩
  convert hη using 1
  simp only [SpaceMvPolynomialIsCoveringMapOnData.slice]
  rw [mvPolynomialIdentity_23]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end hcardHcomp

theorem hcardHcomp : ModelConditionCondition_43 := by
  intro l n X _ U a f hU hf
  obtain ⟨hpc, hcard, -, hloc, t2SpaceInProof_4, -, -, hcomp⟩ := l.fderivIdentity_2 (n + 1) X U hU
  have hform : ∀ x, U.natDegreeIdentity a x = hcardHcomp.natDegreeNeEval a (U.p x) := fun x => rfl
  have hsh : ∀ x ∈ U.Ω, ∃ O σ, U.IsOpenDifferentiableOnCondition O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x hx
    obtain ⟨O, σ, hs, h1, h2, -⟩ := (t2SpaceInProof_4 f).1 hf x hx
    exact ⟨O, σ, hs, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨O, σ, hs, h1, h2⟩ := hsh x hx
    have := hcardHcomp.valueEqZero_1170 a hs.1 (G := f ∘ σ) (hf O σ hs).continuousOn
      (fun η hη hl => by
        have h3 := hz (σ η) (hs.2.2 η hη).1
        rw [hform, (hs.2.2 η hη).2] at h3
        exact (mul_eq_zero.mp h3).resolve_left hl) h1
    simpa [h2] using this
  · intro hslImpl
    have hLogGt : ∀ O σ, U.IsOpenDifferentiableOnCondition O σ →
        ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, f (σ η) = hcardHcomp.natDegreeNeEval a η * G η := by
      intro O σ hs
      refine hcardHcomp.differentiableOnEqMul_9 l.sliceInProof_3 a hs.1 (hf O σ hs) (fun η hη hl => ?_)
      refine hslImpl _ ⟨(hs.2.2 η hη).1, ?_⟩
      rw [(hs.2.2 η hη).2]
      exact sub_eq_zero.mp hl
    set S' : Set X := {y | y ∈ U.Ω ∧ U.natDegreeIdentity a y ≠ 0} with hS'
    have hSO : S' ⊆ U.Ω := fun y hy => hy.1
    let g : X → ℂ := fun x => limUnder (𝓝[S'] x) (fun y => f y / U.natDegreeIdentity a y)
    have hg : ∀ O σ, U.IsOpenDifferentiableOnCondition O σ → ∀ G, DifferentiableOn ℂ G O →
        (∀ η ∈ O, f (σ η) = hcardHcomp.natDegreeNeEval a η * G η) → ∀ ξ ∈ O, g (σ ξ) = G ξ := by
      intro O σ hs G hG logSc ξ hξ
      have hx := hs.2.2 ξ hξ
      have : (𝓝[S'] (σ ξ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have hclImpl := hcardHcomp.xMemAlgebraicIndependent a hs.1 hξ
        have hc : ContinuousWithinAt σ {η ∈ O | hcardHcomp.natDegreeNeEval a η ≠ 0} ξ :=
          (hs.2.1 ξ hξ).mono (sep_subset _ _)
        refine closure_mono ?_ (hc.mem_closure_image hclImpl)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hs.2.2 η h1).1, by rw [hform, (hs.2.2 η h1).2]; exact h2⟩
      apply Filter.Tendsto.limUnder_eq
      have hptImpl : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
        have := hpc (σ ξ) hx.1
        rw [ContinuousWithinAt, hx.2] at this
        exact this
      have evalRingHomInProof_6 : Tendsto (G ∘ U.p) (𝓝[U.Ω] (σ ξ)) (𝓝 (G ξ)) :=
        ((hG.continuousOn.continuousAt (hs.1.mem_nhds hξ)).tendsto).comp hptImpl
      refine (evalRingHomInProof_6.mono_left (nhdsWithin_mono _ hSO)).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), σ (U.p y) = y := hloc O σ hs ξ hξ
      have h2 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), U.p y ∈ O := hptImpl (hs.1.mem_nhds hξ)
      filter_upwards [nhdsWithin_mono _ hSO h1, nhdsWithin_mono _ hSO h2, self_mem_nhdsWithin]
        with y hy1 hy2 hy3Impl
      have e := logSc _ hy2
      rw [hy1] at e
      have hNeInProof : U.natDegreeIdentity a y ≠ 0 := hy3Impl.2
      rw [Function.comp_apply, eq_div_iff hNeInProof, e, hform]
      ring
    refine ⟨g, fun O σ hs => ?_, fun x hx => ?_⟩
    · obtain ⟨G, hG, logSc⟩ := hLogGt O σ hs
      exact hG.congr (fun ξ hξ => hg O σ hs G hG logSc ξ hξ)
    · obtain ⟨O, σ, hs, h1, h2⟩ := hsh x hx
      obtain ⟨G, hG, logSc⟩ := hLogGt O σ hs
      have e1 := logSc _ h1
      have e2 := hg O σ hs G hG logSc _ h1
      rw [h2] at e1 e2
      rw [e1, e2, hform]
  · intro hslImpl hdivImpl x0 hx0
    by_contra hNeInProof
    set V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1) := ⟨connectedComponentIn U.Ω x0, U.p, U.Δ⟩ with hVdef
    have hV : V.IsConnectedCondition := hcomp x0 hx0
    obtain ⟨-, hCardEqBy_93, -, -, -, -, hFderivIdentity_25, -⟩ := l.fderivIdentity_2 (n + 1) X V hV.1
    have hVsub : V.Ω ⊆ U.Ω := connectedComponentIn_subset _ _
    have hMemConnectedComponentInIdentity : x0 ∈ V.Ω := mem_connectedComponentIn hx0
    obtain ⟨ξ, hLogHeightEqBy_15, hHcardHcomp⟩ := hcardHcomp.mvPolynomialIdentity_10 U a hslImpl
    have hdegImpl : V.asIdealEqP ≠ 0 := by
      rw [← hCardEqBy_93 (U.p x0) (hU.2.1 x0 hx0)]
      exact ((Set.ncard_pos (hV.1.2.2.2 _)).mpr ⟨x0, hMemConnectedComponentInIdentity, Set.mem_singleton _⟩).ne'
    obtain ⟨y, hyV, hyp⟩ : (V.detLogIff ξ).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hCardEqBy_93 ξ hHcardHcomp]; exact hdegImpl)
    have hyp' : U.p y = ξ := hyp
    obtain ⟨O, σ, hs, h1, h2⟩ := hsh y (hVsub hyV)
    rw [hyp'] at h1 h2
    have hDifferentiableOn : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧
        ∀ η ∈ O, (f ∘ σ) η = hcardHcomp.natDegreeNeEval a η ^ u * G η := by
      intro u
      obtain ⟨g, hg, hgeImpl⟩ := hdivImpl u
      refine ⟨g ∘ σ, hg O σ hs, fun η hη => ?_⟩
      have := hgeImpl _ (hs.2.2 η hη).1
      rw [hform, (hs.2.2 η hη).2] at this
      exact this
    have hzeroImpl := hcardHcomp.secIdentity a hs.1 hDifferentiableOn h1 hLogHeightEqBy_15
    obtain ⟨r, hr, depGt_2⟩ := Metric.eventually_nhds_iff_ball.mp (hzeroImpl.and (hs.1.mem_nhds h1))
    have hTIdentity : σ '' ball ξ r ⊆ V.Ω := by
      have hpre : IsPreconnected (σ '' ball ξ r) :=
        (convex_ball ξ r).isPreconnected.image σ (hs.2.1.mono (fun η hη => (depGt_2 η hη).2))
      have hsubU : σ '' ball ξ r ⊆ U.Ω := by
        rintro _ ⟨η, hη, rfl⟩
        exact (hs.2.2 η (depGt_2 η hη).2).1
      have := hpre.subset_connectedComponentIn ⟨ξ, mem_ball_self hr, h2⟩ hsubU
      rwa [← connectedComponentIn_eq hyV] at this
    have hvol : 0 < volume (V.p '' {x ∈ V.Ω | f x = 0}) := by
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ hr) (measure_mono ?_)
      intro η hη
      exact ⟨σ η, ⟨hTIdentity ⟨η, hη, rfl⟩, (depGt_2 η hη).1⟩, (hs.2.2 η (depGt_2 η hη).2).2⟩
    have hHsIdentity : V.OpensDifferentiableAtToMulData f := fun O' σ' hs' => hf O' σ'
      ⟨hs'.1, hs'.2.1, fun η hη => ⟨hVsub (hs'.2.2 η hη).1, (hs'.2.2 η hη).2⟩⟩
    exact hvol.ne' (hFderivIdentity_25 isPreconnected_connectedComponentIn f hHsIdentity ⟨x0, hMemConnectedComponentInIdentity, hNeInProof⟩).2

end Arithmetic.MilnorWood.CountImpl
