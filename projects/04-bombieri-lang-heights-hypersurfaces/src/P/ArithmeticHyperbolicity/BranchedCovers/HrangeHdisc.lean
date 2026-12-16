import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableAtGtEval
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SeminormedAddCommGroupNormLeInsert

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity UniformlyEncardCondition PolynomialMvPolynomialCondition derivationInProof_2 subalgebraMetric polynomialMvPolynomial_8)

variable {n : ℕ}

private theorem idealIdentity_16 (Z : UniformlyEncardCondition n) (mvPolynomialInProof_1018 : Space n) :
    {p : Space n × ℂ | p.1 = mvPolynomialInProof_1018 ∧ derivationInProof_2 Z.eqn p = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((Z.monic.map (MvPolynomial.eval mvPolynomialInProof_1018)).ne_zero)).image
    fun s => (mvPolynomialInProof_1018, s)).subset ?_
  rintro ⟨ξ, s⟩ ⟨rfl, hs⟩
  refine ⟨s, ?_, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, derivationInProof_2] using hs

private theorem isLocalHomeomorphInProof {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {g : E → X}
    (hg : Continuous g) (h : ∀ x : E, ∃ B : Set X, IsOpen B ∧ g x ∈ B ∧ ∃ σ : X → E, ContinuousOn σ B ∧
      (∀ y ∈ B, g (σ y) = y) ∧ ∀ᶠ x' in 𝓝 x, σ (g x') = x') : IsLocalHomeomorph g := by
  refine IsLocalHomeomorph.mk g fun x => ?_
  obtain ⟨B, hB, hxB, σ, cardInProof_127, finiteIndexInProof_21, logHeightLeFinrank⟩ := h x
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 logHeightLeFinrank
  let e : OpenPartialHomeomorph E X :=
    { toFun := g
      invFun := σ
      source := V ∩ g ⁻¹' B
      target := B ∩ σ ⁻¹' V
      map_source' := fun x' hx' => ⟨hx'.2, by
        show σ (g x') ∈ V
        rw [show σ (g x') = x' from hVsub hx'.1]; exact hx'.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g (σ y) ∈ B
        rw [finiteIndexInProof_21 y hy.1]; exact hy.1⟩
      left_inv' := fun x' hx' => hVsub hx'.1
      right_inv' := fun y hy => finiteIndexInProof_21 y hy.1
      open_source := hV.inter (hB.preimage hg)
      open_target := cardInProof_127.isOpen_inter_preimage hB hV
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := cardInProof_127.mono inter_subset_left }
  exact ⟨e, ⟨hxV, hxB⟩, fun _ _ => rfl⟩

private theorem isCoveringMapOnGtSeparable (hS : PolynomialMvPolynomialCondition) (Z : UniformlyEncardCondition n) :
    IsCoveringMapOn (fun q : Z.pts => q.1.1) {ξ | MvPolynomial.eval ξ Z.metricStrictBound ≠ 0} := by
  set S : Set (Space n) := {ξ | MvPolynomial.eval ξ Z.metricStrictBound ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval Z.metricStrictBound) continuous_const
  have hcont : Continuous (derivationInProof_2 Z.eqn) := (Hyperbolic.DifferentiableSndSeminormedAddCommTheory.evalGt_5 Z.eqn).continuous
  refine IsCoveringMapOn.of_isCoveringMap_subtype hSo (fun q => q.2.2) ?_
  set g : Z.pts → S := fun q => ⟨q.1.1, q.2.2⟩
  have hgcImpl : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap g := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hgcImpl, fun K hK => ?_⟩).isClosedMap
    have hK' : IsCompact (Subtype.val '' K : Set (Space n)) := hK.image continuous_subtype_val
    obtain ⟨addSubgroupInProof_2, KillKillData, hCr, oneLeExpExp⟩ := Hyperbolic.DifferentiableSndSeminormedAddCommTheory.evalEqNorm Z.eqn Z.monic
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK'.isBounded
    have himage : Subtype.val '' (g ⁻¹' K) = {p : Space n × ℂ | p.1 ∈ Subtype.val '' K ∧ derivationInProof_2 Z.eqn p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨g q, hq, rfl⟩, q.2.1⟩
      · rintro ⟨⟨y, hy, hyp⟩, hp⟩
        have hmem : p ∈ Z.pts := ⟨hp, by rw [← hyp]; exact y.2⟩
        refine ⟨⟨p, hmem⟩, ?_, rfl⟩
        have : g ⟨p, hmem⟩ = y := Subtype.ext hyp.symm
        show g ⟨p, hmem⟩ ∈ K
        rw [this]; exact hy
    rw [Subtype.isCompact_iff, himage]
    refine Metric.isCompact_of_isClosed_isBounded
      ((hK'.isClosed.preimage continuous_fst).inter (isClosed_eq hcont continuous_const)) ?_
    refine (hK'.isBounded.prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := addSubgroupInProof_2 * (1 + M) ^ KillKillData))).subset ?_
    rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (oneLeExpExp p.1 p.2 hp2).trans ?_
    have := hM p.1 hp1
    gcongr
  have hfin : ∀ y ∈ (univ : Set S), (g ⁻¹' {y}).Finite := by
    intro y _
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (idealIdentity_16 Z y.1).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨congrArg Subtype.val hq, q.2.1⟩
  have hloc : IsLocalHomeomorph g := by
    classical
    refine isLocalHomeomorphInProof hgcImpl fun q => ?_
    obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
    obtain ⟨-, -, t, circleMapInProof_4, cardLeOfAddLeRight, -⟩ := ha q.1 q.2
    set r := Z.completionIdentity a q.1.1
    have hContDiffEqContDiffId : 0 ≤ detIdentity q.1.1 := Finset.sum_nonneg fun _ _ => by positivity
    have hr0 : 0 < r := pow_pos (div_pos (norm_pos_iff.2 q.2.2) (pow_pos (by linarith) _)) _
    have huniq := (hS n 0 0 Z Fin.elim0).2.1 q.1 q.2 _ t circleMapInProof_4 (mem_ball_self hr0) cardLeOfAddLeRight
    let σ : S → Z.pts := fun y => if h : y.1 ∈ ball q.1.1 r then ⟨(y.1, t y.1), circleMapInProof_4.2.2 y.1 h⟩ else q
    refine ⟨Subtype.val ⁻¹' ball q.1.1 r, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr0, σ,
      ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Subtype.val ⁻¹' ball q.1.1 r).domRestrict σ =
          fun y => ⟨(y.1.1, t y.1.1), circleMapInProof_4.2.2 y.1.1 y.2⟩ := by
        funext y
        have hy : dist y.1.1 q.1.1 < r := y.2
        simp [σ, Set.domRestrict, hy]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        (circleMapInProof_4.2.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)).subtype_mk _
    · intro y hy
      apply Subtype.ext
      have hy' : dist y.1 q.1.1 < r := hy
      simp [σ, g, hy']
    · rw [nhdsWithin_eq_map_subtype_coe q.2, Filter.eventually_map] at huniq
      filter_upwards [huniq, (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        (show q.1.1 ∈ ball q.1.1 r from mem_ball_self hr0)] with q' h1 h2
      apply Subtype.ext
      simp only [σ, g, show q'.1.1 ∈ ball q.1.1 r from h2, dite_true]
      exact Prod.ext rfl h1
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfin ?_)
  simpa using hloc.isLocalHomeomorphOn

private theorem differentiableOnInProof_11 (hS : PolynomialMvPolynomialCondition) (Z : UniformlyEncardCondition n) {O : Set (Space n)} {τ : Space n → ℂ}
    (hO : IsOpen O) (hτ : ContinuousOn τ O) (hmem : ∀ ζ ∈ O, (ζ, τ ζ) ∈ Z.pts) : DifferentiableOn ℂ τ O := by
  intro isOfFinOrderInProof_8 isPrimitiveRoot_16
  obtain ⟨-, hloc, logHeightLeFinrank⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a, ha⟩ := logHeightLeFinrank.exists
  obtain ⟨-, -, t', ht', hMulNeZeroDistinct_3, -⟩ := ha (isOfFinOrderInProof_8, τ isOfFinOrderInProof_8) (hmem isOfFinOrderInProof_8 isPrimitiveRoot_16)
  have hContDiffEqContDiffId : 0 ≤ detIdentity isOfFinOrderInProof_8 := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 0 < Z.completionIdentity a isOfFinOrderInProof_8 :=
    pow_pos (div_pos (norm_pos_iff.2 (hmem isOfFinOrderInProof_8 isPrimitiveRoot_16).2) (pow_pos (by linarith) _)) _
  have hLogGt := hloc (isOfFinOrderInProof_8, τ isOfFinOrderInProof_8) (hmem isOfFinOrderInProof_8 isPrimitiveRoot_16) _ t' ht' (mem_ball_self hr) hMulNeZeroDistinct_3
  have htend : Tendsto (fun ζ => (ζ, τ ζ)) (𝓝 isOfFinOrderInProof_8) (𝓝[Z.pts] (isOfFinOrderInProof_8, τ isOfFinOrderInProof_8)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_id.prodMk (hτ.continuousAt (hO.mem_nhds isPrimitiveRoot_16)),
      Filter.mem_of_superset (hO.mem_nhds isPrimitiveRoot_16) fun ζ hζ => hmem ζ hζ⟩
  have heq : τ =ᶠ[𝓝 isOfFinOrderInProof_8] t' := (htend.eventually hLogGt).mono fun _ h => h.symm
  have hd : DifferentiableAt ℂ t' isOfFinOrderInProof_8 :=
    (ht'.2.1 isOfFinOrderInProof_8 (mem_ball_self hr)).differentiableAt (ball_mem_nhds _ hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem normLeDetIdentity_19 (x : Space n) (i : Fin n) : ‖x i‖ ≤ 1 + detIdentity x := by
  have h : ‖x i‖ ^ 2 ≤ detIdentity x := by
    unfold detIdentity
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i)]

private theorem normLeDetIdentity_3 (x : Space n) : ‖x‖ ≤ 1 + detIdentity x :=
  (pi_norm_le_iff_of_nonneg (by unfold detIdentity; positivity)).2 fun i => normLeDetIdentity_19 x i

private theorem mvPolynomialLeSupport_9 (D : MvPolynomial (Fin n) ℂ) (x : Space n) :
    ‖MvPolynomial.eval x D‖ ≤ (∑ d ∈ D.support, ‖D.coeff d‖) * (1 + detIdentity x) ^ D.totalDegree := by
  have hm : 1 ≤ 1 + detIdentity x := by unfold detIdentity; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + detIdentity x) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (normLeDetIdentity_19 x i) _
    _ = (1 + detIdentity x) ^ (d.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + detIdentity x) ^ D.totalDegree := pow_le_pow_right₀ hm (MvPolynomial.le_totalDegree hd)

private theorem ptsEqDerivation (Z : UniformlyEncardCondition n) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) :
    ∃ (a : ℕ) (C : ℝ), ∀ p ∈ Z.pts, ∀ v : ℂ, MvPolynomial.eval p.1 Z.metricStrictBound ^ e * v = derivationInProof_2 S p →
      ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ^ a * ‖v‖ ≤ C * (1 + detIdentity p.1) ^ (a * (Z.metricStrictBound.totalDegree + 1)) := by
  obtain ⟨C₁, k, hC₁⟩ := Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_5.DifferentiableAtApplyFunSumTheory.evalLeNatDegree S
  obtain ⟨C₂, D₂, hC₂, oneLeExpExp⟩ := Hyperbolic.DifferentiableSndSeminormedAddCommTheory.evalEqNorm Z.eqn Z.monic
  set c := ∑ d ∈ Z.metricStrictBound.support, ‖Z.metricStrictBound.coeff d‖
  set T := Z.metricStrictBound.totalDegree
  set N := k + k * D₂
  set B := max C₁ 0 * (1 + C₂) ^ k * 2 ^ N
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨e + N, c ^ N * B, fun p hp v hvImpl => ?_⟩
  set x := p.1
  set m := 1 + detIdentity x
  have hm : 1 ≤ m := by
    simp only [m, detIdentity]; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  have hL1Impl : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL : 1 + ‖x‖ ≤ 2 * m := by linarith [normLeDetIdentity_3 x]
  have hs : ‖p.2‖ ≤ C₂ * (1 + ‖x‖) ^ D₂ := oneLeExpExp x p.2 hp.1
  have hs' : 1 + ‖p.2‖ ≤ (1 + C₂) * (1 + ‖x‖) ^ D₂ := by
    have : 1 ≤ (1 + ‖x‖) ^ D₂ := one_le_pow₀ hL1Impl
    nlinarith
  have hSp : ‖derivationInProof_2 S p‖ ≤ B * m ^ N := by
    have h1 : ‖derivationInProof_2 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * (1 + ‖p.2‖) ^ k :=
      (hC₁ x p.2).trans (by gcongr; exact le_max_left _ _)
    calc ‖derivationInProof_2 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * ((1 + C₂) * (1 + ‖x‖) ^ D₂) ^ k := by
          refine h1.trans ?_
          gcongr
      _ = max C₁ 0 * (1 + C₂) ^ k * (1 + ‖x‖) ^ N := by
          simp only [N, mul_pow, ← pow_mul, pow_add, mul_comm D₂ k]; ring_nf
      _ ≤ max C₁ 0 * (1 + C₂) ^ k * (2 * m) ^ N := by gcongr
      _ = B * m ^ N := by simp only [B]; ring_nf
  have hB : 0 ≤ B := by positivity
  have hΔ : ‖MvPolynomial.eval x Z.metricStrictBound‖ ≤ c * m ^ T := mvPolynomialLeSupport_9 Z.metricStrictBound x
  have hv' : ‖MvPolynomial.eval x Z.metricStrictBound‖ ^ e * ‖v‖ = ‖derivationInProof_2 S p‖ := by
    rw [← norm_pow, ← norm_mul, hvImpl]
  calc ‖MvPolynomial.eval x Z.metricStrictBound‖ ^ (e + N) * ‖v‖
        = ‖MvPolynomial.eval x Z.metricStrictBound‖ ^ N * (‖MvPolynomial.eval x Z.metricStrictBound‖ ^ e * ‖v‖) := by ring_nf
    _ ≤ (c * m ^ T) ^ N * (B * m ^ N) := by
        rw [hv']
        gcongr
    _ = c ^ N * B * m ^ (T * N + N) := by ring_nf
    _ ≤ c ^ N * B * m ^ ((e + N) * (T + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by nlinarith)) (by positivity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem algebraMapInProof_2 {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  simp only [MvPolynomialAevalCondition.val, hx, hy, R.mul_mem hx hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private theorem valuationEqUnder {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) {x : K} (hx : x ∈ R) (m : ℕ) :
    φ.val (x ^ m) = φ.val x ^ m := by
  induction m with
  | zero =>
    simp only [MvPolynomialAevalCondition.val, pow_zero, R.one_mem, ↓reduceDIte]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ m ih => rw [pow_succ, algebraMapInProof_2 φ (R.pow_mem hx m) hx, ih, pow_succ]

theorem hrangeHdisc : SubalgebraConditionCondition_15 := by
  intro hS hP k K _ _ _ _ n ξ t Δ Z hZImpl
  obtain ⟨hembImpl, hrange, -, hvalImpl, aevalEqEvalEval⟩ := hP k K n ξ t Δ Z hZImpl
  have hdisc : Z.metricStrictBound = MvPolynomial.map (algebraMap k ℂ) Δ := hZImpl.1
  have hpts : ∀ φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ), (φ.inlIdentity ξ, φ.val t) ∈ Z.pts := fun φ => hrange ▸ ⟨φ, rfl⟩
  have hAevalEqInr : MvPolynomial.aeval ξ Δ ∈ subalgebraInProof_43 ξ t Δ := by
    simpa [subalgebraMetric] using (hvalImpl (Polynomial.C Δ)).1
  have hD : ∀ φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (φ.inlIdentity ξ) Z.metricStrictBound := by
    intro φ
    have := (hvalImpl (Polynomial.C Δ)).2 φ
    simpa [subalgebraMetric, polynomialMvPolynomial_8, derivationInProof_2, hdisc] using this
  let H : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) ≃ₜ Z.pts := hembImpl.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show MvPolynomial.map (algebraMap k ℂ) Δ ≠ 0
    rw [← hdisc]
    exact Z.powNeZero_2
  · intro φ _
    show MvPolynomial.eval (φ.inlIdentity ξ) (MvPolynomial.map (algebraMap k ℂ) Δ) ≠ 0
    rw [← hdisc]
    exact (hpts φ).2
  · have h := (isCoveringMapOnGtSeparable hS Z).comp_homeomorph ((Homeomorph.Set.univ _).trans H)
    rw [hdisc] at h
    exact h
  · intro mvPolynomialInProof_1018
    refine Set.Finite.of_finite_image (f := fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => (φ.inlIdentity ξ, φ.val t)) ?_
      (hembImpl.injective.injOn)
    refine (idealIdentity_16 Z mvPolynomialInProof_1018).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    exact ⟨hφ, (hpts φ).1⟩
  · obtain ⟨p, hp⟩ := (hS n 0 0 Z Fin.elim0).1
    rw [← hrange] at hp
    obtain ⟨φ, -⟩ := hp
    exact ⟨φ⟩
  · intro s hs
    obtain ⟨m, S, hS'⟩ := (aevalEqEvalEval s hs).exists
    have arithmeticCondition_167 : ∀ φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ),
        MvPolynomial.eval (φ.inlIdentity ξ) Z.metricStrictBound ^ m * φ.val s = derivationInProof_2 (polynomialMvPolynomial_8 S) (φ.inlIdentity ξ, φ.val t) := by
      intro φ
      rw [← (hvalImpl S).2 φ, hS', algebraMapInProof_2 φ (Subalgebra.pow_mem _ hAevalEqInr m) hs, valuationEqUnder φ hAevalEqInr, hD]
    refine ⟨?_, ?_⟩
    · intro O σ hσ
      obtain ⟨hO, cardInProof_127, hValuationLeOneIffIdentity⟩ := hσ
      have periodPair : ∀ ζ ∈ O, (σ ζ).inlIdentity ξ = ζ := fun ζ hζ => (hValuationLeOneIffIdentity ζ hζ).2
      have hcont : Continuous fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => φ.val t :=
        continuous_snd.comp hembImpl.continuous
      have hτ : DifferentiableOn ℂ (fun ζ => (σ ζ).val t) O := by
        refine differentiableOnInProof_11 hS Z hO (hcont.comp_continuousOn cardInProof_127) fun ζ hζ => ?_
        simpa [periodPair ζ hζ] using hpts (σ ζ)
      intro ζ hζ
      have hMvPolynomialDistinct_14 : MvPolynomial.eval ζ Z.metricStrictBound ≠ 0 := by simpa [periodPair ζ hζ] using (hpts (σ ζ)).2
      have h1 : DifferentiableAt ℂ (fun ζ' => derivationInProof_2 (polynomialMvPolynomial_8 S) (ζ', (σ ζ').val t)) ζ :=
        Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_5.DifferentiableAtApplyFunSumTheory.differentiableAtGtEval (polynomialMvPolynomial_8 S)
          ((hτ ζ hζ).differentiableAt (hO.mem_nhds hζ))
      have h2 : DifferentiableAt ℂ (fun ζ' => MvPolynomial.eval ζ' Z.metricStrictBound ^ m) ζ :=
        (Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_5.DifferentiableAtApplyFunSumTheory.differentiableGtMvPolynomial Z.metricStrictBound ζ).pow m
      have hNeInProof : (fun ζ' => MvPolynomial.eval ζ' Z.metricStrictBound ^ m) ζ ≠ 0 := pow_ne_zero m hMvPolynomialDistinct_14
      have hf : DifferentiableAt ℂ (fun ζ' => derivationInProof_2 (polynomialMvPolynomial_8 S) (ζ', (σ ζ').val t) *
          (MvPolynomial.eval ζ' Z.metricStrictBound ^ m)⁻¹) ζ := h1.mul (h2.inv hNeInProof)
      refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hO.mem_nhds hζ] with ζ' hζ'
      have h := arithmeticCondition_167 (σ ζ')
      rw [periodPair ζ' hζ'] at h
      have hValueNeZero_15 : MvPolynomial.eval ζ' Z.metricStrictBound ≠ 0 := by simpa [periodPair ζ' hζ'] using (hpts (σ ζ')).2
      simp only [Function.comp_apply]
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero m hValueNeZero_15), mul_comm, h]
    · obtain ⟨a, C, hC⟩ := ptsEqDerivation Z (polynomialMvPolynomial_8 S) m
      refine ⟨a, C, fun φ _ => ?_⟩
      have := hC _ (hpts φ) (φ.val s) (arithmeticCondition_167 φ)
      rw [hdisc] at this
      exact this

end Arithmetic.MilnorWood.CoversAndRothBounds
