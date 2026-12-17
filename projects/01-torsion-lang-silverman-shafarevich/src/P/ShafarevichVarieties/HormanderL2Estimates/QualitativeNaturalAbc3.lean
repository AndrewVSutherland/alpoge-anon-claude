import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.UpperSemicontinuousOnMeasurableSet

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology Arithmetic.Hyperbolic
open scoped ContDiff

namespace ProjectiveVarieties

namespace FinConsMapsToPreimageTheory
variable {n : ℕ}

theorem detIdentityNonneg_7 (v : Space n) : 0 ≤ detIdentity v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem subMembership (L : SpaceContDiffAtCondition) {l : ℝ} (hl : 1 ≤ l) (y : Space n) (q v : Space (n + 1)) : detIdentity (T n v) ≤
    (1 + detIdentity (T n q - y)) ^ 2 * fderivInProof (fun q : Space (n + 1) => l * Real.log (1 + detIdentity (T n q - y))) q v := by
  have c2 : ∀ z, ContDiffAt ℝ 2 (detIdentity : Space n → ℝ) z := fun z => (sumGt_37.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨d0, d1, d2⟩ := contDiffAtEqDeriv l (detIdentityNonneg_7 (T n q - y))
  have e := L.2.1 _ _ ((fun x => l * Real.log (1 + x)) ∘ (detIdentity : Space n → ℝ)) (fun q => T n q - y) q v (d0.comp _ (c2 _))
    (((T n).analyticAt q).fun_sub analyticAt_const)
  have f : fderiv ℂ (fun q => T n q - y) q = T n := ((T n).hasFDerivAt.sub_const y).fderiv
  have e' := L.2.2.1 _ (fun x => l * Real.log (1 + x)) detIdentity (T n q - y) (T n v) (c2 _) d0
  rw [d1, d2, (L.2.2.2 n _ _).1, (L.2.2.2 n _ _).2] at e'
  rw [f] at e
  exact (ackBound hl (detIdentityNonneg_7 _) (detIdentityNonneg_7 _) (starLeSum _ _)).trans_eq (congrArg ((1 + detIdentity (T n q - y)) ^ 2 * ·) (e.trans e').symm)

theorem logGt_4 (P : SpaceIsOpenCondition_4) {Ω : Set (Space (n + 1))} (o : IsOpen Ω) {W : Space (n + 1) → ℝ}
    (h : ∀ q ∈ Ω, ∃ U w, IsOpen U ∧ T n q ∈ U ∧ ExpCondition U w ∧ ContDiffIsLocalMaxCondition U w ∧ W =ᶠ[𝓝 q] w ∘ T n) : ExpConditionClosedBallCondition Ω W := by
  have c := (T n).continuous
  have lift : ∀ U w, ExpCondition U w → ExpCondition (T n ⁻¹' U) (w ∘ T n) := fun U w k =>
    ⟨upperSemicontinuousOnInProof k.1 c, fun q m => (k.2 _ m).imp fun b e => c.continuousAt.eventually e⟩
  have wt : ExpCondition Ω W := by
    refine ⟨upperSemicontinuousOnInProof_2 fun q m => ?_, fun q m => ?_⟩ <;> obtain ⟨U, w, sqrtInProof, mU, k, -, e⟩ := h q m
    · exact ⟨_, (sqrtInProof.preimage c).mem_nhds mU, _, (lift U w k).1, e⟩
    · exact ((lift U w k).2 q mU).imp fun b p => (p.and e).mono fun _ u => u.1.trans_eq u.2.symm
  refine (P _ Ω W o wt).1 fun q m ψ s valuationBound v => ?_
  obtain ⟨U, w, sqrtInProof, mU, k, existsSubalgebraIsAlgebraic, e⟩ := h q m
  have p' : ExpConditionClosedBallCondition (T n ⁻¹' U) (w ∘ T n) := ⟨lift U w k, fun y v H => by
    have := ((P _ U w sqrtInProof k).1 existsSubalgebraIsAlgebraic).2 (T n y) (T n v) fun ζ m => by simpa only [mem_preimage, map_add, map_smul] using H ζ m
    simpa only [Function.comp_apply, map_add, map_smul] using this⟩
  exact (P _ _ _ (sqrtInProof.preimage c) (lift U w k)).2 p' q mU ψ s (valuationBound.congr (e.mono fun x u => congrArg (· - ψ x) u)) v

theorem eNNRealLeBall (L : SpaceIsOpenCondition) {f : ℂ → ℂ} {c : ℂ} {γ e : ℝ} (hValuePos_30 : 0 < γ) (e0 : 0 ≤ e) (d : DifferentiableOn ℂ f (ball c √γ)) :
    ENNReal.ofReal (γ * ‖f c‖ ^ 2 * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (‖f s‖ ^ 2 * e) :=
  metricStrictBound (u := fun s => ‖f s‖ ^ 2) hValuePos_30 e0 (((L 1 (ball (fun _ => c) √γ) isOpen_ball).1 (fun z => f (z 0))
    (d.comp (differentiable_apply 0).differentiableOn fun _ m => (pre c (Real.sqrt_pos.2 hValuePos_30)).ge m)).2 _ _ (Real.sqrt_pos.2 hValuePos_30) subset_rfl)

theorem mvPolynomialEqAdjoin (L : SpaceContDiffAtCondition) {Ω : Set (Space (n + 1))} {G : Space (n + 1) → ℂ} {F : Space (n + 1) → ℝ} {g : Space n → ℂ} {y : Space n}
    {r l : ℝ} (hl : 1 ≤ l) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ Ω, (T n q ∈ ball y r ∧ G =ᶠ[𝓝 q] g ∘ T n ∧
      F =ᶠ[𝓝 q] fun q => (1 + n * r ^ 2) ^ 2 * detIdentity fun j => fderivInProof_2 g (T n q) (tendstoGtAtTop_3 j)) ∨
        (G =ᶠ[𝓝 q] fun _ => 0) ∧ F =ᶠ[𝓝 q] fun _ => 0) :
    ContDiffOnContinuousOnCondition Ω G F fun q => l * Real.log (1 + detIdentity (T n q - y)) := by
  refine ⟨fun q m => ?_, (contDiffGtLog l y).contDiffOn, fun q m => ?_, fun q m => ?_⟩
  · rcases h q m with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact ((hg.comp contDiffInProof_9).contDiffAt.congr_of_eventuallyEq e).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  · rcases h q m with ⟨-, -, e⟩ | ⟨-, e⟩
    · have c : Continuous fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j) := continuousGtFderiv hg tendstoGtAtTop_3
      exact ((continuous_const.mul (c.comp (T n).continuous)).continuousAt.congr e.symm).continuousWithinAt
    · exact (continuousAt_const.congr e.symm).continuousWithinAt
  have analyticAtInProof := fun v => (mul_nonneg_iff_of_pos_left (pow_pos (add_pos_of_pos_of_nonneg one_pos (detIdentityNonneg_7 _)) 2)).1
    ((detIdentityNonneg_7 _).trans (subMembership L hl y q v))
  rcases h q m with ⟨b, e, f⟩ | ⟨e, f⟩ <;> rw [f.self_of_nhds]
  · refine ⟨mul_nonneg (sq_nonneg _) (detIdentityNonneg_7 _), fun v => ⟨analyticAtInProof v, ?_⟩⟩
    have d : fderivInProof_2 G q v = fderivInProof_2 g (T n q) (T n v) := by rw [fderivInProof_2, fderivInProof_2, e.fderiv_eq, fderivIdentity_3 hg, fderivIdentity_3 hg, map_smul]
    have a : ‖fderivInProof_2 g (T n q) (T n v)‖ ^ 2 ≤ (detIdentity fun j => fderivInProof_2 g (T n q) (tendstoGtAtTop_3 j)) * detIdentity (T n v) := normLeSingle _ _
    rw [d]
    refine a.trans ((mul_le_mul_of_nonneg_left ((subMembership L hl y q v).trans (mul_le_mul_of_nonneg_right (valuationLePow b) (analyticAtInProof v))) (detIdentityNonneg_7 _)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  · refine ⟨le_rfl, fun v => ⟨analyticAtInProof v, ?_⟩⟩
    rw [fderivInProof_2, e.fderiv_eq]
    simp

end FinConsMapsToPreimageTheory
open FinConsMapsToPreimageTheory

theorem qualitativeNaturalAbc_14 : ExplicitBoundsAndL2Inputs → SpaceClosedBallCondition_3 := by
  classical
  intro z n Z
  obtain ⟨Ω, root, a, psImpl, comapInProof, h1, h2⟩ := z.existsElimMulComm n Z
  have o := psImpl.1
  have gam_2 := (T n).continuous
  replace h1 : ∀ q ∈ Ω, (T n q, root q) ∈ Z.pts ∧ ‖q 0 - root q‖ ≤ 1 := h1
  have cr : ∀ q ∈ Ω, ContinuousAt root q := fun q m => comapInProof.continuousOn.continuousAt (o.mem_nhds m)
  have statement_eq_proof_type : ∀ U t, Z.IsOpenDifferentiableOnCondition U t → ∀ q ∈ Ω, T n q ∈ U → root q = t (T n q) → ∀ᶠ q' in 𝓝 q, root q' = t (T n q') :=
    fun U t s q m u e => by
      have k := (z.openPartialHomeomorphEqTarget n 0 0 Z Fin.elim0).2.1 _ (h1 q m).1 U t s u e.symm
      have : Tendsto (fun q' => (T n q', root q')) (𝓝 q) (𝓝[Z.pts] (T n q, root q)) := tendsto_nhdsWithin_iff.2
        ⟨gam_2.continuousAt.prodMk (cr q m), eventually_of_mem (o.mem_nhds m) fun q' m' => (h1 q' m').1⟩
      exact (this.eventually k).mono fun _ => Eq.symm
  have gp : ∀ p ∈ Z.pts, 0 < Z.completionIdentity a p.1 := fun p m =>
    pow_pos (div_pos (norm_pos_iff.2 m.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (detIdentityNonneg_7 _)) _)) _
  refine ⟨a, fun U t y r sh hU => ⟨2 * (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2)), fun w l g hw hl hg => ?_⟩⟩
  have finrankEqSubmodule : ExpConditionClosedBallCondition Ω fun q => w (T n q, root q) := logGt_4 z.birationalInProof_8 o fun q m => by
    have d : Differentiable ℂ fun ξ : Space n => (Fin.cons (q 0) ξ : Space (n + 1)) :=
      Differentiable.finCons (F' := fun _ => ℂ) (differentiable_const _) differentiable_id
    have e : (Fin.cons (q 0) (T n q) : Space (n + 1)) = q := Fin.cons_self_tail q
    have s : Z.IsOpenDifferentiableOnCondition ((fun ξ : Space n => (Fin.cons (q 0) ξ : Space (n + 1))) ⁻¹' Ω) fun ξ => root (Fin.cons (q 0) ξ) :=
      ⟨o.preimage d.continuous, comapInProof.comp d.differentiableOn (mapsTo_preimage _ _), fun ξ u => by
        have := (h1 _ u).1
        rwa [consIdentity_3] at this⟩
    have u : T n q ∈ (fun ξ : Space n => (Fin.cons (q 0) ξ : Space (n + 1))) ⁻¹' Ω := mem_preimage.2 (mem_of_eq_of_mem e m)
    exact ⟨_, _, s.1, u, (hw _ _ s).1, (hw _ _ s).2,
      (statement_eq_proof_type _ _ s q m u (congrArg root e.symm)).mono fun q' p => congrArg (fun x => w (T n q', x)) p⟩
  obtain ⟨G, submonoidInProof, EvalEvalCondition⟩ : ∃ G : Space (n + 1) → ℂ, (∀ q, root q = t (T n q) → G q = g (T n q)) ∧ ∀ q, root q ≠ t (T n q) → G q = 0 :=
    ⟨fun q => if root q = t (T n q) then g (T n q) else 0, fun _ e => if_pos e, fun _ e => if_neg e⟩
  obtain ⟨F, hcoordEach, subfieldInProof_4⟩ : ∃ F : Space (n + 1) → ℝ, (∀ q, root q = t (T n q) →
      F q = (1 + n * r ^ 2) ^ 2 * detIdentity fun j => fderivInProof_2 g (T n q) (tendstoGtAtTop_3 j)) ∧ ∀ q, root q ≠ t (T n q) → F q = 0 :=
    ⟨fun q => if root q = t (T n q) then (1 + n * r ^ 2) ^ 2 * detIdentity fun j => fderivInProof_2 g (T n q) (tendstoGtAtTop_3 j) else 0,
      fun _ e => if_pos e, fun _ e => if_neg e⟩
  have off : ∀ q, T n q ∉ tsupport g → G q = 0 ∧ F q = 0 := fun q s => by
    by_cases e : root q = t (T n q)
    · have : (detIdentity fun j => fderivInProof_2 g (T n q) (tendstoGtAtTop_3 j)) = 0 := fderivEqZero_2 tendstoGtAtTop_3 s
      rw [submonoidInProof q e, hcoordEach q e, this, mul_zero]
      exact ⟨image_eq_zero_of_notMem_tsupport s, rfl⟩
    · exact ⟨EvalEvalCondition q e, subfieldInProof_4 q e⟩
  have zilberPinkConjectureEqToL := mvPolynomialEqAdjoin z.birationalInProof_4 (Ω := Ω) (G := G) (F := F) (y := y) (r := r) hl hg.1 fun q m => by
    by_cases s : T n q ∈ tsupport g
    · have b := hg.2.2 s
      have u := hU (ball_subset_closedBall b)
      by_cases e : root q = t (T n q)
      · exact Or.inl ⟨b, (statement_eq_proof_type U t sh q m u e).mono submonoidInProof, (statement_eq_proof_type U t sh q m u e).mono hcoordEach⟩
      · have c0 : ContinuousAt (fun q => t (T n q)) q :=
          (sh.2.1.continuousOn.continuousAt (sh.1.mem_nhds u)).tendsto.comp gam_2.continuousAt.tendsto
        have c : ContinuousAt (fun q => root q - t (T n q)) q := (cr q m).sub c0
        have k : ∀ᶠ q' in 𝓝 q, root q' ≠ t (T n q') := (c.eventually_ne (sub_ne_zero.2 e)).mono fun _ p => sub_ne_zero.1 p
        exact Or.inr ⟨k.mono EvalEvalCondition, k.mono subfieldInProof_4⟩
    · have k : ∀ᶠ q' in 𝓝 q, T n q' ∉ tsupport g := gam_2.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds s)
      exact Or.inr ⟨k.mono fun q' p => (off q' p).1, k.mono fun q' p => (off q' p).2⟩
  obtain ⟨H, memPowIdealOfVarsIff, evalMemMul⟩ := z.birationalInProof_14 _ Ω G F _ _ psImpl finrankEqSubmodule zilberPinkConjectureEqToL
  refine ⟨fun p => H (Fin.cons p.2 p.1), fun U' t' s' => ?_, fun U' t' s' => ?_⟩
  · exact memPowIdealOfVarsIff.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) s'.2.1 differentiableOn_id) fun ξ m =>
      (h2 _ (s'.2.2 ξ m) (t' ξ) (by simpa using gp _ (s'.2.2 ξ m))).1
  refine le_trans ?_ (evalMemMul.trans ?_)
  · refine low o (measurableGtENNReal o ((zilberPinkConjectureEqToL.1.continuousOn.sub memPowIdealOfVarsIff.continuousOn).norm.pow 2) finrankEqSubmodule.1.1 zilberPinkConjectureEqToL.2.1.continuousOn) s'.1 fun ξ m => ?_
    have b : ∀ s ∈ ball (t' ξ) √(Z.completionIdentity a ξ), (Fin.cons s ξ : Space (n + 1)) ∈ Ω ∧ root (Fin.cons s ξ) = t' ξ := fun s u =>
      h2 (ξ, t' ξ) (s'.2.2 ξ m) s ((Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_iff_norm.1 u))
    have d : DifferentiableOn ℂ (fun s => H (Fin.cons s ξ)) (ball (t' ξ) √(Z.completionIdentity a ξ)) :=
      memPowIdealOfVarsIff.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) differentiableOn_id (differentiableOn_const ξ)) fun s u => (b s u).1
    have key : ∀ c : ℂ, (t' ξ = t ξ → c = g ξ) → (t' ξ ≠ t ξ → c = 0) → ∃ (c' : ℂ) (ρ : ℝ) (u : ℂ → ENNReal),
        (∀ s ∈ ball c' ρ, (Fin.cons s ξ : Space (n + 1)) ∈ Ω ∧ u s = ENNReal.ofReal (‖G (Fin.cons s ξ) - H (Fin.cons s ξ)‖ ^ 2 *
          Real.exp (-(w (T n (Fin.cons s ξ), root (Fin.cons s ξ)) + l * Real.log (1 + detIdentity (T n (Fin.cons s ξ) - y)))))) ∧
        ENNReal.ofReal (Z.completionIdentity a ξ * ‖c - H (Fin.cons (t' ξ) ξ)‖ ^ 2 * Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + detIdentity (ξ - y))))) ≤
          ∫⁻ s in ball c' ρ, u s := fun c c1 c0 => by
      have k := eNNRealLeBall z.birationalInProof (f := fun s => c - H (Fin.cons s ξ)) (c := t' ξ) (γ := Z.completionIdentity a ξ) (gp (ξ, t' ξ) (s'.2.2 ξ m))
        (Real.exp_nonneg (-(w (ξ, t' ξ) + l * Real.log (1 + detIdentity (ξ - y))))) (d.const_sub c)
      refine ⟨_, _, _, fun s u => ⟨(b s u).1, ?_⟩, k⟩
      have g1 := submonoidInProof (Fin.cons s ξ)
      have g0Impl := EvalEvalCondition (Fin.cons s ξ)
      rw [consIdentity_3, (b s u).2] at g1 g0Impl
      have hDLeG : G (Fin.cons s ξ) = c := (em (t' ξ = t ξ)).elim (fun e => (g1 e).trans (c1 e).symm) fun e => (g0Impl e).trans (c0 e).symm
      simp only [consIdentity_3, (b s u).2, hDLeG]
    exact key _ (fun e => if_pos e) fun e => if_neg e
  · have k : eNNRealLeMetric Ω F ((fun q => w (T n q, root q)) + fun q => l * Real.log (1 + detIdentity (T n q - y))) ≤
        (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2) : NNReal) *
          eNNRealLeMetric (ball y r) (fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j)) fun ξ => w (ξ, t ξ) + valuationEqOne_2 l y (ξ, t ξ) := by
      refine up o isOpen_ball (c := t) fun q m pairIdentity => ?_
      have f1 : F q ≠ 0 := fun e => pairIdentity (by simp only [e, zero_mul, ENNReal.ofReal_zero])
      have e : root q = t (T n q) := by_contra fun e => f1 (subfieldInProof_4 q e)
      refine ⟨hg.2.2 (by_contra fun s => f1 (off q s).2), (congrArg (fun x => ‖q 0 - x‖) e).symm.trans_le (h1 q m).2, le_of_eq ?_⟩
      show ENNReal.ofReal (F q * Real.exp (-(w (T n q, root q) + l * Real.log (1 + detIdentity (T n q - y))))) =
        ENNReal.ofReal ((1 + n * r ^ 2) ^ 2) * ENNReal.ofReal ((detIdentity fun j => fderivInProof_2 g (T n q) (tendstoGtAtTop_3 j)) *
          Real.exp (-(w (T n q, t (T n q)) + l * Real.log (1 + detIdentity (T n q - y)))))
      rw [hcoordEach q e, e, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine (mul_le_mul' le_rfl k).trans_eq ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (ENNReal.coe_mul 2 _).symm

end ProjectiveVarieties
