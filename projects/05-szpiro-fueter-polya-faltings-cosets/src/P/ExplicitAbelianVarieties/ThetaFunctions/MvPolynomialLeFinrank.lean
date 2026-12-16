import P.ExplicitAbelianVarieties.ThetaFunctions.ComputableToComp
import P.ExplicitAbelianVarieties.ThetaFunctions.VMemClosure
import P.ExplicitAbelianVarieties.ThetaFunctions.UnitAddTorusMFourier
import P.ExplicitAbelianVarieties.ThetaFunctions.AnalyticAtCondition
import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBoundsCompletionCondition
import P.ExplicitAbelianVarieties.ThetaFunctions.InjectiveFderiv

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem castIdentity_17 (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem existsMatrixRound (d : 2 ∣ r) (z : r ≠ 0) (s : IsSymmPosDefCondition Ω) :
    ∃ Ω' M, IsSymmPosDefCondition Ω' ∧ EndMonEquivRoundData M ∧ expExplicitBounds r Ω' = M (expExplicitBounds r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := castIdentity_24 d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem normBoundInProof_176 (d : 2 ∣ r) (z : r ≠ 0) (s : IsSymmPosDefCondition Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), IsSymmPosDefCondition Ω' ∧ EndMonEquivRoundData M ∧ c ≠ 0 ∧
    expExplicitBounds r Ω' = c • M (expExplicitBounds r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), IsSymmPosDefCondition Ω'' →
      EndMonEquivRoundData M' → c' ≠ 0 →
      expExplicitBounds r Ω'' = c' • M' (expExplicitBounds r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ :=
    {t | ∃ (Ω' : _) (c : ℂ) (M : _), IsSymmPosDefCondition Ω' ∧ EndMonEquivRoundData M ∧ c ≠ 0 ∧
    expExplicitBounds r Ω' = c • M (expExplicitBounds r Ω) ∧ t = ‖expExplicitBounds r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, EndMonEquivRoundData.ackMembership, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact oneLeNorm_12 d z s'
  have valuationLePow : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' hValueNonneg_32 e' => ?_⟩
  have h : sInf N ≤ ‖expExplicitBounds r Ω''‖ :=
    csInf_le valuationLePow ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero hValueNonneg_32 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.normIdentity_26 z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem subfieldConditionDistinct (d : 2 ∣ r) (z : r ≠ 0) (s : IsSymmPosDefCondition Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), SubfieldCondition Ω' ∧ EndMonEquivRoundData M ∧ c ≠ 0 ∧
      expExplicitBounds r Ω = c • M (expExplicitBounds r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := normBoundInProof_176 d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := mulLeCast_2 g (Ω₁.map Complex.im) hs (1 / 2) (by
    norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := castIdentity_22 d z s₁ u
    obtain ⟨carrierInProof_26, M₃, s₃, m₃, e₃, i₃, r₃⟩ := existsMatrixRound d z s₂
    obtain ⟨hSInf, c₄, M₄, s₄, m₄, n₄, hSInf_2, e₄⟩ := normIdentity_47 d z s₃ i
    have := h hSInf c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) hSInf_2 (by rw [e₄, e₃, e₂]; rfl)
    rw [← castIdentity_17, ← i₃, Matrix.map_apply]
    have p : 0 < (carrierInProof_26 i i).im := s₃.2.diag_pos (i := i)
    have q : ‖carrierInProof_26 i i‖ ^ 2 = (carrierInProof_26 i i).re ^ 2 + (carrierInProof_26 i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖carrierInProof_26 i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := castIdentity_22 d z s₁ u
  obtain ⟨carrierInProof_26, M₃, s₃, m₃, e₃, i₃, r₃⟩ := existsMatrixRound d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).matrixEqOne_24 z
  refine ⟨carrierInProof_26, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m',
    inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, castIdentity_17]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (expExplicitBounds r Ω)))) = expExplicitBounds r Ω :=
      congrArg (fun F : End ℂ _ => F (expExplicitBounds r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem continuousOnMatrix_3 (g r : ℕ) :
    ContinuousOn (expExplicitBounds r) {Ω : Matrix (Fin g) (Fin g) ℂ | IsSymmPosDefCondition Ω} := by
  let p : Matrix (Fin g) (Fin g) ℂ → IsIntegralAdjoinCondition g :=
    fun Ω => (0, fun s => Ω (Quot.out s).1 (Quot.out s).2)
  have c : Continuous p := continuous_const.prodMk (continuous_pi fun s => by fun_prop)
  have e : ∀ Ω, IsSymmPosDefCondition Ω → matrixInProof_394 (p Ω) = Ω := fun Ω h => by
    ext i j
    have : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
    simp only [matrixInProof_394, p, of_apply]
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b]
      exact h.1.apply _ _
  refine ((analyticOnNhdFrame (g := g) (r := r)).continuousOn.comp c.continuousOn fun Ω h =>
    ?_).congr fun Ω h => ?_
  · show IsSymmPosDefCondition (matrixInProof_394 (p Ω))
    rwa [e Ω h]
  · simp only [Function.comp_apply, frameInProof_15, e Ω h, p, Complex.exp_zero, one_smul]

theorem wMemSiegel (d : 8 ∣ r) (z : r ≠ 0) {w : FactorialCarrier (Fin g) r → ℂ}
    (h : w ∈ closure {y | ∃ (Ω : _) (c : ℂ), SubfieldCondition Ω ∧ y = c • expExplicitBounds r Ω})
      (k : SubmoduleCondition_32 (w · ≠ 0)) : w ∈ siegel_2 g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  obtain ⟨δ, δ₀, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
    have : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
      refine Filter.eventually_all.2 fun b => ?_
      by_cases q : w b = 0
      · simp [q]
      · have : ∀ᶠ δ : ℝ in nhds 0, δ ≤ ‖w b‖ / 2 := eventually_le_nhds (half_pos (norm_pos_iff.2 q))
        filter_upwards [nhdsWithin_le_nhds this] with δ a _
        linarith
    exact (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ g * (‖w‖ + δ) := ⟨_, rfl⟩
  have A₀ : 0 < A := by rw [hA]; positivity
  obtain ⟨C, mvPolynomialBound, intermediateFieldSubmatrix, hC⟩ := cMembership_5 g d z (div_pos δ₀ A₀)
  have K : IsCompact ((fun q : ℂ × Matrix (Fin g) (Fin g) ℂ =>
    q.1 • expExplicitBounds r q.2) '' Metric.closedBall 0 A ×ˢ C) :=
    ((isCompact_closedBall 0 A).prod mvPolynomialBound).image_of_continuousOn (continuous_fst.continuousOn.smul
      ((continuousOnMatrix_3 g r).comp continuous_snd.continuousOn fun q a => intermediateFieldSubmatrix _ a.2))
  have m := closure_minimal (s := Metric.ball w δ ∩ {y | ∃ (Ω : _) (c : ℂ), SubfieldCondition Ω ∧
    y = c • expExplicitBounds r Ω}) ?_ K.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self δ₀, h⟩)
  · obtain ⟨⟨c, Ω⟩, a, rfl⟩ := m
    refine ⟨Ω, c, intermediateFieldSubmatrix _ a.2, ?_, rfl⟩
    rintro rfl
    obtain ⟨b, -, n⟩ := k (fun _ => ⟨0, Nat.pos_of_ne_zero z⟩, fun _ => ⟨0, Nat.pos_of_ne_zero z⟩)
    simp at n
  rintro _ ⟨n, Ω, c, a, rfl⟩
  rw [mem_ball_iff_norm] at n
  have u : ‖c‖ * ‖expExplicitBounds r Ω‖ ≤ ‖w‖ + δ := by
    rw [← norm_smul]
    linarith [norm_sub_norm_le (c • expExplicitBounds r Ω) w]
  have v : ‖c‖ ≤ A := by
    have := mul_le_mul_of_nonneg_left (oneLeNorm_12 d₂ z a.1.1) (norm_nonneg c)
    have := mul_le_mul_of_nonneg_left u (by positivity : (0 : ℝ) ≤ 2 ^ g)
    nlinarith
  refine ⟨(c, Ω), ⟨mem_closedBall_zero_iff.2 v, hC Ω a fun b => ?_⟩, rfl⟩
  obtain ⟨b', x, y⟩ := k b
  refine ⟨b', x, ?_⟩
  have a₁ := hδ b' y
  have a₂ := norm_le_pi_norm (c • expExplicitBounds r Ω - w) b'
  have a₃ := norm_sub_norm_le (w b') ((c • expExplicitBounds r Ω) b')
  rw [norm_sub_rev] at a₃
  rw [Pi.sub_apply] at a₂
  have a₄ : ‖(c • expExplicitBounds r Ω) b'‖ ≤ A * ‖expExplicitBounds r Ω b'‖ := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  exact (div_le_iff₀' A₀).2 (by linarith)

theorem pMemCone (d : 8 ∣ r) (z : r ≠ 0) {v} (h : v ∈ closure (siegel_2 g r))
    (k : SubmoduleCondition_32 (v · ≠ 0)) : v ∈ siegel_2 g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  have s : siegel_2 g r ⊆ ⋃ M ∈ {M : End ℂ (FactorialCarrier (Fin g) r → ℂ) | EndMonEquivRoundData M},
      M '' {y | ∃ (Ω : _) (c : ℂ), SubfieldCondition Ω ∧ y = c • expExplicitBounds r Ω} := by
    rintro _ ⟨Ω, c, a, -, rfl⟩
    obtain ⟨Ω', c', M, b, m, -, e⟩ := subfieldConditionDistinct d₂ z a
    exact Set.mem_biUnion m ⟨_, ⟨Ω', c * c', b, rfl⟩, by rw [e, map_smul, mul_smul]⟩
  have t := closure_mono s h
  rw [(ncardLePow_2 z).1.closure_biUnion] at t
  obtain ⟨M, m, t⟩ := Set.mem_iUnion₂.1 t
  obtain ⟨M', -, e⟩ := EndMonEquivRoundData.matrixEqOne_24 z m
  have e' : M (M' v) = v := by
    rw [← End.mul_apply, mul_eq_one_comm.1 e, End.one_apply]
  have q := image_closure_subset_closure_image M'.continuous_of_finiteDimensional ⟨v, t, rfl⟩
  rw [Set.image_image] at q
  simp only [← End.mul_apply, e, End.one_apply, Set.image_id'] at q
  exact e' ▸ EndMonEquivRoundData.map m _ (wMemSiegel d z q
    (EndMonEquivRoundData.equivApplySymmApplyNe m (by rwa [e'])))

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open ExplicitBounds.NatRecIntEquivNatTheory
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem normBoundInProof_194 (d : 2 ∣ r) (z : r ≠ 0) {l N K : ℕ} (k : K = 2 * (g + 1) ^ g)
    (n : K * (r * r) * (32 * K + 16) ^ g * (l + 1) ≤ N) {P : (FactorialCarrier (Fin g) r → ℂ) → ℂ}
    (p : ∀ (c : ℂ) y, P (c • y) = c ^ l * P y) (o : ∀ M, EndMonEquivRoundData M →
      DiffContOnClMetricCondition r N fun Ω => P (M (expExplicitBounds r Ω))) {S : ℝ}
    (S₀ : 0 ≤ S) (h : ∀ y ∈ siegel_2 g r, ‖P y‖ ≤ S * ‖y‖ ^ l) :
      ∀ y ∈ siegel_2 g r, ‖P y‖ ≤ S / 2 * ‖y‖ ^ l := by
  rintro _ ⟨Ω, c, s, -, rfl⟩
  obtain ⟨W, c', M, w, m, -, e⟩ := subfieldConditionDistinct d z s
  have K₀ : K ≠ 0 := by rw [k]; positivity
  have a := (o M m).filterLeDist_2 z K₀ (B := S * ((16 * K + 8) ^ g) ^ l) (fun Ω b => by
    refine (h _ (m.map _ ⟨Ω, 1, b.1, one_ne_zero, (one_smul ..).symm⟩)).trans ?_
    rw [m.normIdentity_26 z]
    have := normLePow_12 (r := r) b
    rw [show 8 * ((2 * K : ℕ) : ℝ) + 8 = 16 * K + 8 by push_cast; ring] at this
    gcongr) (k ▸ w.1)
  rw [e, smul_smul, p, norm_mul, norm_pow, norm_smul, mul_pow, m.normIdentity_26 z, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (a.trans ?_) (by positivity)
  have b := one_le_pow₀ (oneLeNorm_12 d z w.1.1) (n := l)
  obtain ⟨T, t⟩ : ∃ T : ℝ, T = (32 * K + 16) ^ g := ⟨_, rfl⟩
  have T₁ : 1 ≤ T := t ▸ one_le_pow₀ (by have := K.cast_nonneg (α := ℝ); linarith)
  have u : 2 * T ^ l ≤ Real.exp (N / (K * r ^ 2)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show ((l + 1 : ℕ) : ℝ) * T ≤ _ from ?_))
    · have := Real.add_one_le_exp T
      rw [Real.exp_nat_mul, pow_succ']
      gcongr <;> linarith
    · rw [le_div_iff₀ (by positivity), t]
      have : ((K * (r * r) * (32 * K + 16) ^ g * (l + 1) : ℕ) : ℝ) ≤ N := Nat.cast_le.2 n
      push_cast at this ⊢
      refine le_trans (le_of_eq ?_) this
      ring
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
  refine (le_mul_of_one_le_right (by positivity) b).trans (le_of_eq ?_)
  rw [t, show (32 * K + 16 : ℝ) = 2 * (16 * K + 8) by ring, mul_pow, mul_pow, mul_pow]
  generalize (((16 * K + 8) ^ g) ^ l : ℝ) = x
  ring

open Filter Topology in
theorem valueEqZero_1020 : ∃ A : ℕ → ℕ, Computable A ∧ Monotone A ∧ ∀ (g r l : ℕ), 2 ∣ r →
    r ≠ 0 →
    ∀ P : (FactorialCarrier (Fin g) r → ℂ) → ℂ, Continuous P → (∀ (c : ℂ) y, P (c • y) = c ^ l * P y) →
      (∀ M, EndMonEquivRoundData M → DiffContOnClMetricCondition r (A (g + r) * (l + 1)) fun Ω =>
        P (M (expExplicitBounds r Ω))) → ∀ Ω, IsSymmPosDefCondition Ω → P (expExplicitBounds r Ω) = 0 := by
  have k := (NumberFieldFinrankCondition_5.kGt_2 2).mul
    (NumberFieldFinrankCondition_5.nGt.pow NumberFieldFinrankCondition_5.nGt)
  have k' := (((NumberFieldFinrankCondition_5.kGt_2 32).mul k).add
    (NumberFieldFinrankCondition_5.kGt_2 15)).pow NumberFieldFinrankCondition_5.nGt
  have a := (k.mul (NumberFieldFinrankCondition_5.nGt.mul NumberFieldFinrankCondition_5.nGt)).mul k'
  refine ⟨_, a.1, a.2, fun g r l d z P c p o Ω s => ?_⟩
  obtain ⟨S, hS⟩ :=
    (isCompact_closedBall (0 : FactorialCarrier (Fin g) r → ℂ) 1).exists_bound_of_continuousOn
    c.continuousOn
  have S₀ : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have h : ∀ n : ℕ, ∀ y ∈ siegel_2 g r, ‖P y‖ ≤ S * (1 / 2) ^ n * ‖y‖ ^ l := fun n => by
    induction n with
    | zero =>
      intro y _
      obtain ⟨w, w₁, e⟩ : ∃ w, ‖w‖ ≤ 1 ∧ y = (‖y‖ : ℂ) • w := by
        by_cases e : y = 0
        · exact ⟨0, by simp, by simp [e]⟩
        · exact ⟨(‖y‖ : ℂ)⁻¹ • y, by simp [norm_smul, e], by rw [smul_inv_smul₀ (by simpa using e)]⟩
      have := hS w (mem_closedBall_zero_iff.2 w₁)
      generalize hy : ‖y‖ = t at e
      have t₀ : 0 ≤ t := hy ▸ norm_nonneg _
      rw [e, p, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg t₀, pow_zero, mul_one,
        mul_comm]
      gcongr
    | succ n ih =>
      have := normBoundInProof_194 d z rfl (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul (k.2 (g.le_add_right r))
        (Nat.mul_le_mul (r.le_add_left g) (r.le_add_left g))) (k'.2 (g.le_add_right r)))) p o (by
          positivity) ih
      rwa [pow_succ, ← mul_assoc, mul_one_div]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (f := fun n : ℕ =>
    S * (1 / 2) ^ n * ‖expExplicitBounds r Ω‖ ^ l) (x := atTop) ?_
    fun n => h n _ ⟨Ω, 1, s, one_ne_zero, (one_smul ..).symm⟩)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by
    norm_num)).const_mul
    S).mul_const (‖expExplicitBounds r Ω‖ ^ l)

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open ExplicitBounds.NatRecIntEquivNatTheory
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem prodGt_55 {ι : Type} (S : Finset ι) {h : ι → Matrix (Fin g) (Fin g) ℂ →
    ℂ} (a : ∀ i ∈ S, DiffContOnClMetricCondition r 0 (h i)) :
    DiffContOnClMetricCondition r 0 fun Ω => ∏ i ∈ S, h i Ω := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ _ (fun _ _ => DiffContOnClMetricCondition.mul)
    (fun _ _ => ⟨fun _ => 1, diffContOnCl_const, fun _ _ => by simp⟩) a

theorem sumGt_68 (z : r ≠ 0) {l : ℕ} (x : (Fin l → FactorialCarrier (Fin g) r) →
    ℂ) {M : End ℂ (FactorialCarrier (Fin g) r → ℂ)}
    (m : EndMonEquivRoundData M) :
      DiffContOnClMetricCondition r 0 fun Ω => ∑ m, x m * ∏ j, M (expExplicitBounds r Ω) (m j) := by
  obtain ⟨p, ε, -, -, e⟩ := m.mon
  convert sumGt_41 z (N := 0) (x := fun m => x (fun j => p.symm (m j)) * ∏ j,
    ε (p.symm (m j)))
    (fun _ k => absurd k (Nat.not_lt_zero _)) using 2 with W
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => p) _ _ fun m => by
    simp [e, Finset.prod_mul_distrib, mul_assoc]

theorem valueEqZero_924 {ι : Type} (S : Finset ι) {F : ι → IsIntegralAdjoinCondition g → ℂ}
    (a : ∀ i, AnalyticOnNhd ℂ (F i) {u | IsSymmPosDefCondition (matrixInProof_394 u)}) (h : ∀ u,
      IsSymmPosDefCondition (matrixInProof_394 u) → ∏ i ∈ S, F i u = 0) :
    ∃ i ∈ S, ∀ u, IsSymmPosDefCondition (matrixInProof_394 u) → F i u = 0 := by
  obtain ⟨o, c, u, m⟩ := isOpenMatrix_4 (g := g)
  by_contra! n
  have : ∀ i ∈ S, ∃ V, IsOpen V ∧ {u | IsSymmPosDefCondition (matrixInProof_394 u)} ⊆ closure V ∧ ∀ u ∈ V,
    F i u ≠ 0 := fun i k => by
    refine ⟨_, (a i).continuousOn.isOpen_inter_preimage o (isOpen_compl_singleton (x := 0)),
      fun w p => by_contra fun q => ?_, fun _ p => p.2⟩
    obtain ⟨v, v₁, v₂⟩ := n i k
    refine v₂ ((a i).eqOn_zero_of_preconnected_of_eventuallyEq_zero c p ?_ v₁)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds q, o.mem_nhds p] with y y₁ y₂
    exact by_contra fun y₃ => y₁ (subset_closure ⟨y₂, y₃⟩)
  suffices ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ {u | IsSymmPosDefCondition (matrixInProof_394 u)} ∧ ∀ u ∈ V, ∏ i ∈ S,
    F i u ≠ 0 by
    obtain ⟨V, -, ⟨w, p⟩, q, q'⟩ := this
    exact q' w p (h w (q p))
  clear n h
  induction S using Finset.cons_induction with
  | empty => exact ⟨_, o, ⟨u, m⟩, le_rfl, by simp⟩
  | cons i S k ih =>
    obtain ⟨V, v₁, ⟨w, p⟩, v₂, v₃⟩ := ih fun j q => this j (Finset.mem_cons_of_mem q)
    obtain ⟨V', w₁, w₂, w₃⟩ := this i (Finset.mem_cons_self _ _)
    exact ⟨V ∩ V', v₁.inter w₁, mem_closure_iff.1 (w₂ (v₂ p)) V v₁ p, fun _ q => v₂ q.1,
      fun y q => by
      rw [Finset.prod_cons]
      exact mul_ne_zero (w₃ y q.2) (v₃ y q.1)⟩

theorem sumEqZero_15 : ∃ A : ℕ → ℕ, Computable A ∧ Monotone A ∧ ∀ (g r l : ℕ), 2 ∣ r →
    r ≠ 0 →
    ∀ x : (Fin l → FactorialCarrier (Fin g) r) → ℂ, (∀ M : Fin g → Fin g → ℤ,
      (∑ i, M i i).toNat < A (g + r) * (l + 1) →
      ∑ m, x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M = 0) → ∀ Ω, IsSymmPosDefCondition Ω → ∑ m,
        x m * ∏ j, expExplicitBounds r Ω (m j) = 0 := by
  obtain ⟨A, a₁, a₂, h⟩ := valueEqZero_1020
  have e : NumberFieldFinrankCondition_5.ComputableMonotoneCondition_5 fun n => (n + 1) ^ n * (n + 1) ^ n :=
    (NumberFieldFinrankCondition_5.nGt.pow NumberFieldFinrankCondition_5.nGt).mul
    (NumberFieldFinrankCondition_5.nGt.pow NumberFieldFinrankCondition_5.nGt)
  have c := NumberFieldFinrankCondition_5.ComputableMonotoneCondition_5.mul ⟨a₁,
    a₂⟩ ((e.mul ((NumberFieldFinrankCondition_5.kGt_2 2).mul (NumberFieldFinrankCondition_5.nGt.pow
    (NumberFieldFinrankCondition_5.kGt_2 2)))).pow e)
  refine ⟨_, c.1, c.2, fun g r l d z x hx Ω s => ?_⟩
  classical
  obtain ⟨f, c⟩ := ncardLePow_2 (g := g) z
  rw [Set.ncard_eq_toFinset_card _ f] at c
  let F : (FactorialCarrier (Fin g) r → ℂ) → ℂ := fun y => ∑ m, x m * ∏ j, y (m j)
  have v := h g r (l * f.toFinset.card) d z (fun y => ∏ M ∈ f.toFinset, F (M y))
    (continuous_finsetProd _ fun M _ => (by
      fun_prop : Continuous F).comp M.continuous_of_finiteDimensional)
    (fun c y => by
      simp only [F, map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        mul_left_comm _ (c ^ l),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, pow_mul])
    fun M m => by
      obtain ⟨M', m', i⟩ := m.matrixEqOne_24 z
      have := (sumGt_41 z (N := A (g + r) * (l * f.toFinset.card + 1)) fun M k =>
        hx M (k.trans_le ?_)).mul
        (prodGt_55 (f.toFinset.erase M') fun L o =>
          sumGt_68 z x ((f.mem_toFinset.1 (Finset.mem_of_mem_erase o)).mul m))
      · convert this using 1
        funext W
        rw [← Finset.mul_prod_erase _ _ (f.mem_toFinset.2 m'), ← End.mul_apply, i]
        rfl
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      rw [mul_add, mul_one, mul_comm]
      have : r ^ g ≤ (g + r + 1) ^ (g + r) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine add_le_add (Nat.mul_le_mul_right _
        (c.trans ((Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
        (Nat.pow_le_pow_right (by omega) (by gcongr))))) (Nat.one_le_pow _ _ (by omega))
      gcongr
      omega
  obtain ⟨M, m, k⟩ :=
    valueEqZero_924 f.toFinset (F := fun M u => F (M (frameInProof_15 r u))) (fun M u o =>
    (Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ =>
      (((LinearMap.proj (m j) ∘ₗ M).toContinuousLinearMap).analyticAt _).comp
        (analyticOnNhdFrame u o))))
    fun u o => by
      simp only [frameInProof_15, F, map_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        mul_left_comm _ (_ ^ l), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (v _ o)
  obtain ⟨M', m', i⟩ := (f.mem_toFinset.1 m).matrixEqOne_24 z
  obtain ⟨u, o, e⟩ :=
    frameEqSiegel.ge (m'.map _ ⟨Ω, 1, s, one_ne_zero, (one_smul _ _).symm⟩)
  have := k u o
  rwa [e, ← End.mul_apply, mul_eq_one_comm.1 i] at this

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.MvPolynomialIdealCondition_2
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem singleLeSumSumNonneg_2 {l : ℕ} (m : Fin l → FactorialCarrier (Fin g) r) (f : Fin l → Fin g →
    ℤ) (i j : Fin g) :
    |explicitBoundsCompletionCondition m f i j| ≤ ∑ t, explicitBoundsCompletionCondition m f t t := by
  have a : ∀ i, explicitBoundsCompletionCondition m f i i ≤ ∑ t, explicitBoundsCompletionCondition m f t t := fun i =>
    Finset.single_le_sum (f := fun t => explicitBoundsCompletionCondition m f t t)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have b : 2 * explicitBoundsCompletionCondition m f i j ≤ explicitBoundsCompletionCondition m f i i + explicitBoundsCompletionCondition m f j j := by
    simp only [explicitBoundsCompletionCondition, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => by
      nlinarith [sq_nonneg ((r * f t i + (m t).1 i) - (r * f t j + (m t).1 j) : ℤ)]
  have c : -(2 * explicitBoundsCompletionCondition m f i j) ≤ explicitBoundsCompletionCondition m f i i + explicitBoundsCompletionCondition m f j j := by
    simp only [explicitBoundsCompletionCondition, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => by
      nlinarith [sq_nonneg ((r * f t i + (m t).1 i) + (r * f t j + (m t).1 j) : ℤ)]
  have := a i
  have := a j
  rw [abs_le]
  omega

theorem valueEqZero_1297 {l N : ℕ} (ζ : ℂ) {M : Fin g → Fin g →
    ℤ} (h : (∑ i, M i i).toNat ≤ N) :
    (∃ μ : Sym2 (Fin g) → Fin (2 * N + 1), M = fun i j => (μ s(i, j) : ℤ) - N) ∨
      ∀ m : Fin l → FactorialCarrier (Fin g) r, piFinsetIcc_3 m ζ M = 0 := by
  refine or_iff_not_imp_left.2 fun n m => Finset.sum_eq_zero fun f k => absurd ?_ n
  obtain rfl := (Finset.mem_filter.1 k).2
  have b : ∀ i j, |explicitBoundsCompletionCondition m f i j| ≤ N := fun i j => (singleLeSumSumNonneg_2 m f i j).trans (by omega)
  have s : ∀ i j, explicitBoundsCompletionCondition m f i j = explicitBoundsCompletionCondition m f j i :=
    fun i j => Finset.sum_congr rfl fun _ _ => mul_comm ..
  refine ⟨Sym2.lift ⟨fun i j => ⟨(explicitBoundsCompletionCondition m f i j + N).toNat, by have := abs_le.1 (b i j); omega⟩,
    fun i j => Fin.ext (by simp only [s i j])⟩, funext₂ fun i j => ?_⟩
  have := abs_le.1 (b i j)
  simp only [Sym2.lift_mk]
  omega

open MvPolynomial in
theorem mvPolynomialLeFinrank_2 :
    ∃ A : ℕ → ℕ, Computable A ∧ ∀ (g r : ℕ), 2 ∣ r → r ≠ 0 → ∀ (k m : ℕ)
    (P : Fin m → MvPolynomial (FactorialCarrier (Fin g) r) ℂ), (∀ a, (P a).totalDegree ≤ k) →
      LinearIndependent ℂ (fun a (u : siegel_2 g r) => MvPolynomial.eval u.1 (P a)) →
        m ≤ (A (g + r) * (k + 1)) ^ finrank ℂ (IsIntegralAdjoinCondition g) := by
  obtain ⟨A, a₁, a₂, h⟩ := sumEqZero_15
  refine ⟨_, (((NumberFieldFinrankCondition_5.kGt_2 2).mul ⟨a₁, a₂⟩).add
    (NumberFieldFinrankCondition_5.kGt_2 1)).1, fun g r d z k m P deg li => ?_⟩
  choose x hx using fun a l => (sumIdentity_230 id (fun v =>
    eval v (homogeneousComponent l (P a))) l).1
    ⟨_, homogeneousComponent_isHomogeneous l (P a), fun _ => rfl⟩
  have w : LinearIndependent ℂ fun a (p : Fin (k + 1) × (Sym2 (Fin g) →
    Fin (2 * (A (g + r) * (k + 1)) + 1))) =>
      ∑ t, x a p.1 t * piFinsetIcc_3 t (expInProof_3 (1 / r ^ 2)) fun i j =>
        (p.2 s(i, j) : ℤ) - (A (g + r) * (k + 1) : ℕ) := by
    rw [Fintype.linearIndependent_iff] at li ⊢
    refine fun c e => li c (_root_.funext ?_)
    rintro ⟨_, W, t, s, -, rfl⟩
    have v : ∀ l ∈ Finset.range (k + 1), ∑ a,
      c a * eval (t • expExplicitBounds r W) (homogeneousComponent l (P a)) = 0 :=
      fun l o => by
        have o := Finset.mem_range.1 o
        have := h g r l d z (fun t => ∑ a, c a * x a l t) (fun M y => by
          rcases valueEqZero_1297 (r := r) (l := l)
            (expInProof_3 (1 / r ^ 2)) (y.le.trans (Nat.mul_le_mul_left _ o)) with ⟨μ, rfl⟩ | y
          · have := congrFun e (⟨l, o⟩, μ)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              Pi.zero_apply] at this
            simp only [Finset.sum_mul, mul_assoc]
            rwa [Finset.sum_comm]
          · simp only [y, mul_zero, Finset.sum_const_zero]) W s
        simp only [Finset.sum_mul, mul_assoc] at this
        rw [Finset.sum_comm] at this
        simp only [hx, id, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (t ^ l), ← Finset.mul_sum] at this ⊢
        rw [this, mul_zero]
    have u : ∀ a, P a = ∑ l ∈ Finset.range (k + 1), homogeneousComponent l (P a) := fun a =>
      (sum_homogeneousComponent (P a)).symm.trans (Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (deg a))) fun l _ o =>
          homogeneousComponent_eq_zero _ _ (by simpa using o))
    have := Finset.sum_eq_zero v
    rw [Finset.sum_comm] at this
    simp only [← Finset.mul_sum, ← map_sum, ← u] at this
    exact (Finset.sum_apply ..).trans this
  have := w.fintype_card_le_finrank
  simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun] at this ⊢
  rw [pow_add, pow_one]
  exact this.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (Nat.pow_le_pow_left (by nlinarith) _))

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end
