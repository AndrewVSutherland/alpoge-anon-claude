import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBounds2
import P.ExplicitAbelianVarieties.ThetaFunctions.Matrix
import P.ExplicitAbelianVarieties.ThetaFunctions.CastRingHomToAddMonoidHom

section
open ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem matrixIsSymm_18 (u : IsIntegralAdjoinCondition g) : (matrixInProof_394 u).IsSymm :=
  IsSymm.ext fun i j => by simp [matrixInProof_394, Sym2.eq_swap]

theorem matrixDistinct_10 {u : IsIntegralAdjoinCondition g} :
    IsSymmPosDefCondition (matrixInProof_394 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ (matrixInProof_394 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨matrixIsSymm_18 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by
      simp [matrixInProof_394, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem differentiableGtMatrix (i j : Fin g) :
    Differentiable ℂ fun u : IsIntegralAdjoinCondition g => matrixInProof_394 u i j := by
  simp only [matrixInProof_394, of_apply]; fun_prop

theorem matrixIdentity_1247 (h : Ω.IsSymm) (c : ℂ) :
    ∃ u : IsIntegralAdjoinCondition g, u.1 = c ∧ matrixInProof_394 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by
    ext i j; simp [matrixInProof_394]⟩

theorem isOpenMatrix_4 :
    IsOpen {u : IsIntegralAdjoinCondition g | IsSymmPosDefCondition (matrixInProof_394 u)} ∧
    IsPreconnected {u : IsIntegralAdjoinCondition g | IsSymmPosDefCondition (matrixInProof_394 u)} ∧
    {u : IsIntegralAdjoinCondition g | IsSymmPosDefCondition (matrixInProof_394 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v hvImpl a b a0 b0Impl differentiableOnIdentity =>
    ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := sumBound_14 hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j,
      |((matrixInProof_394 x).map Complex.im - (matrixInProof_394 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (differentiableGtMatrix i j).continuous).tendsto u)
          (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v hvImpl
    refine matrixDistinct_10.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((matrixInProof_394 v).map Complex.im - (matrixInProof_394 u).map Complex.im) *ᵥ x| ≤ c /
      2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine unfoldDotProduct _ _ fun i => ?_
      change |((matrixInProof_394 v).map Complex.im - (matrixInProof_394 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact unfoldDotProduct _ _ fun j => hvImpl i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (matrixInProof_394 v).map Complex.im *ᵥ x - x ⬝ᵥ
      (matrixInProof_394 u).map Complex.im *ᵥ x)]
  · refine matrixDistinct_10.2 fun x hx => ?_
    have e : (matrixInProof_394 (a • u + b • v)).map Complex.im = a • (matrixInProof_394 u).map Complex.im +
      b • (matrixInProof_394 v).map Complex.im := by
      ext i j; simp [matrixInProof_394]
    have h1 := matrixDistinct_10.1 hu x hx
    have h2 := matrixDistinct_10.1 hvImpl x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ :=
      matrixIdentity_1247 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, matrixIsSymm_18 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem frameEqSiegel :
    frameInProof_15 r '' {u : IsIntegralAdjoinCondition g | IsSymmPosDefCondition (matrixInProof_394 u)} = siegel_2 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := matrixIdentity_1247 h.1 (Complex.log c)
    exact ⟨u, h, by rw [frameInProof_15, h1, Complex.exp_log c0]⟩

theorem analyticOnNhdFrame :
    AnalyticOnNhd ℂ (frameInProof_15 r) {u : IsIntegralAdjoinCondition g | IsSymmPosDefCondition (matrixInProof_394 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : IsIntegralAdjoinCondition g =>
    explicitBounds_3 (matrixInProof_394 u) (explicitBounds_6 (explicitBounds_9 b)) i := by
    intro i
    simp only [explicitBounds_3, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ =>
      (differentiableGtMatrix i j).mul_const _).add_const _
  simp only [frameInProof_15, expExplicitBounds, expInProof_6, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul
    (analyticOnNhdInProof_4 isOpenMatrix_4.1 (by fun_prop))
    (AnalyticOnNhd.mul
      (analyticOnNhdInProof_4 isOpenMatrix_4.1 ?_)
      (analyticOnNhdGt_4 isOpenMatrix_4.1
      (fun i j => (differentiableGtMatrix i j).differentiableOn)
        (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine differentiableExp.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem submoduleMembership_164 {m : ℕ} (b : FactorialCarrier (Fin g) m) :
    m • explicitBounds_9 b ∈ submoduleInProof_55 (Fin g) := by
  refine submoduleIff_25.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [explicitBounds_9, explicitBounds_72]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [explicitBounds_9, explicitBounds_72]; field_simp

theorem hasDerivAtGtPow_4 {θ : ℂ → ExplicitBoundsCarrier (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    MatrixCardRoundData (fun t : ℚ => expInProof_3 t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ submoduleInProof_55 _ →
      HasDerivAt (θ · a) 0 0) {x e : ExplicitBoundsCarrier (Fin g)} (hx : 2 ^ (j + 3) • x ∈ submoduleInProof_55 _)
    (he : 2 • e ∈ submoduleInProof_55 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → ExplicitBoundsCarrier (Fin g) :=
    ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : FactorialCarrier (Fin g) 2),
    2 ^ (j + 2) • (a i + explicitBounds_9 b) ∈ submoduleInProof_55 _ := fun i b => by
    have k1Impl : 2 ^ (j + 2) • explicitBounds_9 b ∈ submoduleInProof_55 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (submoduleMembership_164 b) _
    have k2Impl : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ submoduleInProof_55 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ k1Impl
    fin_cases i
    · convert add_mem hx (nsmul_mem k2Impl 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact k2Impl
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : FactorialCarrier (Fin g) 2,
    expInProof_3 (explicitBounds_7 (explicitBounds_9 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + explicitBounds_9 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : FactorialCarrier (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (expInProof_3 (explicitBounds_7 (explicitBounds_9 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by
    simp [a, Fin.sum_univ_four]; module
  rw [← hs.prodLeSum a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s
    ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.matrixInProof_21.even, Fintype.card_fin]
  field_simp

theorem derivEqZero_7 {θ : ℂ → ExplicitBoundsCarrier (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    MatrixCardRoundData (fun t : ℚ => expInProof_3 t) (θ s))
    (p : SubmoduleCondition_25 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ submoduleInProof_55 _ → deriv (θ · a) 0 = 0) :
      ∀ a, SubmoduleCondition_61 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ submoduleInProof_55 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ submoduleInProof_55 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := hasDerivAtGtPow_4 t ih hy (e := 0) (by simp)
      have d2 := hasDerivAtGtPow_4 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have z1Impl : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by
          refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have primrecGtUnpair := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have z2Impl : deriv (θ · x) 0 = 0 := by simpa [z1Impl, ne] using primrecGtUnpair
      exact (a x).hasDerivAt.congr_deriv z2Impl
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem submoduleMembership_163 {m k : ℕ} (d : m ∣ k) {a : ExplicitBoundsCarrier (Fin g)}
    (h : m • a ∈ submoduleInProof_55 _) : k • a ∈ submoduleInProof_55 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem normIdentity_122 (s : IsSymmPosDefCondition Ω) (x : FinInProof (Fin g)) (l) :
    ‖expInProof_6 Ω (x + explicitBounds_2 l)‖ = ‖expInProof_6 Ω x‖ := by
  rw [addEqExp_6 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    expEqOne_7, one_mul]

theorem submoduleConditionDistinct (d : 2 ∣ r) (z : r ≠ 0) (s : IsSymmPosDefCondition Ω) :
    SubmoduleCondition_32 (expExplicitBounds r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ :=
    Function.ne_iff.1 (s.subalgebraOpensNeZero even_two two_ne_zero ((2 : ℝ)⁻¹ • explicitBounds_6
    (explicitBounds_9 b)))
  have h1 : expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 b + explicitBounds_9 c)) ≠ 0 := by
    simp only [subalgebraOpens_2, expDifferentiable, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [explicitBoundsIdentity_7, explicitBoundsIdentity_11 c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ :=
    addIdentity_338 z (b := explicitBounds_9 b + explicitBounds_9 c) (by
    rw [smul_add]; exact add_mem (submoduleMembership_164 b) (submoduleMembership_163 d
      (submoduleMembership_164 c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show explicitBounds_9 i - explicitBounds_9 b = explicitBounds_9 c - explicitBounds_72 l by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (submoduleMembership_163 (by
      norm_num) (submoduleMembership_164 c))
        (nsmul_mem (submoduleIff_25.2 ⟨l, rfl⟩) _)
  · rw [e, explicitBoundsIdentity_7, explicitBoundsIdentity_12, ← norm_ne_zero_iff,
      normIdentity_122 s, norm_ne_zero_iff] at h1
    exact h1

theorem normBoundInProof_126 (z : r ≠ 0) (s : IsSymmPosDefCondition Ω) {a : ExplicitBoundsCarrier (Fin g)}
    (h : r • a ∈ submoduleInProof_55 _) : ‖expInProof_6 Ω (explicitBounds_6 a)‖ ≤ ‖expExplicitBounds r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := addIdentity_338 z h
  rw [explicitBoundsIdentity_7, explicitBoundsIdentity_12, normIdentity_122 s]
  exact norm_le_pi_norm (expExplicitBounds r Ω) i

theorem oneLeNorm_22 (s : IsSymmPosDefCondition Ω) :
    ∃ x, 1 ≤ ‖expInProof_6 Ω x‖ ∧ ∀ y, ‖expInProof_6 Ω y‖ ≤ ‖expInProof_6 Ω x‖ := by
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd_3 (n := Fin g)
  obtain ⟨x, -, hx⟩ := k1Impl.exists_isMaxOn ((k2Impl 0).imp fun _ h => h.1)
    s.isOpenUnivDifferentiableOnConst.continuousInProof.norm.continuousOn
  have all : ∀ y, ‖expInProof_6 Ω y‖ ≤ ‖expInProof_6 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := k2Impl y
    rw [normIdentity_122 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := expIdentity_63 s 0
  have z : explicitBounds_53 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [explicitBounds_53]
  simp only [expInProof_73, valueEqZero_164, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, expEqOne,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := iocInProof_2 (0 : Fin g → ℝ)) (f := fun y => expInProof_6 Ω (0, y)) (C := ‖expInProof_6 Ω x‖)
    (by rw [volumeEqOne]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, volumeEqOne] using this

theorem oneLeNorm_12 (d : 2 ∣ r) (z : r ≠ 0) (s : IsSymmPosDefCondition Ω) :
    1 ≤ 2 ^ g * ‖expExplicitBounds r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := oneLeNorm_22 s
  obtain ⟨c, hc⟩ := (expGt_2 s two_ne_zero).prodLeSum
  have inlInr_2 := norm_nonneg (expExplicitBounds r Ω)
  set N := ‖expExplicitBounds r Ω‖ with hN
  set S := ‖expInProof_6 Ω x‖
  have key : ∀ a : ExplicitBoundsCarrier (Fin g), 2 ^ g * ‖expInProof_6 Ω (explicitBounds_6 a)‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (expGt_2 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := normBoundInProof_126 z s (submoduleMembership_163 d
        (submoduleMembership_164 b))
      rw [norm_mul, ← Complex.ofReal_ratCast, expEqOne_7, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (explicitBounds_6 (a + a + explicitBounds_9 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : FinInProof (Fin g) | 2 ^ g * ‖expInProof_6 Ω y‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.isOpenUnivDifferentiableOnConst.continuousInProof.norm.pow 4))
      continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (denseMemSubmodule le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one inlInr_2 this (by norm_num)
  nlinarith

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem expGtMul (s : IsSymmPosDefCondition Ω) (c : ℂ) :
    MatrixCardRoundData (fun t : ℚ => expInProof_3 t) fun a => c * expInProof_6 Ω (explicitBounds_6 a) := by
  have t := expGt_2 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → ExplicitBoundsCarrier (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * expInProof_6 Ω (explicitBounds_6 (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : FactorialCarrier (Fin g) 2, expInProof_3 (explicitBounds_7 (explicitBounds_9 b) (∑ j, a j) : ℚ) * ∏ i,
        c * expInProof_6 Ω (explicitBounds_6 (a i + explicitBounds_9 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := cardEqExp s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [aIdentity_85, e])
    simp only [aIdentity_85, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.mapsToIdentity a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem submoduleConditionGtMul_3 (s : IsSymmPosDefCondition Ω) {c : ℂ} (h : c ≠ 0) :
    SubmoduleCondition_25 2 fun a => c * expInProof_6 Ω (explicitBounds_6 a) := fun a => by
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (s.subalgebraOpensNeZero even_two two_ne_zero ((2 : ℝ)⁻¹ • explicitBounds_6 a))
  refine ⟨explicitBounds_9 b, submoduleIff_25.2 ⟨(fun i => (b.1 i : ℕ),
    fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [explicitBounds_9, explicitBounds_72] <;> ring
  · rw [subalgebraOpens_2, expDifferentiable, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [explicitBoundsIdentity_7, explicitBoundsIdentity_11]
    exact right_ne_zero_of_mul hb

theorem continuousGt_25 {U : Set ℂ} (hU : IsOpen U) {W : ℂ →
    Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, IsSymmPosDefCondition (W u)) {τ : ℂ}
      (hτ : τ ∈ U) :
    ∃ D : FinInProof (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u =>
      expInProof_6 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    expInProof_3 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * expInProof_21 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have z1Impl : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analyticOnNhdInProof_4 o (differentiableExp.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 z1Impl j)))).mul (analyticOnNhdGt_4 o w z1Impl fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, explicitBounds_5 a.1, explicitBounds_5 a.2) (1, 0),
    (continuousOnGtFderiv_4 analyticAtGtPolynomial).comp_continuous
    (f := fun a : FinInProof (Fin g) => (τ, explicitBounds_5 a.1, explicitBounds_5 a.2)) (by
      fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => hasDerivAtGtFderiv_3 analyticAtGtPolynomial hτ (explicitBounds_5 a.1, explicitBounds_5 a.2)⟩

theorem injectiveFderiv_5 (d : 4 ∣ r) (z : r ≠ 0) {u : IsIntegralAdjoinCondition g}
    (s : IsSymmPosDefCondition (matrixInProof_394 u)) :
    Function.Injective (fderiv ℂ (frameInProof_15 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => matrixInProof_394 (u + x • t)
  have submoduleInProof_24 : W 0 = matrixInProof_394 u := by simp [W]
  have weierstrassCurve_3 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, matrixInProof_394] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (weierstrassCurve_3 i j x).differentiableAt
  have o : IsOpen {x : ℂ | IsSymmPosDefCondition (W x)} :=
    isOpenMatrix_4.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | IsSymmPosDefCondition (W x)} := show IsSymmPosDefCondition (W 0) from submoduleInProof_24 ▸ s
  obtain ⟨D, c, hD⟩ := continuousGt_25 o hW (fun _ => id) m
  have groupInProof_4 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * expInProof_6 (W x) a)
      (Complex.exp u.1 * (t.1 * expInProof_6 (matrixInProof_394 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv
      ?_
    simp only [id, zero_mul, add_zero, submoduleInProof_24]
    ring
  have l : HasDerivAt (fun x : ℂ => frameInProof_15 r (u + x • t)) 0 0 :=
    ht ▸ (analyticOnNhdFrame u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := derivEqZero_7 (θ := fun x a =>
    Complex.exp (u.1 + x * t.1) * expInProof_6 (W x) (explicitBounds_6 a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => expGtMul hx _)
    (submoduleConditionGtMul_3 m (Complex.exp_ne_zero _)) (fun a =>
      (groupInProof_4 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := addIdentity_338 z (b := a) (by
        rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (expInProof_3 ((y.1 ⬝ᵥ y.2 : ℤ) - explicitBounds
        (explicitBounds_2 y) (explicitBounds_6 (explicitBounds_9 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx =>
        ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [explicitBoundsIdentity_7, explicitBoundsIdentity_12, addEqExp_6 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * expInProof_6 (matrixInProof_394 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (denseMemSubmodule le_rfl)
      ((s.isOpenUnivDifferentiableOnConst.continuousInProof.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((groupInProof_4 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (weierstrassCurve_3 i j 0).deriv.symm.trans
    (derivEqZero_5 (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ =>
      id) m
      (fun a _ => by rw [(hD a).deriv, submoduleInProof_24]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.valueNeZero_35
  have TwoNegCondition : W = fun _ => matrixInProof_394 u := by
    funext x
    ext i j
    simp [W, matrixInProof_394, t2]
  have D0Impl : D a = 0 := by
    have := hD a
    rw [TwoNegCondition] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [D0Impl, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end
