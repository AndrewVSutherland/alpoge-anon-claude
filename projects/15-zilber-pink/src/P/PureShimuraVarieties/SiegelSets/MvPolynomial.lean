import P.PureShimuraVarieties.DerivativeEstimates.BijPowLePowOfLeOne
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
set_option autoImplicit false
noncomputable section

namespace PureShimura.Z.idealMvPolynomial_2
open Matrix Complex Filter Topology Metric PureShimura.H
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition cardEqT adjoinEqA)
open PureShimura.AutomorphicForms.P (arithmeticActionIdentity arithmeticActionEqEval arithmeticActionMembership valuationSubringValuation)
open SiegelModularVarieties (ex IdealIndRenameBindData)
variable {D : Dt} {κ : Type} [Fintype κ] {𝒯 : Finset (Finset κ)} {u u' : κ → ℂ} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ}

def mvPolynomialInProof_20 (𝒯 : Finset (Finset κ)) (u : κ → ℂ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖u i‖ / ‖u‖
theorem mvPolynomialIdentity_367 (h : IdealIndRenameBindData u u') : mvPolynomialInProof_20 𝒯 u' = mvPolynomialInProof_20 𝒯 u := by
  obtain ⟨s, s0, rfl⟩ := h
  simp only [mvPolynomialInProof_20, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
theorem mvPolynomialEqEval_5 : mvPolynomialInProof_20 𝒯 u = ∑ T ∈ 𝒯, ‖∏ i ∈ T, u i‖ / ‖u‖ ^ T.card := by
  simp only [mvPolynomialInProof_20, Finset.prod_div_distrib, Finset.prod_const, norm_prod]
theorem mvPolynomialNonneg : 0 ≤ mvPolynomialInProof_20 𝒯 u := by unfold mvPolynomialInProof_20; positivity
theorem mvPolynomialLeCard_11 : mvPolynomialInProof_20 𝒯 u ≤ 𝒯.card := (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => (Finset.prod_le_prod₀
  (fun _ _ => by positivity) fun i _ => div_le_one_of_le₀ (norm_le_pi_norm u i) (norm_nonneg _)).trans_eq
    Finset.prod_const_one).trans_eq (nsmul_one _)
theorem intermediateFieldInProof_30 (h : ∀ i, (fun y => θ y i) ∈ D.castGtDet) :
    ∃ (B : ℝ) (e : ℕ), 1 ≤ B ∧ ∀ y ∈ D.X, ‖θ y‖ ≤ B * (1 + ‖y‖) ^ e := by
  choose C c h using fun i => (h i).2
  exact ⟨1 + ∑ i, |C i|, ∑ i, c i, le_add_of_nonneg_right (by positivity), fun y hy =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h i y hy).trans (mul_le_mul (((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
        (le_add_of_nonneg_left zero_le_one)) (pow_le_pow_right₀ (AutomorphicForms.P.logBound_2 y) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))⟩
theorem expLeS {s C B y : ℝ} {e : ℕ} (h : Real.exp (-(C * (1 + y))) ≤ B * (1 + y) ^ e * s) (s0 : 0 ≤ s) (constantZeroImpl : 0 ≤ B)
    (y0Impl : 0 ≤ y) : Real.exp (-((C + e + B) * (1 + y))) ≤ s := by
  refine fin (u := C * (1 + y) + e * y) ?_ s0 constantZeroImpl y0Impl (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  rw [neg_add, Real.exp_add, Real.exp_neg (e * y), mul_inv_le_iff₀ (Real.exp_pos _), Real.exp_nat_mul, mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).trans_le (Real.add_one_le_exp y)) e) constantZeroImpl) s0)
theorem valuationLtOne_3 {C : ℝ} (C0 : 0 < C) (n : ℕ) : ∃ P : ℝ, ∀ x : ℝ, 0 ≤ x → Real.exp (-(x / C)) * (1 + x) ^ n ≤ P := by
  refine ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun x x0 => ?_⟩
  have := Real.pow_div_factorial_le_exp ((1 + x) / C) (by positivity) n
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact this.trans_eq (by ring)
theorem yMembership_9 {a : D.IsCompactIndLinearIndependentYData} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ a.set) : y ∈ D.X := let ⟨_, _, _, _, t⟩ := h; t.1
theorem subgroupEquiv_2 {M : ℕ} {γ : memPts D.n} (h : γ ∈ D.subMembership M) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((L.canonicalHeights D M).1 γ).1 h).1

theorem existsMatrixFinrank (a : D.IsCompactIndLinearIndependentYData) {Θ : (Fin a.m → ℂ) × MatrixMvPolynomialCondition D.n ℂ → κ → ℂ} (h : a.Ext 3 θ 𝒯 Θ)
    (ne : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ C : ℝ, ∀ y ∈ a.set, ∃ s : ℝ, 0 ≤ s ∧ mvPolynomialInProof_20 𝒯 (θ y) ≤ C * Real.exp (-s) ∧ ‖y‖ ≤ C * (1 + s) := by
  obtain ⟨analyticAtGtPolynomial, z, η, hValuePos_3, par⟩ := h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.existsValuationSubringAlgebraMap.1.image_of_continuousOn
    (((L.continuousContinuous D).1 _ (mem_connectedComponentIn D.mem)).1.mono a.existsValuationSubringAlgebraMap.2))
  obtain ⟨ε, ε0, hε⟩ := cS.exists_forall_le' analyticAtGtPolynomial.continuousOn.norm fun p hp => norm_pos_iff.2 (ne p hp)
  choose K hK using fun T : Finset κ => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS
    (f := fun p => ∏ i ∈ T, Θ p i) fun p hp =>
      let ⟨K, t, ht, l⟩ := (Finset.analyticAt_fun_prod T fun i _ =>
        analyticAt_pi_iff.1 (analyticAtGtPolynomial p hp) i).contDiffAt.exists_lipschitzOnWith
      ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨A, A0Impl, hA⟩ := trdegEqCardinal a
  have K0 : 0 ≤ ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card := by positivity
  have c0 : (0 : ℝ) ≤ 𝒯.card := Nat.cast_nonneg _
  refine ⟨A + 𝒯.card + ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card, ?_⟩
  rintro y ⟨t, t0, x, hx, tr⟩
  refine ⟨‖t‖, norm_nonneg _, ?_, (hA t t0 x hx y tr).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  rcases isEmpty_or_nonempty (Fin a.m) with _ | _
  · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
    exact mvPolynomialLeCard_11.trans (by linarith)
  obtain ⟨j, hj⟩ := Finite.exists_max t
  rw [mvPolynomialIdentity_367 ((par x hx).self_of_nhdsWithin (a.existsValuationSubringAlgebraMap.2 hx) _ y (fun j => (neg_lt_zero.2 hValuePos_3).trans_le
    (by simpa using t0 j)) tr), mvPolynomialEqEval_5]
  have q1Impl : ∀ j, ‖ex (I * t j / (2 * (3 : ℕ)))‖ ≤ Real.exp (-t j) := fun j => (normEqExp_6 3 _).trans_le (Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)
    push_cast
    linarith))
  have q2Impl := (q1Impl j).trans (Real.exp_le_exp.2 (neg_le_neg ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i =>
    (Real.norm_of_nonneg (t0 i)).trans_le (hj i))))
  replace q1Impl := fun j => (q1Impl j).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))
  generalize hq : (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q
  simp only [congrFun hq] at q1Impl q2Impl
  have m : (q, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 q1Impl), x, hx, rfl⟩
  have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simpa only [Function.update_of_ne n] using q1Impl i]), x, hx, rfl⟩
  have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
    rcases eq_or_ne i j with rfl | n
    exacts [by simp, by simp [Function.update_of_ne n]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  have := (hK T).dist_le_mul _ m _ m'
  rw [z _ m' T hT ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (d.trans q2Impl) (K T).2)) (pow_pos ε0 _)
    (pow_le_pow_left₀ ε0.le (hε _ m) _)

open MvPolynomial in
theorem sysFull : CanonicalHeightsSubMembership_4 := by
  intro lo sys D κ _ θ 𝒯 b c
  obtain ⟨k, -, full⟩ := b.full
  obtain ⟨C₁, h₁⟩ := lo D 3 𝒯 (fun T => k * T.1.card) (fun T y => ∏ i ∈ T.1, θ y i) c three_pos
    (fun T => (full _ _).2 ⟨∏ i ∈ T.1, X i, by
      simpa using IsHomogeneous.prod T.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i, fun y _ => by simp⟩)
    fun y hy => let ⟨T, a, n⟩ := b.model.aevalIdentity_3 y hy; ⟨⟨T, a⟩, n⟩
  obtain ⟨B, e, B1Impl, hB⟩ := intermediateFieldInProof_30 b.differentiableAtGtTop
  obtain ⟨𝒞, singleMembership, evalEqFderiv, ext⟩ := b.low
  choose! C hC using fun a ha => (ext a ha).elim fun _ h => existsMatrixFinrank a h.1 h.2
  obtain ⟨C₂, h₂⟩ := (singleMembership.image C).bddAbove
  obtain ⟨C₃, h₃⟩ := sys D c
  obtain ⟨E, subalgebraInProof_4, e1, e2, e3Impl⟩ : ∃ E : ℝ, 0 < E ∧ C₁ + (e * Fintype.card κ : ℕ) + B ^ Fintype.card κ ≤ E ∧
      |C₃| * (1 + |C₂|) ≤ E ∧ |C₂| * Real.exp 1 ≤ E := ⟨max 1 (max _ (max _ _)), lt_max_of_lt_left one_pos,
    le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩
  refine ⟨E, subalgebraInProof_4, fun y hy => ⟨(Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right e1 (by positivity)))).trans
    (expLeS (s := mvPolynomialInProof_20 𝒯 (θ y)) ((h₁ y hy).trans ?_) mvPolynomialNonneg (by positivity) (norm_nonneg y)), ?_⟩⟩
  · rw [Finset.sum_coe_sort 𝒯 fun T => ‖∏ i ∈ T, θ y i‖, mvPolynomialEqEval_5, Finset.mul_sum, pow_mul, ← mul_pow]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← mul_div_assoc, le_div_iff₀' (pow_pos (norm_pos_iff.2 (b.model.ne y (yMembership_9 hy))) _)]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (hB y (yMembership_9 hy)) _).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ (AutomorphicForms.P.logBound_2 y))) T.card_le_univ)) (norm_nonneg _)
  obtain ⟨γ, g, a, ha, m⟩ := evalEqFderiv y (yMembership_9 hy)
  obtain ⟨s, s0, s1, s2⟩ := hC a ha _ m
  have l := (h₂ ⟨a, ha, rfl⟩).trans (le_abs_self C₂)
  have := h₃ _ (yMembership_9 m) γ⁻¹ (subgroupEquiv_2 (inv_mem g))
  rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval] at this
  have l2Impl : ‖y‖ / E ≤ 1 + s := (div_le_iff₀' subalgebraInProof_4).2 ((this hy).trans ((mul_le_mul (le_abs_self C₃)
    (show _ ≤ (1 + |C₂|) * (1 + s) by nlinarith [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 1 + s)])
      (by positivity) (abs_nonneg _)).trans ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right e2 (by positivity)))))
  rw [mvPolynomialIdentity_367 ((b.sep y (yMembership_9 hy) _ (yMembership_9 m)).2 ⟨γ, g, rfl⟩)] at s1
  refine s1.trans ((mul_le_mul l (Real.exp_le_exp.2 (show -s ≤ 1 + -(‖y‖ / E) by linarith)) (Real.exp_pos _).le
    (abs_nonneg _)).trans ?_)
  rw [Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right e3Impl (Real.exp_pos _).le

theorem arithmeticActionDistinct {M k : ℕ} (isHomogeneousIdentity : ∀ i, D.subringInProof_4 M k fun y => θ y i) {γ : memPts D.n} (g : γ ∈ D.subMembership M) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    θ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k • θ y := funext fun i => (isHomogeneousIdentity i).2 γ g y hy

theorem intermediateFieldSingleMembership (valuationEqMatrix : BaseExpCondition) (cn : BasisAevalIdentityCondition) : ballInProof_2 := by
  intro D κ _ θ 𝒯 k b isHomogeneousIdentity c
  obtain ⟨B, e, B1Impl, hB⟩ := intermediateFieldInProof_30 b.differentiableAtGtTop
  obtain ⟨𝒞, singleMembership, evalEqFderiv, -⟩ := b.low
  obtain ⟨_, _, grImpl, -⟩ := (cn D).2.2.2.2
  choose C C0 hC using valuationEqMatrix D κ θ 𝒯 b
  choose P hP using fun a => valuationLtOne_3 (C0 a) ((1 + e * 2) * c)
  obtain ⟨E, hE⟩ := (singleMembership.image fun a => C a * (2 * B ^ 2) ^ c * P a).bddAbove
  refine ⟨E, fun y hy => ?_⟩
  obtain ⟨γ, g, a, ha, m⟩ := evalEqFderiv y hy
  refine ⟨γ, g, le_trans ?_ (hE ⟨a, ha, rfl⟩)⟩
  have x := yMembership_9 m
  have i1Impl : ‖θ y‖ ^ 2 * cardEqT D y ^ k = ‖θ (arithmeticAction γ y)‖ ^ 2 * cardEqT D (arithmeticAction γ y) ^ k := by
    rw [arithmeticActionDistinct isHomogeneousIdentity g hy, norm_smul, norm_pow, ← (valuationSubringValuation cn (subgroupEquiv_2 g) hy).2.2]
    ring
  have i2Impl : castSubsemiringDep D θ 𝒯 y = castSubsemiringDep D θ 𝒯 (arithmeticAction γ y) := (mvPolynomialIdentity_367 ((b.sep y hy _ x).2 ⟨γ, g, rfl⟩)).symm
  rw [i1Impl, i2Impl]
  generalize arithmeticAction γ y = y at m x
  have g0Impl := (grImpl y x).1
  have c0 := C0 a
  have i3Impl : 1 + ‖θ y‖ ^ 2 * cardEqT D y ^ k ≤ 2 * (B * (1 + ‖y‖) ^ e) ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ (AutomorphicForms.P.logBound_2 y))))
      ((mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ g0Impl.le (grImpl y x).2.1)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hB y x) 2))
  calc _ ≤ C a * Real.exp (-(‖y‖ / C a)) * ((1 + ‖y‖) * (2 * (B * (1 + ‖y‖) ^ e) ^ 2)) ^ c :=
        mul_le_mul (hC a y m).2 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left i3Impl (by positivity)) c)
          (by positivity) (by positivity)
    _ = C a * (2 * B ^ 2) ^ c * (Real.exp (-(‖y‖ / C a)) * (1 + ‖y‖) ^ ((1 + e * 2) * c)) := by
        generalize 1 + ‖y‖ = w
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hP a _ (norm_nonneg y)) (by positivity)

end PureShimura.Z.idealMvPolynomial_2
