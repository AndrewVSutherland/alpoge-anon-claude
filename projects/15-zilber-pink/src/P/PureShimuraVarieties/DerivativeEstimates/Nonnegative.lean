import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.DerivativeEstimates.AevalEqZero
import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.hasSumTerm
open PureShimura PureShimura.Dt Matrix Complex Metric K Function
open AutomorphicForms.Y (subringExt_2 mulIdentity_6)
open SiegelModularVarieties (ex)
variable {D : Dt} {R b c j k m : ℕ} {F : ℕ → ℕ} {t : Fin m → ℝ}

instance instMulIdentity_3 {g : submoduleCompletion F} {B : ContainsSpecialLinearImpl R} : mulIdentity (monoMvPolynomial g B) (F^[j] R) j := ⟨le_rfl⟩
theorem nonnegativeInProof (g : submoduleCompletion F) (s : mvPowerSeries_3 D R) {t : ℕ} (k : ℕ) {j : ℕ} [h : mulIdentity (monoMvPolynomial g s.1) t j] (l : j ≤ k := by decide) : t ≤ F^[k] R :=
  subgroupEquivEval (monoMvPolynomial g s.1) t k l
section
variable {E : Type} [SeminormedAddGroup E] {y : E}
theorem expBound_136 : natDegreeNeEval_2 b y ≤ Real.exp (b * b * (1 + ‖y‖)) := by
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * (1 + ‖y‖))]) b
theorem expBound_92 (h : 1 ≤ b) : natDegreeNeEval_2 b y ≤ ((2 * b * b) ^ b : ℕ) * Real.exp ((1 + ‖y‖) / 2) := by
  have : (0 : ℝ) < b := Nat.cast_pos.2 h
  rw [show (1 + ‖y‖) / 2 = b * ((1 + ‖y‖) / (2 * b)) by field_simp, Real.exp_nat_mul, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))) b
  push_cast
  field_simp
end
theorem polynomialNatDegreeLinearLe {p q : ℕ} (h : 0 < q) (a : p ≤ R) (a' : q ≤ R) : IsAlgebraicSubringCondition R ((p : ℚ) / q) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (-p : ℤ), fun e => ?_, Polynomial.natDegree_linear_le.trans (by omega), fun i => ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp [mul_div_cancel₀, this]

def castIdentity (z : Fin m → ℂ) (j : Fin m) : ℂ := ex (z j / 6)
theorem castIdentityEqExp (z : Fin m → ℂ) (j : Fin m) : ‖castIdentity z j‖ = Real.exp (-(Real.pi / 3 * (z j).im)) := by
  rw [castIdentity, ex, norm_exp]
  simp
  ring
theorem castIdentityClosedBall {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) : castIdentity z ∈ closedBall (0 : Fin m → ℂ) (1 + 1 / b) :=
  mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (castIdentityEqExp z j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h j; positivity)))).trans (le_add_of_nonneg_right (by positivity)))
theorem normGt_3 (t : Fin m → ℝ) : ‖fun j => I * t j‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by simpa using norm_le_pi_norm t j
theorem aLeExp_2 {A W : ℝ} (t0 : ∀ j, 0 ≤ t j) (h0 : A ≤ W) (h : ∀ j, A ≤ W * Real.exp (-t j)) : A ≤ W * Real.exp (-‖t‖) := by
  cases isEmpty_or_nonempty (Fin m)
  · simpa [Subsingleton.elim t 0] using h0
  · obtain ⟨j, u⟩ := Finite.exists_max t
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (u i))
      ((le_abs_self _).trans (norm_le_pi_norm t j)) ▸ h j
theorem padicAlgCl_2 {a : D.IsCompactIndLinearIndependentYData} (n : addSubgroupLam R b a) {x} (hx : x ∈ a.K) {z : Fin a.m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    ‖D.castGt (D.e2 (a.subringExt z)) x‖ ≤ natDegreeNeEval_2 b z ∧ 1 ≤ natDegreeNeEval_2 b z * ‖D.castGt (D.e2 (a.subringExt z)) x‖ :=
  let ⟨_, _, _, u⟩ := n.tr x hx z fun j => (neg_nonpos.2 (by positivity)).trans (h j); u
theorem powBoundInProof_11 {A u v : ℝ} (h : 1 ≤ u * v) (a : 0 ≤ A) : A ≤ A * v ^ k * u ^ k :=
  (le_mul_of_one_le_right a (one_le_pow₀ h (n := k))).trans_eq (by ring)

theorem normEqCastGt (auImpl : N.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) {a : D.IsCompactIndLinearIndependentYData} (n : addSubgroupLam R b a) (b1Impl : 1 ≤ b) (l : (b * (1 + 4)) ^ b ≤ c) {x} (hx : x ∈ a.K)
    {f} (h : D.subringInProof_4 3 k f) {s : ℝ} (u : ∀ y ∈ Bl D c, ‖f y‖ ≤ s) : ∃ Θ : (Fin a.m → ℂ) → ℂ, DifferentiableOn ℂ Θ (closedBall 0 (1 + 1 / b)) ∧
      (∀ q ∈ closedBall 0 (1 + 1 / b : ℝ), ‖Θ q‖ ≤ s * c ^ k ∧ (AutomorphicForms.LinearIndependentEvalCondition D k f → (∃ j, q j = 0) → Θ q = 0)) ∧
      ∀ z y, (∀ j, 0 ≤ (z j).im) → D.subringInProof_7 (a.subringExt z) x y → ‖f y‖ = ‖Θ (castIdentity z)‖ * ‖D.castGt (D.e2 (a.subringExt z)) x‖ ^ k := by
  have tr := n.tr x hx
  have hOneBound_26 : (1 / b : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 b1Impl) b.cast_nonneg
  have hValuePos_3 : (0 : ℝ) ≤ 1 / b := by positivity
  generalize (1 / b : ℝ) = η at *
  obtain ⟨x', t', -⟩ := tr (fun _ => -(I * η)) fun j => by simp
  have X := a.existsValuationSubringAlgebraMap.2 hx
  obtain ⟨η', e0, O, -, o, -, H⟩ := matrixInProof_30 D 3 a {x'} three_pos isCompact_singleton (Set.singleton_subset_iff.2 t'.1)
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  replace o : D.co D.y₀ x' ∈ O := o ⟨x', rfl, rfl⟩
  obtain ⟨j0Impl, subIffAsIdeal, -⟩ := (cn D).1 _ (subringExt_2 auImpl a _) x X x' t'
  obtain ⟨ρ, e⟩ : ∃ ρ, ρ = Real.exp (Real.pi / 3 * η) := ⟨_, rfl⟩
  have r : 1 + η ≤ ρ := by nlinarith [Real.add_one_le_exp (Real.pi / 3 * η), Real.pi_gt_three]
  have tendstoGtAtTop : 0 < ρ := by linarith
  have mp : ∀ q ∈ closedBall (0 : Fin a.m → ℂ) ρ, ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η' / (3 : ℕ))) ×ˢ O :=
    fun q m => ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg tendstoGtAtTop.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 m) tendstoGtAtTop.le) (Real.one_lt_exp_iff.2 (by positivity))), o⟩
  obtain ⟨T, eT⟩ : ∃ T : (Fin a.m → ℂ) → ℂ, T = fun q => Θ ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') / D.castGt (D.e2 (a.subringExt fun _ => -(I * η))) x ^ k := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ T (closedBall 0 ρ) := eT ▸ commuteInProof.differentiableOnGt_6 (a1.differentiableOn.comp (by fun_prop) mp) _
  have key : ∀ z y, (∀ j, -η ≤ (z j).im) → D.subringInProof_7 (a.subringExt z) x y → ‖f y‖ = ‖T (castIdentity z)‖ * ‖D.castGt (D.e2 (a.subringExt z)) x‖ ^ k := fun z y hz t => by
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + fun _ => -(I * η) := ⟨_, (sub_add_cancel _ _).symm⟩
    have e1 := (auImpl D).2.1 a z fun _ => -(I * η)
    have e2 : (ρ : ℂ)⁻¹ • castIdentity (z + fun _ => -(I * η)) = fun j => ex (z j / (2 * (3 : ℕ))) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, e, ofReal_exp, ← exp_neg, castIdentity, ex, ex, ← exp_add, Pi.add_apply]
      congr 1
      push_cast
      linear_combination (-(Real.pi / 3) * η) * I_sq
    rw [← a2 x' t'.1 o z y (fun j => by have := hz j; simp at this; linarith)
      ((mulIdentity_6 auImpl X (subringExt_2 auImpl a _) t' (subringExt_2 auImpl a z)).2 (e1 ▸ t)), ← norm_pow, ← norm_mul, e1, subIffAsIdeal, eT]
    simp only [e2]
    congr 1
    rw [mul_pow]
    field_simp
  have valuationLePow := commuteInProof.isLocallyConstantInProof tendstoGtAtTop d (S := s * c ^ k) fun w hw => by
    obtain ⟨z, ez⟩ : ∃ z : Fin a.m → ℂ, z = fun j => (3 / Real.pi * arg (w j) : ℝ) - I * η := ⟨_, rfl⟩
    have im : ∀ j, -η ≤ (z j).im := fun j => by rw [ez]; simp only [sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub, le_refl]
    have nz : ‖z‖ ≤ (4 : ℕ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [ez]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg hValuePos_3, norm_mul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (abs_arg_le_pi (w j)) (by positivity : 0 ≤ 3 / Real.pi)
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
      rw [Real.norm_eq_abs, Nat.cast_ofNat]
      linarith
    have vAddRingChar : castIdentity z = w := funext fun j => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← norm_mul_exp_arg_mul_I (w j), hw, e, ofReal_exp, ← exp_add, castIdentity, ex, ez]
      congr 1
      push_cast
      have i : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination (-(Real.pi / 3) * η) * I_sq + (arg (w j) * I) * i
    obtain ⟨y, t, y1Impl, -, hRLeY⟩ := tr z im
    have p := powBoundInProof_53 nz l
    refine (powBoundInProof_11 (k := k) (hRLeY.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [← vAddRingChar, ← key z y im t]
    exact mul_le_mul_of_nonneg_right (u y ⟨t.1, y1Impl.trans p⟩) (by positivity)
  have constantCoeffEqAdd := closedBall_subset_closedBall (x := (0 : Fin a.m → ℂ)) r
  exact ⟨T, d.mono constantCoeffEqAdd, fun q m => ⟨valuationLePow q (constantCoeffEqAdd m), fun v ⟨j, w⟩ => by rw [eT]; simp only [a3 v _ (mp q (constantCoeffEqAdd m)) ⟨j, by simp [w]⟩, zero_div]⟩,
    fun z y v => key z y fun j => (neg_nonpos.2 hValuePos_3).trans (v j)⟩

end PureShimuraBounds.SiegelSetBounds.hasSumTerm
