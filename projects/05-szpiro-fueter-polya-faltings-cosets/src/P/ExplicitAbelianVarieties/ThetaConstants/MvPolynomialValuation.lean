import P.ExplicitAbelianVarieties.ThetaConstants.NeIffEvenTwo
import P.ExplicitAbelianVarieties.ThetaConstants.ExpLeDet

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem matrixCondition_15 : MatrixCondition_16 := by
  intro g R Ω hR h a j
  have R1Impl : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  obtain ⟨s, b⟩ := expLeCard_3 (t := 2 / R) (by positivity) a.1
  refine (tsum_of_norm_bounded (s.mul_left (R * Real.exp g)).hasSum fun l => ?_).trans ?_
  · change ‖j.elim 1 (mvPolynomialPolynomial_4 a l) * term Ω a l‖ ≤ _
    have q := h fun i => l i + a.1 i
    have e : ∀ i, mvPolynomialPolynomial_4 a l i = ((l i + a.1 i : ℝ) : ℂ) := fun i => by simp [mvPolynomialPolynomial_4]
    simp only [add_comm (a.1 _)]
    rw [norm_mul, termEqExp]
    obtain ⟨x, hx⟩ : ∃ x : Fin g → ℝ, ∀ i, l i + a.1 i = x i := ⟨_, fun _ => rfl⟩
    simp only [hx] at q e ⊢
    have n : 0 ≤ 1 / R * ∑ i, |x i| := by positivity
    have w : ‖j.elim 1 (mvPolynomialPolynomial_4 a l)‖ ≤ R * Real.exp (1 / R * ∑ i, |x i|) := by
      cases j with
      | none => exact norm_one.trans_le (one_le_mul_of_one_le_of_one_le R1Impl (Real.one_le_exp n))
      | some i =>
        rw [Option.elim_some, e, norm_real, Real.norm_eq_abs, ← inv_mul_le_iff₀ (by
          positivity), inv_eq_one_div]
        refine .trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        gcongr
        exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i)
    have d : ∑ i, |x i| - g * (1 / 4) ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_le_sum (s := .univ) fun i _ =>
        show |x i| - 1 / 4 ≤ x i * x i by
        nlinarith [sq_nonneg (|x i| - 1 / 2), abs_mul_abs_self (x i)]
    have z : 0 ≤ 1 / R * (x ⬝ᵥ x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have u : 1 / R * (g : ℝ) ≤ g :=
      mul_le_of_le_one_left g.cast_nonneg (div_le_one_of_le₀ R1Impl (by positivity))
    refine (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_one_div 2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left d (by
      positivity : (0 : ℝ) ≤ 1 / R), g.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (z.trans q)]
  · rw [tsum_mul_left, pow_succ']
    rw [div_div_cancel₀ two_ne_zero, Fintype.card_fin] at b
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [← Real.exp_one_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]) g) (by positivity) (by positivity)

theorem MatrixIsSymmHermiteHermiteData.normLeFactorial (h : MatrixIsSymmHermiteHermiteData Ω) {a : FinInProof (Fin g)}
    (ha : ArithmeticActionToGrpCondition 2 a (nNeValuation 4 (1, 0))) :
    ‖expInProof_6 Ω a‖ ≤ 12 ^ (2 * (g + 1).factorial * g) *
      Real.exp (-(Real.pi / (32 * (g + 1).factorial) * hermiteInProof Ω)) := by
  obtain ⟨k, hk⟩ := ha
  have := h.aevalEqZero_3.inrBound_2 (elimGt_6 none) a fun l => h.factorialBound_17 fun i => by
    have e := congrFun (congrArg Prod.fst hk) i
    simp only [nNeValuation, explicitBounds_2, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.one_apply,
      Int.cast_one, Nat.cast_ofNat] at e
    rcases le_or_gt 0 (k.1 i + 2 * l i) with c | c
    · have : (0 : ℝ) ≤ k.1 i + 2 * l i := by exact_mod_cast c
      exact le_abs.2 (.inl (by linarith))
    · have : (k.1 i + 2 * l i : ℝ) + 1 ≤ 0 := by exact_mod_cast c
      exact le_abs.2 (.inr (by linarith))
  rw [← elimIdentity_24, elimIdentity_6 h.symm, Fintype.card_fin] at this
  convert this using 4
  ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem oneLeT_2 (h : IsSymmPosDefCondition Ω) {t : ℝ} (k : ∀ a,
    ‖expInProof_6 Ω a‖ ≤ t) :
    1 ≤ t := by
  have e := expIdentity_63 h 0
  have z : explicitBounds_53 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [explicitBounds_53]
  simp only [expInProof_73, valueEqZero_164, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, expEqOne, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := iocInProof_2 0) (f := fun x =>
    expInProof_6 Ω (0, x))
    (by simp [volumeEqOne]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, volumeEqOne] using this

private theorem normLeT_2 (h : IsSymmPosDefCondition Ω) :
    ∃ t : ℝ, ∀ a, ‖expInProof_6 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := valuationLtOne_12 h.2
  simp only [← elimIdentity_6 h.1, elimIdentity_24]
  exact ⟨_, fun a => k.inrBound_2 (elimGt_6 none) a (m := 0) fun l => by
    simpa [hermiteInProof_2] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem actionEqY_2 (h : IsSymmPosDefCondition Ω) :
    ∃ W, ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W ∧ IsSymmPosDefCondition W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    MatrixSizeFormHermiteData (W.map im) ∧ ∀ c, ∃ a, ‖expInProof_6 W c‖ = ‖expInProof_6 Ω a‖ := by
  obtain ⟨U, hU⟩ := existsMatrix_6 h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := MatrixTranslateIsSymmPhaseCases.rotate Ω _ u
  have n₁ := normIdentity_59 h _ u
  have e : matrixInProof_232 U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [matrixInProof_232, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map
    (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.pNeEval h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := MatrixTranslateIsSymmPhaseCases.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.pNeEval h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := normIdentity_63 h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem sNeFractionalIdeal (h : IsSymmPosDefCondition Ω) : ∃ W, MatrixIsSymmHermiteHermiteData W ∧ ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W := by
  obtain ⟨t, ht⟩ := normLeT_2 h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖expInProof_6 Ω a‖ ^ 4 ≤ 2 ^ k :=
    fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := oneLeT_2 h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, torsionPoints_2, n⟩ := actionEqY_2 h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, torsionPoints_2⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((MatrixTranslateIsSymmPhaseCases.invert W i).pNeEval hW) fun c => by
      obtain ⟨a, ha⟩ := matrixEqNorm_3 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), valuePos_46 hW i]
      have := hk b
      rw [show ‖expInProof_6 (matrixInProof_116 i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖expInProof_6 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (expInProof_6 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (MatrixTranslateIsSymmPhaseCases.invert W i)).trans s'⟩

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

open Matrix Complex

theorem cardLtFactorial (g : ℕ) :
    4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (factorialInProof g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (factorialInProof g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [factorialInProof, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by
    positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have g0Impl : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem factorialMatrix (g : ℕ) : MatrixReduceRelationPhaseData (factorialInProof g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | MatrixIsSymmHermiteHermiteData Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = hermiteInProof Ω := by simp [trace, hermiteInProof]
  refine ⟨fun Ω h => h.pNeEval, fun Ω h => sNeFractionalIdeal h, fun Ω h x => ?_, fun r =>
    ⟨_, isCompactBound g r, fun Ω h => h.1.pNeEval, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.normBoundInProof_2 le_rfl, ⟨1 / (2 * (factorialInProof g : ℝ) ^ g), _, _, _, ?_,
      cardLtFactorial g, fun Ω h => ⟨fun a => ?_, nNeValuation 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.normLeFactorial ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z hZImpl k => h.vEqZero_2 le_rfl hZImpl k⟩
  · have := h.aevalEqZero_3 x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [hermiteInProof_2, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold factorialInProof
    positivity
  · refine (h.expLeDet le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold factorialInProof; positivity)]

theorem mvPolynomialValuation : NumberFieldFinrankCondition :=
  ⟨factorialInProof, fun g => 4 * (g + 1).factorial, by
    unfold factorialInProof; fun_prop, by fun_prop, fun g =>
    ⟨by unfold factorialInProof; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by
      omega)) _, by positivity,
      _, factorialMatrix g⟩⟩

end ExplicitAbelianVarieties
