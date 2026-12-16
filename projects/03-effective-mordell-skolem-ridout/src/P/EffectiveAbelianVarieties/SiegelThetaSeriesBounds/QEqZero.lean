import P.EffectiveAbelianVarieties.LevelThetaRelations.VecMulNull
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.ExpLeDet
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.VEqZero

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

private theorem phaseEqOne_4 (b : toLexInProof (Fin g) M) : ‖phaseInProof_2 b‖ = 1 := by
  rw [phaseInProof_2, dotProductEq, normEqOne_5]

private theorem termEqExp_3 (b : V (Fin g)) (l : Fin g → ℤ) : ‖ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * hermiteInProof_6 P fun i => l i + b.1 i)) := by
  rw [norm_mul, termEqExp, normEqExp_2, ← Real.exp_add, hermiteInProof_6, hermiteInProof_2]
  simp [mvPolynomialPolynomial_4, dotProduct, im_sum, mul_add, add_comm]

private theorem inlInrLeExp (e : Bool) (x : Fin g → ℝ) (t : IsRightCarrier g) :
    ‖inlInr_13 e (ofRealIdentity x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖ofRealIdentity x j‖ ≤ Real.exp (∑ i, |x i|) := elimGt_6 (some j) x
  rw [two_mul, Real.exp_add]
  rcases t with (e' | j) | p
  · simp only [inlInr_13]
    split_ifs
    · simpa using one_le_mul_of_one_le_of_one_le h1 h1
    · rw [norm_zero]
      positivity
  · simp only [inlInr_13]
    split_ifs
    · exact (h2 j).trans (le_mul_of_one_le_right (by positivity) h1)
    · rw [norm_zero]
      positivity
  · exact (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) (by positivity))

private theorem MatrixCarrierPhaseData.normLeExp_28 {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : MatrixCarrierPhaseData M R P) (e : Bool)
    (b : toLexInProof (Fin g) M) (t : IsRightCarrier g) :
    ‖inlInrTerm e P.1 P.2 (mvPolynomialEqAeval b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := expLeCard (mvPolynomialEqAeval b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by gcongr)
  have tendstoGtAtTop : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (mvPolynomialEqAeval b).1 i := by
    simp only [mvPolynomialEqAeval]
    push_cast
    field_simp
  have e2 : mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l = ofRealIdentity fun i => l i + (mvPolynomialEqAeval b).1 i := by
    funext i
    simp [mvPolynomialPolynomial_4, ofRealIdentity]
  rw [norm_mul, termEqExp_3, e2]
  refine (mul_le_mul_of_nonneg_right (inlInrLeExp e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((mvPolynomialEqAeval b).1 _)]
  have h3 : 3 * ∑ i, |l i + (mvPolynomialEqAeval b).1 i| ≤ 3 * ((∑ i, (l i + (mvPolynomialEqAeval b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ tendstoGtAtTop]
    nlinarith [sq_nonneg (2 * |l i + (mvPolynomialEqAeval b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (mvPolynomialEqAeval b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le, mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le tendstoGtAtTop.le]

theorem normLePow_6 (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) : ∀ P : MatrixCarrier g, subringMvPolynomial P.1 →
    MatrixCarrierPhaseData M R P → ∀ r t, ‖inlIsRight M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [inlIdentity_12 hP, Pi.smul_apply, norm_smul, phaseEqOne_4, one_mul]
    refine MatrixCarrierPhaseData.normLeExp_28 (P := (P.1, 0)) hM hR ⟨h.phaseInProof_3, fun l => ?_⟩ _ _ _
    have := h.phaseInProof_3 fun i => l i / M
    simp only [hermiteInProof_6, hermiteInProof_2, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero, add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [inrIdentity_4 hP, Pi.smul_apply, norm_smul, phaseEqOne_4, one_mul]
    exact h.normLeExp_28 hM hR _ _ _

private theorem symEqElim (h : subringMvPolynomial Ω) (a c : V (Fin g)) (j : Option (Fin g)) : ex (sym c a) * supportMemIdeal Ω (a + c) j =
    ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) * (j.elim 0 (fun i => inlInrTerm true Ω (mapsToIdentity Ω a) c (.inl (.inr i))) +
      j.elim 1 (ofRealIdentity a.1) * inlInrTerm true Ω (mapsToIdentity Ω a) c (.inl (.inl true))) := by
  have hs t := (summableGtTerm_2 h.2 true (mapsToIdentity Ω a) c t).of_norm
  rw [elimIdentity_2, ← tsum_mul_left]
  simp only [mul_left_comm (ex (sym c a)), symEqTerm h.1, mul_left_comm _ (ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [inlInrTerm, inlInr_13]
  | some i =>
    simp only [Option.elim_some, inlInrTerm]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [inlInr_13, mvPolynomialPolynomial_4, ofRealIdentity, Prod.fst_add, Pi.add_apply, ofReal_add, ite_true]
    ring

private theorem rootIffIdentity_2 (h : subringMvPolynomial P.1) (b : toLexInProof (Fin g) M) :
    expInProof_2 M P.1 P.2 b = phaseInProof_2 b * inlInrTerm true P.1 P.2 (mvPolynomialEqAeval b) (.inl (.inl true)) :=
  congrFun (inrIdentity_4 h b) (.inl (.inl true))

private theorem addEqSum_8 (h : Ω.IsSymm) (a : V (Fin g)) (x : Fin g → ℝ) :
    (hermiteInProof_2 Ω fun i => a.1 i + x i) = hermiteInProof_2 Ω a.1 + hermiteInProof_6 (Ω, mapsToIdentity Ω a) x := by
  have e (i) : (mapsToIdentity Ω a i).im = (Ω.map im *ᵥ a.1) i := by simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change hermiteInProof_2 Ω (a.1 + x) = _
  simp only [hermiteInProof_6, hermiteInProof_2, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem MatrixCarrierReducedPhaseData.sumLeMul_10 (h : MatrixCarrierReducedPhaseData M P) (hM : factorialInProof g ≤ M) (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ hermiteInProof_6 P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have prodEqMul : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (hermiteInProof_6 P fun i => c * n i) =
      c ^ 2 * hermiteInProof_2 P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change hermiteInProof_6 P (c • fun i => (n i : ℝ)) = _
    simp only [hermiteInProof_6, hermiteInProof_2, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.aevalEqZero_3 fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize hermiteInProof_2 P.1 (fun i => n i) = y at k a ⊢
  have y0Impl : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have k2Impl := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at k2Impl
  have k3 := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have k4 : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right k4 y0Impl]

theorem MatrixCarrierReducedPhaseData.normBoundInProof_2 (h : MatrixCarrierReducedPhaseData M P) (hM : factorialInProof g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖expInProof_2 M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have mvPowerSeriesPderiv : subringMvPolynomial Ω := h.reduced.pNeEval
  have hM0Impl : M ≠ 0 := ((show 0 < factorialInProof g by unfold factorialInProof; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  obtain ⟨a, rfl⟩ : ∃ a, mapsToIdentity Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk hM0Impl
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : toLexInProof (Fin g) M => ‖expInProof_2 M Ω (mapsToIdentity Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := expConditionEqAdd hM0Impl a 0
  have one : ExpCondition fun _ : Fin g → ℝ => 1 := elimGt_6 none
  have e := hu Ω _ _ h.reduced.aevalEqZero_3 one
  have hs := h.reduced.aevalEqZero_3.summableGtLog_4 one hM0Impl a.2 a.1
  simp only [hermiteInProof_3, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * hermiteInProof_2 Ω a.1)) with hG
  have EvalEvalCondition : 0 < G := Real.exp_pos _
  have up (c : toLexInProof (Fin g) M) : ‖hermiteInProof_4 Ω (a + mvPolynomialEqAeval c) fun _ => 1‖ = G * ‖expInProof_2 M Ω (mapsToIdentity Ω a) c‖ := by
    have k := congrArg norm (symEqElim mvPowerSeriesPderiv a (mvPolynomialEqAeval c) none)
    rw [elimIdentity_12, norm_mul, normEqOne_5, one_mul] at k
    rw [rootIffIdentity_2 (P := (Ω, mapsToIdentity Ω a)) mvPowerSeriesPderiv, norm_mul, phaseEqOne_4, one_mul]
    refine k.trans ?_
    simp [normEqExp_2, hG, mapsToIdentity, hermiteInProof_2, ofRealIdentity, dotProduct, mulVec, im_sum]
  have primrecGtUnpair : ‖∑' n : Fin g → ℤ, hermiteInProof_5 Ω a.2 fun i => a.1 i + M * n i‖ ≤ G * ‖expInProof_2 M Ω (mapsToIdentity Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) EvalEvalCondition.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := expLeCard (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have wittVector := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else hermiteInProof_5 Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have k1Impl : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have k2Impl := h.sumLeMul_10 hM n
      have k3 := mul_le_mul_of_nonneg_left k1Impl (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [normEqExp_3, addEqSum_8 mvPowerSeriesPderiv.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) k2Impl)]
  have u4 : Real.exp (-(2 * g + 1)) * 4 ^ g ≤ 1 / 2 := by
    have k : (2 : ℝ) ^ (2 * g + 1) ≤ Real.exp 1 ^ (2 * g + 1) :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    rw [Real.exp_one_pow, pow_succ, pow_mul] at k
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    norm_num at k ⊢
    linarith
  rw [hs.tsum_eq_add_tsum_ite 0] at primrecGtUnpair
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at primrecGtUnpair
  have hNLeT_2 := (norm_le_add_norm_add _ _).trans (add_le_add primrecGtUnpair (wittVector.trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))))
  rw [normEqExp_3, ← hG, mul_assoc] at hNLeT_2
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 EvalEvalCondition.le]) EvalEvalCondition

theorem MatrixIsSymmHermiteHermiteData.qEqZero_3 (h : MatrixIsSymmHermiteHermiteData P.1) (hM : factorialInProof g ≤ M) (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => elimInProof_22 M (P + t • Q) (.inl b)) (c * elimInProof_22 M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => elimInProof_22 M (P + t • Q) (.inr b)) (d * elimInProof_22 M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have mvPowerSeriesPderiv : subringMvPolynomial Ω := h.pNeEval
  have phase (b : toLexInProof (Fin g) M) : phaseInProof_2 b ≠ 0 := valueNeZero_7 _
  obtain rfl : D = 0 := h.vEqZero_2 hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => expInProof M (Ω + t • D) b) (c * expInProof M Ω b) 0 := hc b
    simp only [fun t : ℂ => mulIdentity_20 (mvPowerSeriesPderiv.1.add (hQ.smul t)) b,
      mulIdentity_20 mvPowerSeriesPderiv.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (phaseInProof_2 b)⁻¹
  obtain ⟨E, hE⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  obtain ⟨a, rfl⟩ : ∃ a, mapsToIdentity Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, hJImpl⟩ := h.expLeDet hM a
  have hW : (detInProof Ω fun i => a + mvPolynomialEqAeval (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at hJImpl
    exact hJImpl.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j => j.elim (-(d / (2 * Real.pi * I) + ofRealIdentity a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (valueNeZero_7 (sym (mvPolynomialEqAeval (J i)) a)) <| by
      have k := hd (J i)
      simp only [elimInProof_22, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero] at k
      have e := k.unique (hasDerivAtGtInr (P := (Ω, mapsToIdentity Ω a)) mvPowerSeriesPderiv (J i) w)
      simp only [rootIffIdentity_2 (P := (Ω, mapsToIdentity Ω a)) mvPowerSeriesPderiv, inrIdentity_4 (P := (Ω, mapsToIdentity Ω a)) mvPowerSeriesPderiv, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (phaseInProof_2 (J i)), mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, symEqElim mvPowerSeriesPderiv]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none, Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (ofRealIdentity a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end ExplicitAbelianVarieties
