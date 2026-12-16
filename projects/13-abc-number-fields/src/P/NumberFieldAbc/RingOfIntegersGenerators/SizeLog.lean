import P.NumberFieldAbc.RingOfIntegersGenerators.Add
import P.NumberFieldAbc.RingOfIntegersGenerators.HuFractionalIdeal

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial DegreeOfOneDegreeOfZeroTheory

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem valueNonneg_250 : 0 ≤ cfInProof F := by
  unfold cfInProof
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp (valueNonneg_250 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem oneBound_57 : 1 ≤ logInProof_4 F := by
  unfold logInProof_4
  have h6Impl : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * finrankExp F) :=
    Real.log_le_log (by norm_num) (by linarith [unfoldFinrankLe F])
  linarith [valueNonneg_250 F]

private theorem finrankLeExpLog : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ expLog F := by
  unfold expLog
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h8Impl : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h8Impl (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem houseBound_31 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem numberFieldLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem differentIdealNeHouse_2 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logInProof_4 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have hNeInProof : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (cfInProof F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold cfInProof
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, hbal_2⟩ := hnormValuePos F _ (fun _ => Real.exp (cfInProof F)) hNeInProof
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := unfoldFinrankLe F
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp (valueNonneg_250 F)
  have hlowImpl : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (hbal_2 w).1
    have h2 : 1 ≤ finrankExp F * Real.exp (cfInProof F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hlowImpl (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine numberFieldLeR fun w => (hbal_2 w).2.trans (le_of_eq ?_)
    unfold logInProof_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine numberFieldLeR fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hlowImpl w)

end Field

section ExpHalfOneLeFloorIffTheory

private theorem finsuppAntidiagLeCard (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

private theorem expBound_113 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have hL0Impl : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have hPowEqPowLePowRight_3 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have hExpEqBy_14 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h8Impl : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hOrderBound : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hExpIdentity_58 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have hExpIdentity_59 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hExpIdentity_77 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h8Impl, hOrderBound]
  have hinImpl : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Impl, mul_nonneg (sq_nonneg (a : ℝ)) hL0Impl, hL0Impl])
    have e3Impl : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have e5 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, e3Impl, e4, e5]
  have coefficientNormInProof : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul hinImpl (mul_le_mul_of_nonneg_left hExpIdentity_58 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha hL0Impl, mul_nonneg (sq_nonneg (a : ℝ)) hL0Impl, hL0Impl]
  have hEb : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul hExpIdentity_59
        (mul_le_mul_of_nonneg_left hExpIdentity_58 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set MatrixMulApplyCondition := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with expInProof_165
  have hFinsuppAntidiag : 0 ≤ MatrixMulApplyCondition := by positivity
  have dirInProof_12 : D * MatrixMulApplyCondition + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have hMap_3 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Impl, mul_nonneg (sq_nonneg (a : ℝ)) hL0Impl, hL0Impl])))
    calc D * MatrixMulApplyCondition ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD hEb hFinsuppAntidiag (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← hMap_3]; ring
  have hT2Impl : N * (Real.exp r * ((D * MatrixMulApplyCondition + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * MatrixMulApplyCondition + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul dirInProof_12 (mul_le_mul_of_nonneg_left hExpIdentity_77 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ coefficientNormInProof hT2Impl
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha hL0Impl, mul_nonneg (sq_nonneg (a : ℝ)) hL0Impl, hL0Impl]

end ExpHalfOneLeFloorIffTheory

theorem sizeLog : ArithmeticAllDegreesFormCondition_31 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P matrixInProof_954 hle
  classical
  obtain ⟨hValueNonneg_25, hMulBound_27, hΛ⟩ := hP.size
  have hs := hP.normLeHeight
  have differentiableOnEqExp : 0 ≤ Real.log (expLog F) := by unfold expLog; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLogEqBy_23 : logInProof_4 F ≤ Λ := by linarith
  have realInProof_47 : 1 ≤ Λ := (oneBound_57 F).trans hLogEqBy_23
  have hDegree : (r : ℝ) ≤ Λ := by linarith [oneBound_57 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (finrankLeExpLog F).trans ?_
    calc expLog F = Real.exp (Real.log (expLog F)) :=
          (Real.exp_log (by unfold expLog; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [oneBound_57 F])
  obtain ⟨δ, hByIdentity_23, hMvPolynomialDistinct_6, hMinLeRightIdentity, hAlgOfSizeIdentity_3⟩ := differentIdealNeHouse_2 F
  have hHouseEqExpLeExp_2 : house (δ : F) ≤ Real.exp Λ := hMinLeRightIdentity.trans (Real.exp_le_exp.2 hLogEqBy_23)
  choose RangeIsAlgClosedCondition finsuppAntidiagInProof_2 finsuppAntidiagInProof using hD F r s ℓ Λ δ hP hByIdentity_23 hHouseEqExpLeExp_2
  have hsurj : Function.Surjective (valueImpl s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ hMvPolynomialDistinct_6 hsurj (fun i => ⟨RangeIsAlgClosedCondition i, finsuppAntidiagInProof_2 i⟩) P matrixInProof_954
  obtain ⟨κ, hFinsuppAntidiag_2, hLogFactorial⟩ := hK F r s ℓ Λ hP
  have hValueNonneg_22 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ evalEqZero_4 s := hFinsuppAntidiag_2 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← hFinsuppAntidiag_2] at hmem
  obtain ⟨q, hq⟩ := existsMvPolynomial_3 s κ hValueNonneg_22 a P hmem
  have hAddStrictBound_2 : δ ^ a ≠ 0 := pow_ne_zero _ hMvPolynomialDistinct_6
  choose c hc using fun f => huFractionalIdeal F (q f) (δ ^ a) hAddStrictBound_2
  obtain ⟨ofRealMulVec, hxr⟩ : ∃ ofRealMulVec : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, ofRealMulVec f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have hFinrankExpEqBy : finrankExp F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 hLogEqBy_23)
    unfold logInProof_4
    rw [Real.exp_add, Real.exp_log (by linarith [unfoldFinrankLe F])]
    have := Real.one_le_exp (valueNonneg_250 F)
    nlinarith [unfoldFinrankLe F]
  have hHouseEqBy_11 : ∀ f, house ((ofRealMulVec f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have hHouseEqBy_10 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) hHouseEqExpLeExp_2 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply numberFieldLeR
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ finrankExp F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul hFinrankExpEqBy ((houseBound_31 w _).trans hHouseEqBy_10) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have hMulLeOne_3 : ∀ j, DegreeCoeffCondition 1 (mvPolynomialInProof_25 s (κ j)) 0 := fun j => by
    simpa [hValueNonneg_22 j] using mvPolynomialAeval_19 s (κ j)
  have hOneLeMul_2 : ∀ f : Fin a → Fin (4 ^ r), DegreeCoeffCondition a (mvPolynomialInProof_25 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (DegreeCoeffCondition.prodMemCard_2 Finset.univ (α := fun k => mvPolynomialInProof_25 s (κ (f k)))
      (β := fun k => mvPolynomialInProof_25 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => hMulLeOne_3 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [prodIdentity_11]
  obtain ⟨specCommRingCat_9, hValueNonneg_4⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * mvPolynomialInProof_25 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hValueNonneg_21 : DegreeCoeffCondition a specCommRingCat_9 0 := by
    have h := DegreeCoeffCondition.mprInProof Finset.univ (fun f _ => DegreeCoeffCondition.polynomialNatAbs (c f) (hOneLeMul_2 f))
    simpa [← hValueNonneg_4] using h
  have hsplit : (∑ f, C (q f) * mvPolynomialInProof_25 s (∏ k, κ (f k))) =
      ∑ f, C (ofRealMulVec f) * mvPolynomialInProof_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9 := by
    rw [hValueNonneg_4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have hmainImpl : DegreeCoeffCondition (a + 1) (mvPolynomialInProof_25 s P)
      (∑ f, C (ofRealMulVec f) * mvPolynomialInProof_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9) :=
    hsplit ▸ hq
  have hhom := sumMemFinsuppAntidiag hValueNonneg_21
  have hMvPolynomialIdentity_67 : ∀ i, DegreeCoeffCondition 1 (mvPolynomialInProof_25 s (RangeIsAlgClosedCondition i)) 0 := fun i => by
    refine DegreeCoeffCondition.trans' (DegreeCoeffCondition.mono (finsuppAntidiagInProof_2 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      DegreeCoeffCondition (a + 1) (mvPolynomialInProof_25 s (∏ i, RangeIsAlgClosedCondition i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      DegreeCoeffCondition a (mvPolynomialInProof_25 s (∏ i, RangeIsAlgClosedCondition i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := DegreeCoeffCondition.prodMemCard_2 Finset.univ (α := fun i => mvPolynomialInProof_25 s (RangeIsAlgClosedCondition i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => finsuppAntidiagInProof_2 i) (fun i _ => hMvPolynomialIdentity_67 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [mvPolynomialIdentity_92, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCondition ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨ofRealIdentity, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 ofRealIdentity hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose Lx hOneLeLog hliftInProof_3 using fun f => hlift (ofRealMulVec f)
  choose Le hLe hliftCoeff using fun μ : Fin r →₀ ℕ => hlift (specCommRingCat_9.coeff μ)
  have hmulN : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCondition ℓ k P B →
      DegreeOfCoeffCondition ℓ k' P' B' →
      DegreeOfCoeffCondition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have hKle : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCondition ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := DegreeOfCoeffCondition.prodMemCard_2 hmulN Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => hLogFactorial (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, Lx f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, RangeIsAlgClosedCondition i ^ μ i, ?_, ?_⟩
  · have h1 : DegreeCoeffCondition (a + 1) (mvPolynomialInProof_25 s (∑ f, Lx f * ∏ k, κ (f k)))
        (∑ f, C (ofRealMulVec f) * mvPolynomialInProof_25 s (∏ k, κ (f k))) := by
      rw [mvPolynomialIdentity_104]
      refine DegreeCoeffCondition.mprInProof _ fun f _ => ?_
      rw [mulIdentity_143]
      have h := DegreeCoeffCondition.mul (m := 0) (k := a) (α := mvPolynomialInProof_25 s (Lx f)) (β := C (ofRealMulVec f))
        (by simpa [hliftInProof_3 f] using mvPolynomialAeval_19 s (Lx f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (hOneLeMul_2 f)
      rwa [zero_add] at h
    have h2 : DegreeCoeffCondition (a + 1) (mvPolynomialInProof_25 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        RangeIsAlgClosedCondition i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (specCommRingCat_9.coeff μ)) := by
      rw [mvPolynomialIdentity_104, Finset.mul_sum]
      refine DegreeCoeffCondition.mprInProof _ fun μ hμ => ?_
      rw [mulIdentity_143]
      have h := DegreeCoeffCondition.mul (m := 0) (k := a) (α := mvPolynomialInProof_25 s (Le μ)) (β := C (specCommRingCat_9.coeff μ))
        (by simpa [hliftCoeff μ] using mvPolynomialAeval_19 s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := DegreeCoeffCondition.polynomialNatAbs (δ ^ a) (DegreeCoeffCondition.symm' hhom)
    have h4 := DegreeCoeffCondition.add h1 (DegreeCoeffCondition.trans' h2 h3)
    rw [← addIdentity_76] at h4
    exact DegreeCoeffCondition.trans' h4 (DegreeCoeffCondition.symm' hmainImpl)
  · have coefficientNormInProof : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCondition ℓ (4 * a + 1) (Lx f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := hmulN 1 (a * 2) _ _ _ _ (hOneLeLog f) (hKle f)
      refine DegreeOfCoeffCondition.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hHouseEqBy_11 f
    have hS1 := DegreeOfCoeffCondition.mprInProof Finset.univ (fun f _ => coefficientNormInProof f)
    have hcoefImpl : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((specCommRingCat_9.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have hdegImpl : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := hmainImpl μ (by omega)
      have hc' : (mvPolynomialInProof_25 s P).coeff μ =
          ∑ f, ofRealMulVec f * (mvPolynomialInProof_25 s (∏ k, κ (f k))).coeff μ + δ ^ a * specCommRingCat_9.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have hMvPolynomialIdentity_17 : (δ : F) ≠ 0 := by exact_mod_cast hMvPolynomialDistinct_6
      have he : ((specCommRingCat_9.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((mvPolynomialInProof_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolynomialInProof_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hMvPolynomialIdentity_17, one_pow]
        rw [hc']; push_cast; linear_combination (-((specCommRingCat_9.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((mvPolynomialInProof_25 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((mvPolynomialInProof_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (hKle f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
          (((mvPolynomialInProof_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (hHouseEqBy_11 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((mvPolynomialInProof_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolynomialInProof_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((mvPolynomialInProof_25 s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
                (((mvPolynomialInProof_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hAlgOfSizeIdentity_3 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have hT2Impl : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        DegreeOfCoeffCondition ℓ (4 * a + 1) (Le μ * ∏ i, RangeIsAlgClosedCondition i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have hHmulNIdentity := DegreeOfCoeffCondition.prodMemCard_2 hmulN Finset.univ RangeIsAlgClosedCondition (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => finsuppAntidiagInProof i)
      simp only [hsum, Nat.cast_ofNat] at hHmulNIdentity
      have h := hmulN 1 (a * 4) _ _ _ _ (hLe μ) hHmulNIdentity
      refine DegreeOfCoeffCondition.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hcoefImpl μ hμ
    have coeffInProof_52 := DegreeOfCoeffCondition.add hS1 (DegreeOfCoeffCondition.mprInProof _ hT2Impl)
    refine DegreeOfCoeffCondition.mono coeffInProof_52 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact expBound_113 a r Λ B _ _ realInProof_47 hDegree hB (by positivity) hbl (finsuppAntidiagLeCard r a)

end Arithmetic.AllDegreesForm
