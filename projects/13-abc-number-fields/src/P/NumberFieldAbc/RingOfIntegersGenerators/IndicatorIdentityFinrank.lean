import P.NumberFieldAbc.RingOfIntegersGenerators.TraceLeFinrank

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouseTheory

private theorem indicatorIdentityBound_2 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ indicatorIdentity_2 F ∧ 1 ≤ logInProof_4 F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logInProof_4 F) ∧
      finrankExp F ≤ Real.exp (logInProof_4 F) ∧ (1 : ℝ) ≤
          ⌈8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F⌉₊ ∧
      2 * (⌈8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F⌉₊ : ℝ) ≤ Real.exp (3 * logInProof_4 F) := by
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hcongInProof_3 : (indicatorIdentity_2 F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [indicatorIdentity_2]
  have logInProof_162 : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hl2Impl : (2 : ℝ) ≤ indicatorIdentity_2 F := by rw [hcongInProof_3]; linarith
                                             [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have realInProof_36 : (indicatorIdentity_2 F : ℝ) ≤ 3 * finrank ℚ F := by rw [hcongInProof_3]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have hByIdentity_16 : 0 ≤ cfInProof F := by
    unfold cfInProof
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : finrankExp F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) := rfl
  have hOneIdentity_13 : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp hByIdentity_16
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hExpIdentity_17 : Real.exp (logInProof_4 F) = 3 * finrankExp F * Real.exp (cfInProof F) := by
    unfold logInProof_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * finrankExp F ≤ Real.exp (logInProof_4 F) := by
    rw [hExpIdentity_17]; nlinarith
  have hX1 : 1 ≤ logInProof_4 F := by
    unfold logInProof_4
    have h6Impl : 1 ≤ Real.log (3 * finrankExp F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have cardInProof_132 : (finrank ℚ F : ℝ) ≤ Real.exp (logInProof_4 F) := by nlinarith
  set x : ℝ := 8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨hl2Impl, hX1, cardInProof_132, by linarith, hg1, ?_⟩
  have toIntegerInProof : (3 * finrankExp F) ^ 3 ≤ Real.exp (3 * logInProof_4 F) := by
    rw [show 3 * logInProof_4 F = (3 : ℕ) * logInProof_4 F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * finrankExp F := by
    rw [hx]
    have hμ0 : 0 ≤ finrankExp F := by linarith
    have h1 : (indicatorIdentity_2 F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hFinrankExpIdentity : x ≤ 12 * finrankExp F ^ 2 := by nlinarith
  nlinarith

private theorem logBound_404 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Impl : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have hd0Impl : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have hLdNonneg : Real.log d ≤ X := (Real.log_le_iff_le_exp hd0Impl).2 hd
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hpowImpl : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hd0Impl.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hSumNeZero : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem expBound_93 (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Impl : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hClosedBallMembership : 0 < X := by linarith
  have hltInProof : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have logInProof_160 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have hCoeffEqConstantCoeff : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) hClosedBallMembership.le]
  have toConeInProof : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have hMapSubLeIdentity : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hd0Impl : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have hd2Impl : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have isUnitInProof_123 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast powLeExp_4 (l + 1)
  have h8Impl : (8 : ℝ) ≤ Real.exp 3 := by
    have := powLeExp_4 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hd2Impl isUnitInProof_123 (by positivity) (Real.exp_pos _).le) h8Impl (by norm_num)
      (by positivity)
  have housePhase : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have hExp_2 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [housePhase]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left hExp_2 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := powLeExp_4 (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul h8Impl hd2Impl (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have hExpIdentity_32 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hExpIdentity_32]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hprodImpl : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have hLogLeLx : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) hLogLeLx (by positivity)
          (by positivity)
      have honeImpl : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          isUnitInProof_123.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul h8Impl hd hd0Impl (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private theorem addLeExp_5 {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

private theorem expInProof_102 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Impl : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with hLdef
  have hL : (2 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have hL0Impl : (0 : ℝ) ≤ L := by linarith
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have logInProof_160 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg hL0Impl hClosedBallMembership) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have hCoeffEqConstantCoeff : X ≤ Q / 4 := by
    have := mul_nonneg hClosedBallMembership (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have toConeInProof : L ≤ L * X := by nlinarith
  have hMapSubLeIdentity : 4 ≤ Q := by rw [hQ]; nlinarith
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have housePhase : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := powLeExp_4
  have hd2Impl : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h8Impl : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine addLeExp_5 ?_ (by positivity)
    rw [housePhase]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hLtOfLeOfNeIdentity : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have hl1Impl : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have hExpIdentity_53 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have hinImpl : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hvImpl : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [housePhase]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have cardBaseChange : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have hQ2Impl : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have hExpIdentity_26 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [hQ2Impl, hExpIdentity_26, hExpIdentity_53]
  have coefficientNormInProof : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have hT2Impl : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have coefficientNormMvPolynomial : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  linarith

theorem indicatorIdentityFinrank : ArithmeticAllDegreesFormCondition_26 := by
  intro castAddEmbInProof primeCondition_23 hCD onePointData haveILimUnder hKC F _ _
  classical
  obtain ⟨hl2Impl, hX1, cardInProof_132, hSmulNeZeroDistinct, hg1, hg3⟩ := indicatorIdentityBound_2 F
  set l := indicatorIdentity_2 F with hl
  set X := logInProof_4 F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * indicatorIdentity_2 F * finrank ℚ F * finrankExp F⌉₊ with hg
  obtain ⟨sc, c, hscImpl, hfr, hwt⟩ := castAddEmbInProof F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have hG1Impl : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hG0Impl : 0 < G := by linarith
  obtain ⟨tendstoInProof_16, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set expInProof_163 : ℝ := Real.exp (-(Λ / 2)) with hValuePos_40
  set hFinSuccEquivCIdentity : ℝ := Real.exp (-(Λ / 4)) with polynomialInProof_120
  set hIntegralBoundIdentity : ℝ := hFinSuccEquivCIdentity / (5 * d * D + 1) with hAddBound_32
  have hD0 : 0 < D := by positivity
  have hLogEqBy_35 : 2 ≤ l := by exact_mod_cast hl2Impl
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨hLogBound_121, hActIdentity_2⟩ := logBound_404 l X d g hLogEqBy_35 hX1 hd1Impl cardInProof_132 hg1 hg3
  obtain ⟨hExpBound_25, finsuppSingle_53, realInProof_47, finrankInProof_24, keyInProof_7⟩ := expBound_93 l X d hLogEqBy_35 hX1 hd1Impl cardInProof_132
  have hAddLePow := expInProof_102 l X d g hLogEqBy_35 hX1 hd1Impl cardInProof_132 hg1 hg3
  obtain ⟨s', hLogHeightEqBy_6, hs'⟩ := primeCondition_23 F (fun i => valueImpl sc (c i)) G D hFinSuccEquivCIdentity hG1Impl ⟨tendstoInProof_16, b', hb, hb'⟩ hLogBound_121
    (Real.exp_pos _) hExpBound_25
  let S : Set F := {h | TraceHouseCondition (fun i => valueImpl sc (c i)) h ∧
    HouseFinrankCondition (fun i => valueImpl sc (c i)) ((s' : F) * h) hIntegralBoundIdentity}
  have hCastAddEmb : 0 < hIntegralBoundIdentity := by positivity
  obtain ⟨a, ha0, integerInProof_19, haS⟩ := hCD F S D hFinSuccEquivCIdentity
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := sumMemCard (s' : F) hIntegralBoundIdentity t fun x hx => ht hx
    refine hs' _ h1 (arithmeticAllDegreesForm_37 h2 ?_)
    rw [hAddBound_32, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have hHouseEqExpLeExp : house ((a : 𝓞 F) : F) ≤ Real.exp A := integerInProof_19.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨aevalMemSubmodule_2, htf, hCastAddEmb_2⟩ := onePointData F a A ha0 hHouseEqExpLeExp
  have modInProof : logInProof_4 F + Real.log (2 * G) ≤ A := hActIdentity_2
  obtain ⟨tiImpl, hti, hValueHb⟩ := haveILimUnder F (fun i => valueImpl sc (c i)) G a A hG1Impl
      ⟨tendstoInProof_16, b', hb, hb'⟩ ha0 hHouseEqExpLeExp modInProof
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) aevalMemSubmodule_2) tiImpl
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubmodule_2 j := fun j => by simp [s, e₃]
  have chooseBasisIndex : ∀ j, s (e₄ j) = tiImpl j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set AffineHeightSubfieldCondition : ℝ := Real.exp (200 * l * X) with independentInProof_2
  have hOneLeExpIdentity : 1 ≤ AffineHeightSubfieldCondition := Real.one_le_exp (by positivity)
  have hsh : ∀ i, house ((s i : 𝓞 F) : F) ≤ AffineHeightSubfieldCondition := by
    have hSumNeZero : 0 ≤ (l : ℝ) * X := by positivity
    have hLogEqLogLeLog_10 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right hl2Impl (by linarith only [hX1])
    have singleIdentity : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [hl2Impl]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (hscImpl i).1.trans (hg3.trans (Real.exp_le_exp.2 singleIdentity))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact hLogHeightEqBy_6.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [hSumNeZero]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc finrankExp F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right hSmulNeZeroDistinct (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ AffineHeightSubfieldCondition := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hLogEqLogLeLog_10, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hSumNeZero]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set ProjectiveVarietiesCondition_4 : ℝ := AffineHeightSubfieldCondition ^ (l + 1 + 1 + 3 * l + (l + 1)) with housePhase
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, hsh, ?_⟩
  have hC0Impl : 0 ≤ C := by positivity
  refine ringOfIntegersBasis s sc e₁ chooseBasisIndex_2 c G hG0Impl hc b' hb hb' expInProof_163 C ProjectiveVarietiesCondition_4 Λ (Real.exp_pos _) hC0Impl
    (houseLePow s AffineHeightSubfieldCondition hOneLeExpIdentity hsh) ?_ finsuppSingle_53 hKC realInProof_47 finrankInProof_24
  intro Y ξ η hValueNonneg_21 hKBound_6 hξ
  obtain ⟨h, coneInProof_47, hLogEqBy_16⟩ := valueLeFinrank s sc e₁ chooseBasisIndex_2 c G hG0Impl hc b' hb hb' Y ξ η hValueNonneg_21 hξ
  have hnd := valueGt_2 s sc e₁ chooseBasisIndex_2 k₂ hk₂ c G hG0Impl hc b' hb hb' tendstoInProof_16 Y ξ η C hValueNonneg_21 hC0Impl hξ h hLogEqBy_16
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨coneInProof_47, arithmeticAllDegreesForm_37 hnd (by
    refine le_trans ?_ keyInProof_7
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul hKBound_6 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hC0Impl hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have hAevalIffEval : ∀ J, |((Algebra.trace ℚ F (h * (phaseInProof s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * ProjectiveVarietiesCondition_4) := by
    intro J
    have h1 := hLogEqBy_16 ((phaseInProof s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := houseLePow s AffineHeightSubfieldCondition hOneLeExpIdentity hsh J
    calc _ ≤ |((Algebra.trace ℚ F (h * (phaseInProof s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((phaseInProof s ∅ J : 𝓞 F) : F)| +
          |Y ((phaseInProof s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * ProjectiveVarietiesCondition_4 + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hValueNonneg_21 hC0Impl))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * ProjectiveVarietiesCondition_4) := by ring
  refine ⟨h, traceRoundMap h fun x => ?_, hLogEqBy_16⟩
  obtain ⟨m, hm⟩ := traceLeFinrank_2 s sc e₁ chooseBasisIndex_2 aevalMemSubmodule_2 e₃ chooseBasisIndex_3 tiImpl e₄ chooseBasisIndex hdisj c G hG0Impl hc b'
    hb tendstoInProof_16 h coneInProof_47 ξ (η * (1 + C * ProjectiveVarietiesCondition_4)) hAevalIffEval a hFinSuccEquivCIdentity hδ (2 ^ l * (Real.exp A + 2)) ProjectiveVarietiesCondition_4
    (Real.exp (10 * l * A)) hCastAddEmb_2 (fun J =>
        (houseLePow aevalMemSubmodule_2 AffineHeightSubfieldCondition hOneLeExpIdentity (fun j => chooseBasisIndex_3 j ▸ hsh (e₃ j)) J).trans
      (pow_le_pow_right₀ hOneLeExpIdentity (by omega)))
    hValueHb x
  refine ⟨m, hm.trans (le_trans ?_ hAddLePow)⟩
  have hAddIdentity_168 : η * (1 + C * ProjectiveVarietiesCondition_4) ≤ expInProof_163 * (1 + C * ProjectiveVarietiesCondition_4) :=
    mul_le_mul_of_nonneg_right hKBound_6 (by positivity)
  have hA0Impl : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end Arithmetic.AllDegreesForm
