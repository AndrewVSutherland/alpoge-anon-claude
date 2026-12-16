module
public import P.EffectiveFunctionFields.BirationalPresentations.BirationalData
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

public section
noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl.HgsDvdAlgebraMapIntNormSelfTheory
open Arithmetic.V.EffectiveForm

theorem valueNonneg_15 (m : ℤ) : 0 ≤ intLogHeight m :=
  Real.log_nonneg (le_max_left _ _)

theorem logIdentity_9 {m : ℤ} (hm : m ≠ 0) : intLogHeight m = Real.log |(m : ℝ)| := by
  rw [intLogHeight, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

theorem powEqAdd_11 {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (a e : ℕ) :
    intLogHeight (m ^ a * n ^ e) = a * intLogHeight m + e * intLogHeight n := by
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  rw [logIdentity_9 (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)), logIdentity_9 hm,
    logIdentity_9 hn]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hm') (pow_ne_zero _ hn'),
    Real.log_pow, Real.log_pow]

theorem powEqMul_7 {m : ℤ} (hm : m ≠ 0) (n : ℕ) : intLogHeight (m ^ n) = n * intLogHeight m := by
  simpa using powEqAdd_11 hm one_ne_zero n 0

theorem coeffLeLog {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded b P) (m : σ →₀ ℕ) :
    intLogHeight (P.coeff m) ≤ b := by
  have habs : (P.coeff m).natAbs ≤ 2 ^ b := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hP.2
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      positivity
  have hle : max 1 |((P.coeff m : ℤ) : ℝ)| ≤ 2 ^ b := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast habs
  calc intLogHeight (P.coeff m) ≤ Real.log (2 ^ b) := Real.log_le_log (by positivity) hle
    _ = b * Real.log 2 := Real.log_pow _ _
    _ ≤ b * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
    _ = b := mul_one _

theorem mulLePow_66 {G : ℕ → ℕ} (hG : ValuationCondition G) {g d t a e k valuationLtIsAlgebraic bs B valueEqZero_52 N : ℕ} (hg : 1 ≤ g)
    (hd : d ≤ g) (ht : t ≤ G g) (ha : a = g * (d * t * g + 1)) (mvPolynomialOptionEquivPolynomial : e + k ≤ G (g + a))
    (hgs : valuationLtIsAlgebraic = d + a + e + k + g) (hbs : bs = G g + g + a + e + 2) (hB : B = d * (G g * g))
    (hAddIdentity_12 : valueEqZero_52 = G valuationLtIsAlgebraic + g + 2 + bs + 2 * B + a * g + e * B)
    (hN : N ≤ d + (g + 3) + (g + 2) + 2 + 1 + valueEqZero_52) : G N * bs ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, hstepImpl, -⟩ := iterateSuccPos G hG
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g :=
    fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x + y ≤ G^[i + 1] g :=
    fun hx hy => (hstepImpl _ _ _ _ hx hy).1
  have mul : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x * y ≤ G^[i + 1] g :=
    fun hx hy => (hstepImpl _ _ _ _ hx hy).2.1
  have app : ∀ {x i : ℕ}, x ≤ G^[i] g → G x ≤ G^[i + 1] g :=
    fun hx => (hstepImpl _ _ _ _ hx hx).2.2.2.2.2
  have h0 : g ≤ G^[0] g := le_rfl
  have hd0Impl : d ≤ G^[0] g := hd
  have one : 1 ≤ G^[0] g := hg
  have two : 2 ≤ G^[1] g := add one one
  have hFInProof : G g ≤ G^[1] g := app h0
  have hdt : d * t ≤ G^[2] g := mul (up hd0Impl zero_le_one) (ht.trans hFInProof)
  have hPowIdentity_774 : d * t * g + 1 ≤ G^[4] g :=
    add (mul hdt (up h0 (by norm_num))) (up one (by norm_num))
  have hPowIdentity_35 : a ≤ G^[5] g := ha ▸ mul (up h0 (by norm_num)) hPowIdentity_774
  have h7 : G (g + a) ≤ G^[7] g := app (add (up h0 (by norm_num)) hPowIdentity_35)
  have he : e ≤ G^[7] g := ((Nat.le_add_right e k).trans mvPolynomialOptionEquivPolynomial).trans h7
  have hk : k ≤ G^[7] g := ((Nat.le_add_left k e).trans mvPolynomialOptionEquivPolynomial).trans h7
  have hda : d + a ≤ G^[8] g := add (up hd0Impl (by norm_num)) (up hPowIdentity_35 (by norm_num))
  have hPowIdentity_439 : d + a + e ≤ G^[9] g := add hda (up he (by norm_num))
  have hPowIdentity_981 : d + a + e + k ≤ G^[10] g := add hPowIdentity_439 (up hk (by norm_num))
  have hgs' : G valuationLtIsAlgebraic ≤ G^[12] g := hgs ▸ app (add hPowIdentity_981 (up h0 (by norm_num)))
  have hPowIdentity_536 : G g + g + a ≤ G^[6] g :=
    add (up (add hFInProof (up h0 (by norm_num))) (by norm_num)) (up hPowIdentity_35 (by norm_num))
  have hbs' : bs ≤ G^[9] g :=
    hbs ▸ add (add (up hPowIdentity_536 (by norm_num)) (up he (by norm_num))) (up two (by norm_num))
  have hB' : B ≤ G^[3] g := hB ▸ mul (up hd0Impl (by norm_num)) (mul hFInProof (up h0 (by norm_num)))
  have hFinrankIdentity_10 : G valuationLtIsAlgebraic + g ≤ G^[13] g := add hgs' (up h0 (by norm_num))
  have hFinrankBound_4 : G valuationLtIsAlgebraic + g + 2 ≤ G^[14] g := add (up hFinrankIdentity_10 le_rfl) (up two (by norm_num))
  have hFinrank_3 : G valuationLtIsAlgebraic + g + 2 + bs ≤ G^[15] g := add hFinrankBound_4 (up hbs' (by norm_num))
  have hHsucc_2 : G valuationLtIsAlgebraic + g + 2 + bs + 2 * B ≤ G^[16] g :=
    add hFinrank_3 (up (mul (up two (by norm_num)) hB') (by norm_num))
  have hPowIdentity_764 : G valuationLtIsAlgebraic + g + 2 + bs + 2 * B + a * g ≤ G^[17] g :=
    add hHsucc_2 (up (mul hPowIdentity_35 (up h0 (by norm_num))) (by norm_num))
  have hPowEqHB : valueEqZero_52 ≤ G^[18] g := hAddIdentity_12 ▸ add hPowIdentity_764 (up (mul he (up hB' (by norm_num))) (by norm_num))
  have three : 3 ≤ G^[2] g := add two (up one (by norm_num))
  have toNNRealSubmodule : g + 3 ≤ G^[3] g := add (up h0 (by norm_num)) three
  have n2Impl : g + 2 ≤ G^[2] g := add (up h0 (by norm_num)) two
  have powBoundInProof_3 : d + (g + 3) ≤ G^[4] g := add (up hd0Impl (by norm_num)) toNNRealSubmodule
  have addLePow : d + (g + 3) + (g + 2) ≤ G^[5] g := add powBoundInProof_3 (up n2Impl (by norm_num))
  have mulLePow_4 : d + (g + 3) + (g + 2) + 2 ≤ G^[6] g := add addLePow (up two (by norm_num))
  have coreInProof_4 : d + (g + 3) + (g + 2) + 2 + 1 ≤ G^[7] g := add mulLePow_4 (up one (by norm_num))
  have hN' : N ≤ G^[19] g := hN.trans (add (up coreInProof_4 (by norm_num)) hPowEqHB)
  exact (mul (app hN') (up hbs' (by norm_num))).trans (hmono _ _ _ _ (by norm_num) le_rfl)

theorem addBound_327 {a d t g e valueEqZero_52 : ℕ} {J γ Lx SubmoduleValuationConditionCondition : ℝ} (ha : a = g * (d * t * g + 1))
    (hg : 0 < g) (hAddIdentity_12 : 1 ≤ valueEqZero_52) (hJImpl : 0 < J) (hx : (d * γ + 1 / g) * J ≤ Lx) :
    (d * (a * γ + t * g + e * (SubmoduleValuationConditionCondition / J)) + 1 / valueEqZero_52) * J ≤ a * Lx + e * (d * SubmoduleValuationConditionCondition) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hPowEqHB : (1 : ℝ) ≤ valueEqZero_52 := by exact_mod_cast hAddIdentity_12
  have hagImpl : (a : ℝ) * (1 / g) = d * t * g + 1 := by
    rw [ha]
    push_cast
    field_simp
  have hlocMon : (d : ℝ) * (e * (SubmoduleValuationConditionCondition / J)) * J = e * (d * SubmoduleValuationConditionCondition) := by
    field_simp
  have hW : 1 / (valueEqZero_52 : ℝ) * J ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hax := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  nlinarith

theorem addLePow_5 {ExpLieCondition bs G' ρ J logDiscr : ℝ} (hρ : 1 ≤ ExpLieCondition * ρ) (encodeInProof_9 : 1 ≤ ExpLieCondition) (hbs : 1 ≤ bs)
    (h : ExpLieCondition * bs ≤ G') (hOneLeLogDiscr : 1 ≤ logDiscr) (hJImpl : G' * logDiscr ≤ J) :
    0 < ρ ∧ 1 ≤ J ∧ logDiscr ≤ ρ * J ∧ bs ≤ ρ * J := by
  have kInProof : 0 < ρ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans encodeInProof_9) (not_lt.mp hn)]
  have hLeMulOfOneLeRightIdentity_4 : ExpLieCondition ≤ G' := (le_mul_of_one_le_right (zero_le_one.trans encodeInProof_9) hbs).trans h
  have hG' : 1 ≤ G' := encodeInProof_9.trans hLeMulOfOneLeRightIdentity_4
  refine ⟨kInProof, (one_le_mul_of_one_le_of_one_le hG' hOneLeLogDiscr).trans hJImpl, ?_, ?_⟩
  · calc logDiscr ≤ logDiscr * (ExpLieCondition * ρ) := le_mul_of_one_le_right (zero_le_one.trans hOneLeLogDiscr) hρ
      _ = ExpLieCondition * logDiscr * ρ := by ring
      _ ≤ G' * logDiscr * ρ := by gcongr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _
  · calc bs ≤ bs * (ExpLieCondition * ρ) := le_mul_of_one_le_right (zero_le_one.trans hbs) hρ
      _ = ExpLieCondition * bs * ρ := by ring
      _ ≤ G' * ρ := by gcongr
      _ ≤ G' * logDiscr * ρ := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hG') hOneLeLogDiscr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _

end Arithmetic.CurveReduction.EffectiveFormImpl.HgsDvdAlgebraMapIntNormSelfTheory
