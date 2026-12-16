module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth8

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem computableCondition_26 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithmeticRothCondition_4 A) (hF : NumberFieldLinearIndependent_3)
    (shiftInProof_6 : NumberFieldConsRoundCondition) (isIntegralInProof_182 : NumberFieldLinearIndependent_5) (hR : NumberFieldLinearIndependent_4) (hB : NumberFieldFormHeightCondition) : ComputableCondition_35 (arithmeticRoth_47 A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, logHeightInProof_15⟩ := hB.1 F n α
  have hh1Impl : 1 ≤ formHeightLog α := by linarith
  have hq1Impl : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hCastPosIdentity : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hRoundEqAbsNonneg : ∀ i, 0 ≤ roundInProof ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have hGenNeMulNeZero : 0 ≤ ∏ i, roundInProof ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => hRoundEqAbsNonneg i
  have hPowEqPowLeOfLeOne_3 : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow hq1Impl (by positivity)
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAevalGtElim : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (arithmeticRoth_47 A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [arithmeticRoth_47]; push_cast; ring
  rw [hcast]
  set supportFilter_10 : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with negYInProof
  set Bc : ℝ := ((n : ℝ) + 1) + supportFilter_10 + d * (n + 2 + supportFilter_10) with hBc
  have hValueNonneg_82 : 0 ≤ Bc := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + Bc) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * formHeightLog α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundInProof ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * formHeightLog α := by positivity
    linarith
  push_neg at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * formHeightLog α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * formHeightLog α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨hlinImpl, hHprod_2, hprodImpl⟩ := hF F n α σ q
  have prodMulDistribHprod := shiftInProof_6 F n α σ q hq
  rw [hd] at prodMulDistribHprod
  set x := consRound σ α q with hxdef
  have hx0 : x 0 = q := by simp [hxdef, consRound]
  have hxneImpl : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have hArithmeticRothIdentity_4 : 1 ≤ arithmeticRoth_4 x := hB.2 _ x hxneImpl
  have evalDerivative_2 : |(q : ℝ)| ≤ arithmeticRoth_4 x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [arithmeticRoth_4, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * formHeight α) with hE
  have hE1 : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * formHeight α) := Real.one_le_exp (by positivity)
    linarith
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogIdentity_20 : Real.log E ≤ (1 + d) * formHeightLog α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * formHeight α ≤ d * formHeightLog α := mul_le_mul_of_nonneg_left (by linarith) hd0Impl
    linarith
  have hLogEqLogNatCastNonneg_9 : 0 ≤ Real.log E := Real.log_nonneg hE1
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with he2Impl
  have hExpEqBy : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [he2Impl]; push_cast; field_simp; ring
  have hE2Nonneg : 0 ≤ e2 := by positivity
  have hpreimageSub : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundInProof ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [hExpEqBy]; linarith
      exact mul_le_of_le_one_right hLogEqLogNatCastNonneg_9 this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have hOfRealHom : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α (id i) j) *
      (x j : ℂ)‖ ≤ arithmeticRoth_4 x ^ (-e2) := by
    rw [hprodImpl]
    have hsplit : |(q : ℝ)| * ∏ i, roundInProof ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundInProof ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add hCastPosIdentity]; simp
    rw [hsplit]
    have hMLeR_2 : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundInProof ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ hpreimageSub (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hq1Impl (by rw [hExpEqBy]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [hMLeR_2]; ring
      _ ≤ arithmeticRoth_4 x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) prodMulDistribHprod (by linarith)
  have logInProof_150 : Real.log |(q : ℝ)| ≤ Bc * formHeightLog α := by
    have hLogEqLogLeLog_36 : Real.log |(q : ℝ)| ≤ Real.log (arithmeticRoth_4 x) := Real.log_le_log hCastPosIdentity evalDerivative_2
    have multinomialInProof_2 : supportFilter_10 * listHeightLog_2 (consSingle α) ≤ supportFilter_10 * formHeightLog α := mul_le_mul_of_nonneg_left hHprod_2 hAevalGtElim
    by_cases hbig : supportFilter_10 * listHeightLog_2 (consSingle α) < Real.log (arithmeticRoth_4 x)
    · obtain ⟨y, hy0, hyx, hHhh⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (consSingle α) id
          hlinImpl x hxneImpl hOfRealHom hbig
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ arithmeticRoth_4 y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hLogIdentity_312 : Real.log (((n : ℝ) + 1) * arithmeticRoth_4 y) = Real.log ((n : ℝ) + 1) + Real.log (arithmeticRoth_4 y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [hLogIdentity_312] at hrel
      have hAddEqLeMulOfOneLeRight : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * formHeightLog α := le_mul_of_one_le_right (by positivity) hh1Impl
      have hyh : Real.log (arithmeticRoth_4 y) ≤ supportFilter_10 * formHeightLog α := hHhh.trans multinomialInProof_2
      have hinner : formHeight α + (Real.log ((n : ℝ) + 1) + Real.log (arithmeticRoth_4 y)) ≤
          (n + 2 + supportFilter_10) * formHeightLog α := by linarith
      have := mul_le_mul_of_nonneg_left hinner hd0Impl
      rw [hBc]; linarith
    · push_neg at hbig
      have hDLtQ : 0 ≤ (d : ℝ) * (n + 2 + supportFilter_10) := by positivity
      have hQLeB : supportFilter_10 ≤ Bc := by rw [hBc]; linarith
      have : supportFilter_10 * formHeightLog α ≤ Bc * formHeightLog α := mul_le_mul_of_nonneg_right hQLeB (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * formHeightLog α)) ≤ roundInProof ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := isIntegralInProof_182 F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have hMulMemLattice : Real.log (2 * arithmeticRoth_4 x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hinImpl : formHeight α + Real.log (2 * arithmeticRoth_4 x) ≤ (3 + d + Bc) * formHeightLog α := by linarith
    have := mul_le_mul_of_nonneg_left hinImpl hd0Impl
    rw [hc]; linarith
  have hPolynomialEqBy_2 : Real.exp (-((n : ℝ) * c * formHeightLog α)) ≤ ∏ i, roundInProof ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * formHeightLog α)) = ∏ _i : Fin n, Real.exp (-(c * formHeightLog α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, roundInProof ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have hfinalImpl : Real.exp (-(((1 + (d : ℝ)) + n * c) * formHeightLog α)) ≤ Real.exp (-((n : ℝ) * c * formHeightLog α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * formHeightLog α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + Bc)) * formHeightLog α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * formHeightLog α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, roundInProof ((q : ℝ) * σ (α i)) := hfinalImpl.trans hPolynomialEqBy_2
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundInProof ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left hGenNeMulNeZero hPowEqPowLeOfLeOne_3

end Arithmetic.Roth.Subspace
