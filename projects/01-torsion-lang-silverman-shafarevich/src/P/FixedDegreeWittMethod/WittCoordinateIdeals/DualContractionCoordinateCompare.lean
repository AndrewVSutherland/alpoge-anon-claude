import P.FixedDegreeWittMethod.WittCoordinateIdeals.AbcRelativeFixedDegreeCondition
import P.FixedDegreeWittMethod.WittCoordinateIdeals.BGtZeroLe
import P.FixedDegreeWittMethod.WittCoordinateIdeals.BGtIterate
import P.FixedDegreeWittMethod.WittCoordinateIdeals.LeTransOneLePow
import P.FixedDegreeWittMethod.WittCoordinateIdeals.HnextHdown
import P.FixedDegreeWittMethod.WittCoordinateIdeals.LogarithmicRadicalLog
import P.FixedDegreeWittMethod.WittCoordinateIdeals.PowBoundSucc
import P.FixedDegreeWittMethod.WittCoordinateIdeals.SuccMaxLe
import P.FixedDegreeWittMethod.WittCoordinateIdeals.UnfoldFinrankBound
import P.FixedDegreeWittMethod.WittCoordinateIdeals.BoundedDegree
import P.FixedDegreeWittMethod.WittCoordinateIdeals.EmptyElimEmpty

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)

namespace AbcRelativeFixedDegreeCondition

theorem heightNonneg {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤ heightImpl c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i => div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold heightImpl
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith

theorem oneLeFinrankBound (hG : ArithmeticFixedDegreeCondition_8) (d n : ℕ) : ∀ s L, 1 ≤ finrankBound_23 d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [finrankBound_23]
    have h₁ : 1 ≤ 2 ^ 2 ^ finrankBound_11 d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (oneLeFinrankBound hG d n s (L + arithmeticFixedDegree_3 d))

theorem lmulCharpolyLeRfl (hS : NumberFieldLogFinrankCondition) (hG : ArithmeticFixedDegreeCondition_8) (hO : NumberFieldFinrankCondition_27) (hZImpl : ∀ d, NumberFieldHeightCondition_2 d (existsLogCard d 3))
    (hC : NumberFieldFinrankCondition_26) : NumberFieldFinrankCondition_162 := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs heightLeFinrank hst _ _ hJImpl
    have z := hZImpl d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpoly k d x₀) le_rfl heightLeFinrank hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (maxFinrankBound d n 0 L)).1
    have hc0 := heightNonneg c
    have : (existsLogCard d 3 (2 ^ 2 ^ L) : ℝ) * heightImpl c ≤
        (finrankBound_23 d n 0 L : ℝ) * (heightImpl c + logFinrank (maxFinrankBound d n 0 L) k) := by
      rw [finrankBound_23]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs heightLeFinrank hst hL hX hJImpl
    have hAddIdentity_140 := ((hS k).2 (maxFinrankBound d n (s + 1) L)).1
    have m₁ : logFinrank (2 ^ finrankBound_11 d n L) k ≤ logFinrank (maxFinrankBound d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [maxFinrankBound]; exact le_max_left _ _)
    have m₂ : logFinrank (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d)) k ≤ logFinrank (maxFinrankBound d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [maxFinrankBound]; exact le_max_right _ _)
    have hc0 := heightNonneg c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ finrankBound_11 d n L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have B1Impl : (1 : ℝ) ≤ (((arithmeticFixedDegree_5 d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hcoordEach : (1 : ℝ) ≤ (finrankBound_23 d n s (L + arithmeticFixedDegree_3 d) : ℝ) := by
      exact_mod_cast oneLeFinrankBound hG d n s (L + arithmeticFixedDegree_3 d)
    rw [finrankBound_23, Nat.cast_mul, Nat.cast_mul] at hJImpl
    set A : ℝ := ((2 ^ 2 ^ finrankBound_11 d n L : ℕ) : ℝ)
    set B : ℝ := (((arithmeticFixedDegree_5 d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (finrankBound_23 d n s (L + arithmeticFixedDegree_3 d) : ℝ)
    set X : ℝ := heightImpl c + logFinrank (maxFinrankBound d n (s + 1) L) k
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := by linarith
    have SubringEqvCondition : 1 ≤ B * Fs := by nlinarith
    have step : A * (heightImpl c + logFinrank (2 ^ finrankBound_11 d n L) k) ≤ ht x₀ :=
      calc A * (heightImpl c + logFinrank (2 ^ finrankBound_11 d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) xNeZeroIsHomogeneousXNotMem) SubringEqvCondition
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := hJImpl
    obtain ⟨renameInProof_8, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs heightLeFinrank hst hL hX step
    refine ih (L + arithmeticFixedDegree_3 d) x₀ renameInProof_8 c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : heightImpl c' + logFinrank (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d)) k ≤ B * X := by
      have e : B * X = B * heightImpl c + B * logFinrank (maxFinrankBound d n (s + 1) L) k := by ring
      have : logFinrank (maxFinrankBound d n (s + 1) L) k ≤ B * logFinrank (maxFinrankBound d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) B1Impl
      linarith
    calc Fs * (heightImpl c' + logFinrank (maxFinrankBound d n s (L + arithmeticFixedDegree_3 d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) xNeZeroIsHomogeneousXNotMem)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := hJImpl

theorem notLeFinrankBound (hS : NumberFieldLogFinrankCondition) (binaryPolynomialLam : NumberFieldFinrankCondition_162) : FinrankBoundCondition_4 := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := finrankBound_23 r n r (r + n + 2)
  set E := maxFinrankBound r n r (r + n + 2)
  have hslImpl : 1 ≤ logFinrank E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * logFinrank E k := by positivity
  obtain ⟨hexc, hDetIdentity_4⟩ := logarithmicRadicalLog F n x _ hY hlt
  obtain ⟨𝓛, c, hs, hSizeEqCastNonneg, hc, ofPowerSeriesInProof⟩ := emptyElimEmpty k r
  have hsize : 𝓛.CardNatAbsCondition (2 ^ 2 ^ (r + n + 2)) := boundedDegree_36 _ 0 𝓛 0 _ (Nat.zero_le _) hSizeEqCastNonneg
  refine binaryPolynomialLam k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (ofPowerSeriesInProof _) le_rfl hexc ?_
  rw [hc]
  push_cast at hDetIdentity_4 ⊢
  have D0Impl : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem unfoldGcongrLe {d n L L' : ℕ} (h : L ≤ L') : finrankBound_11 d n L ≤ finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialInProof_16
  gcongr

theorem addLeFactorial (hF : FinrankBoundCondition_2) {r n : ℕ} (hr : 0 < r) :
    2 * finrankBound_23 r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      maxFinrankBound r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := unfoldFinrankBound r n hr
  set A := finrankBound_11 r n (r + n + 2 + (r + 1) * arithmeticFixedDegree_3 r)
  constructor
  · calc 2 * finrankBound_23 r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc maxFinrankBound r n r (r + n + 2) ≤ 2 ^ finrankBound_11 r n (r + n + 2 + r * arithmeticFixedDegree_3 r) := succMaxLe _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (unfoldGcongrLe (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end AbcRelativeFixedDegreeCondition

open AbcRelativeFixedDegreeCondition in
theorem dualContractionCoordinateCompare : AbcRelativeFixedDegreeCondition := by
  intro hS hF hN hZImpl hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have hHsz := bGtZeroLe hF
  have sizes := leTransOneLePow_2 hF
  have binaryPolynomialLam := lmulCharpolyLeRfl hS hHsz (hnextHdown hS hN hD hHsz sizes boundedDegree_36) hZImpl hC
  obtain ⟨hC', hB'⟩ := addLeFactorial (powBoundSucc (bGtIterate hF) sizes) (n := n) hr
  have h := notLeFinrankBound hS binaryPolynomialLam r n k F hd x h0 h1
  have l1 := ((hS k).2 (maxFinrankBound r n r (r + n + 2))).1
  have l2Impl := ((hS k).2 (maxFinrankBound r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * finrankBound_23 r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * finrankBound_23 r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : logFinrank (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [logFinrank, cfInProof]; ring
  refine h.trans ?_
  rw [← e]
  gcongr

end Arithmetic.FixedDegree
