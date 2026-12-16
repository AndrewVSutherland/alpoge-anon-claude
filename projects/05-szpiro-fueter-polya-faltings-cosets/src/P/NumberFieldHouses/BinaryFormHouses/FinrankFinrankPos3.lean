import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularFormCard Arithmetic.F
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace ArithmeticCondition_302

variable {F : Type} [Field F] [NumberField F]

theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

theorem addLePow_76 (d q r : ℕ) : 3 * d + 2 * q + 2 ≤ arithmeticInProof_8 d q r := by
  unfold arithmeticInProof_8
  have h1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : d + q + 2 ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by nlinarith
  have h4 : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 = 100 * ((q + 1) ^ 3 * (d + q + 2) ^ 2) := by ring
  omega

theorem logLtAdd (d q r : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (d : ℝ) * L + Real.log (2 * ((d : ℝ) + q + 1)) < arithmeticInProof_8 d q r * (L + B) ∧
      L ≤ arithmeticInProof_8 d q r * (L + B) := by
  have hn : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hc : (3 * d + 2 * q + 2 : ℝ) ≤ arithmeticInProof_8 d q r := by exact_mod_cast addLePow_76 d q r
  have hAlgebraMapLeT : (3 * d + 2 * q + 2 : ℝ) * L ≤ arithmeticInProof_8 d q r * L :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have hCBound_2 : (arithmeticInProof_8 d q r : ℝ) * L ≤ arithmeticInProof_8 d q r * (L + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hL' : 0 ≤ ((d : ℝ) + q + 1) * (L - 1) := mul_nonneg (by positivity) (by linarith)
  constructor <;> nlinarith

theorem finrankEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    normFinrank x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  unfold normFinrank
  rw [e, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx').ne')]
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]

theorem normFinrankLeArithmetic (x : 𝓞 F) : normFinrank x ≤ Arithmetic.intLogHeight (Algebra.norm ℤ x) := by
  unfold normFinrank Arithmetic.intLogHeight
  rcases eq_or_ne (Algebra.norm ℤ x) 0 with h | h
  · simp [h]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem normFinrankIdentity_5 (x : 𝓞 F) (k : ℕ) : normFinrank (x ^ k) = k * normFinrank x := by
  unfold normFinrank
  rw [map_pow, Int.cast_pow, abs_pow, Real.log_pow]

variable {q r : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : NumberFieldNumDenBetaData F r}

theorem valueNeZero_159 (hR : R.ValuationCondition q G a b B) : R.mvPolynomialInProof_4 ≠ 0 := by
  have hprodImpl : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro hp
    have hs := hR.split
    rw [hp, zero_mul] at hs
    exact mul_ne_zero (by exact_mod_cast hR.hRangeDistinct.2.1) hR.iffBasicOpen hs
  intro h0
  unfold NumberFieldNumDenBetaData.mvPolynomialInProof_4 at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  have hex : ex r j - 1 ≠ 0 := by
    intro he
    rw [he, pow_zero] at hj
    exact one_ne_zero hj
  have nonnegativeLeMax : R.part j = 0 := pow_eq_zero_iff hex |>.mp hj
  exact hprodImpl (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [nonnegativeLeMax, zero_pow (by omega)]))

theorem finrankLeNormFinrank (hR : R.ValuationCondition q G a b B) (hnum : R.num ≠ 0) :
    finrank ℚ F * (AbcStatement.ht ((a : F) / b) - finrank ℚ F * logDiscr F - Real.log (2 * (finrank ℚ F + q + 1))) ≤
      normFinrank R.num := by
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hs := Finset.sum_le_sum fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hR.infinitePlaceAbcStatement w) (Nat.cast_nonneg (α := ℝ) w.mult)
  rw [← Finset.sum_mul, hmult] at hs
  rw [finrankEqInfinitePlace _ hnum]
  exact hs

end ArithmeticCondition_302

open ArithmeticCondition_302 in
theorem finrankFinrankPos_38 : ArithmeticCondition_302 := by
  intro hc F _ _ q r K' G B a b R _ _ hB hR hh
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlt, hIcoMembership_2⟩ := logLtAdd (finrank ℚ F) q r (logDiscr F) B (oneBound_5 F) hB
  have hnum : R.num ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hw := hR.infinitePlaceAbcStatement w
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  have hSphereMembership := valueNeZero_159 hR
  have hX := finrankLeNormFinrank hR hnum
  have hprodImpl : normFinrank (R.num ^ K' * R.mvPolynomialInProof_4) = K' * normFinrank R.num + normFinrank R.mvPolynomialInProof_4 := by
    rw [(hc F _ _).2.2.2.2.2.2.1 (pow_ne_zero _ hnum) hSphereMembership, normFinrankIdentity_5]
  have hlpImpl := normFinrankLeArithmetic (R.num ^ K' * R.mvPolynomialInProof_4)
  have hg := hR.hNormFinrankBound
  have hradImpl := hR.radical
  have hgcd := hR.hLogLeFinrank
  set o : ℝ := (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B)
  set h := AbcStatement.ht ((a : F) / b)
  have hPrimrecSuccEqZero_3 : (finrank ℚ F : ℝ) * (h - o) ≤ normFinrank R.num := by nlinarith
  have realInProof_48 : (K' : ℝ) * ((finrank ℚ F : ℝ) * (h - o)) ≤ K' * normFinrank R.num :=
    mul_le_mul_of_nonneg_left hPrimrecSuccEqZero_3 (Nat.cast_nonneg _)
  have hsMem : (finrank ℚ F : ℝ) * logDiscr F ≤ finrank ℚ F * o := mul_le_mul_of_nonneg_left hIcoMembership_2 hd.le
  have e : (finrank ℚ F : ℝ) * ((1 - 2 / (r : ℝ)) * (normFinrank (R.valueImpl G) / finrank ℚ F)) =
      (1 - 2 / (r : ℝ)) * normFinrank (R.valueImpl G) := by
    field_simp
  nlinarith

end Arithmetic.BinaryForms
