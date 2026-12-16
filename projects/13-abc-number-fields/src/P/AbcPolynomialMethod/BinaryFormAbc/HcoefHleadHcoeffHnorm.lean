import P.AbcPolynomialMethod.BinaryFormAbc.NumberFieldMvPolynomialCondition
import P.AbcPolynomialMethod.BinaryFormAbc.Arithmetic
import P.AbcPolynomialMethod.BinaryFormAbc.HcoefHlead
import P.AbcPolynomialMethod.BinaryFormAbc.ArithmeticConditionCondition
import P.AbcPolynomialMethod.BinaryFormAbc.Polynomial
import P.AbcPolynomialMethod.BinaryFormAbc.ExpBound
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos
import P.NumberFieldHouses.IdealNormBounds.Ideal

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

namespace NumberFieldInfinitePlaceCondition_10

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem idealNeBot {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem idealStrictBound_2 {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := idealNeBot (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem idealNeZero_5 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (idealNeBot hb)

theorem fractionalIdealEqIdeal (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem infinitePlaceEqIdeal (hP : Arithmetic.BinaryForms.NumberFieldFinrankCondition_40) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (idealStrictBound_2 hb)]

theorem mulIdentity_747 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (idealNeZero_5 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end NumberFieldInfinitePlaceCondition_10

open NumberFieldInfinitePlaceCondition_10 in
theorem infinitePlaceMax (hB : NumberFieldFractionalIdealCondition) (hP : Arithmetic.BinaryForms.NumberFieldFinrankCondition_40) (hC : NumberFieldLogCondition_3) :
    NumberFieldInfinitePlaceCondition_10 := by
  intro F _ _ a b hb
  have hμ : 0 < finrankExp F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (idealNeZero_5 hb)) (fun w => Real.exp_pos _)
    (by rw [fractionalIdealEqIdeal, infinitePlaceEqIdeal hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := mulIdentity_747 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have hHbounds : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have evalEqNatDegree : ∀ w : InfinitePlace F, Real.exp
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← evalEqNatDegree w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have hdivImpl : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, hHbounds, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ hHbounds
    rw [hdivImpl] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        logInProof_25 F + AbcStatement.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = logInProof_25 F + AbcStatement.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, logInProof_25]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (logInProof_25 F + AbcStatement.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]

private theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem logBound_258 {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ varLocalHeight x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((houseBound w _).trans (le_max_right _ _))

private theorem lBound_17 {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : varLocalHeight x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem normInfinitePlace (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem infinitePlaceEqLog {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [normInfinitePlace, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end primeAlgebraicNumbers

theorem hrLog (hB : NumberFieldFractionalIdealCondition) (hC : NumberFieldLogCondition_3) (hL : NumberFieldNormFinrankCondition) :
    NumberFieldLogCondition_6 := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, coeffFinsupp_4, -, -, -⟩ := hC F
  obtain ⟨hA0Impl, hAle, -, -, hLogEqBy_106⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < finrankExp F := by linarith
  have hℓ : logInProof_25 F = Real.log 3 + Real.log (finrankExp F) := by
    unfold logInProof_25
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have hLogIdentity_23 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  have hLogIdentity_5 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hValueNonneg_25 : 0 ≤ logInProof_25 F := by linarith
  set A := normFinrank y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have hrgImpl : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
      infinitePlaceEqLog hy, hLogEqBy_106, hm, sub_self, zero_div]
  have hprodImpl : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [hprodImpl, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, finrankExp F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * finrankExp F * Real.exp (g w) at hb
  have finsuppStrictBound : InfinitePlace F := Classical.arbitrary _
  have hValuationIdentity_13 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using hValuationIdentity_13 finsuppStrictBound
  have hLogBound_62 : ∀ w : InfinitePlace F, Real.log (finrankExp F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ logInProof_25 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), logInProof_25, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (hValuationIdentity_13 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * finrankExp F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult), ← hprodImpl,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * finrankExp F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have hMulIdentity_44 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [hMulIdentity_44] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws finsuppStrictBound
  have hValueNonneg_2 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have logInProof_155 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * logInProof_25 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : logInProof_25 F = Real.log (3 * finrankExp F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, lBound_17 hs0 (by linarith) logInProof_155, ?_, ?_⟩
  ·
    have filterInProof_54 : β ≠ 0 := by exact_mod_cast hβ'
    have hL0Impl : 0 ≤ logInProof_25 F + (varLocalHeight y - A) / r := add_nonneg hValueNonneg_25 (div_nonneg (by linarith) hr'.le)
    have h := lBound_17 filterInProof_54 hL0Impl fun w => by
      have h1 : g w ≤ (varLocalHeight y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [logBound_258 hy w]) hr'.le
      linarith [(hLogBound_62 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have hPowNeMulNeZero : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ hValueNonneg_2)
    refine lBound_17 hPowNeMulNeZero (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hInfinitePlaceIdentity_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos hInfinitePlaceIdentity_3 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul hInfinitePlaceIdentity_3.ne' (hValuationIdentity_13 w).ne']
    have hValuationEqNeZero : Real.log (w (ζ : F)) ≤ 2 * logInProof_25 F - Real.log (finrankExp F) - g w := by
      linarith [logInProof_155 w, (hLogBound_62 w).1]
    have h3 := mul_le_mul_of_nonneg_left hValuationEqNeZero hr'.le
    rw [mul_sub, mul_sub, hrgImpl w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le hLogIdentity_23]

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm

private lemma powBoundInProof_446 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hq2Impl : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hr4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma logLePow_68 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have differentiableOnEqExp : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (powBoundInProof_446 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6Impl : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem castNonnegHr (hC : NumberFieldLogCondition_3) (hL : NumberFieldNormFinrankCondition) : NumberFieldMvPolynomialCondition_60 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hOLeH R
  obtain ⟨hD, hμ, hByIdentity_30, hΛ, hLamIdentity_4⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logInProof_25 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL0Impl : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hlength : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogEqBy_124 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hd1Impl : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hLogEqBy_23 : 1 + Real.log (finrank ℚ F) ≤ logFinrank_3 F := by
      unfold logFinrank_3
      linarith
    exact (hLamIdentity_4 q).trans (mul_le_mul_of_nonneg_right hLogEqBy_23 (by linarith))
  have hE := logLePow_68 hr hH hΛ hByIdentity_30 hLogEqBy_124
  have ho : logFinrank_7 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + logFinrank_3 F) := rfl
  rw [← ho] at hE
  have hLogEqMulNonneg_20 : 0 ≤ (q : ℝ) * logInProof_25 F := mul_nonneg hq hℓ
  have hMeasurePrimeEqMulNonneg : 0 ≤ (r : ℝ) * logInProof_25 F := mul_nonneg (by linarith) hℓ
  have hLogEqMulNonneg_18 : 0 ≤ (r : ℝ) ^ 4 * logInProof_25 F := mul_nonneg (by positivity) hℓ
  have hqL : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hL0Impl
  have hONonneg_2 : 0 ≤ logFinrank_7 q r F H := by linarith
  have listHeightLog : 0 ≤ h := hONonneg_2.trans hOLeH
  have coeffInProof_59 : 0 ≤ (q : ℝ) * h := mul_nonneg hq listHeightLog
  have hQMembership_3 : 0 ≤ (q : ℝ) * logFinrank_7 q r F H := mul_nonneg hq hONonneg_2
  have hLe_64 : 0 ≤ (K : ℝ) * h := mul_nonneg hK listHeightLog
  have depInProof_136 : 0 ≤ (K : ℝ) * logFinrank_7 q r F H := mul_nonneg hK hONonneg_2
  obtain ⟨hA0Impl, hMatrixEqRhs, -⟩ := hL F (evalInl j G z) (evalInl j G z) R.iffBasicOpen R.iffBasicOpen
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6Impl, h8Impl, h9Impl, hu⟩ := R.sizes
  have hφ := R.hInlBound
  have hIsRootEqMemRoots : varLocalHeight (z (.inl 2)) ≤ r * varLocalHeight (z (.inl 2)) :=
    le_mul_of_one_le_left (valueNonneg_7 _) (by linarith)
  have isPrimeMemOrMem : varLocalHeight (z (.inl 0)) ≤ h + logFinrank_7 q r F H := by linarith
  have infinitePlaceInProof_44 : (K : ℝ) * varLocalHeight (z (.inl 0)) ≤ K * (h + logFinrank_7 q r F H) :=
      mul_le_mul_of_nonneg_left isPrimeMemOrMem hK
  have hAbvIdentity : h - logFinrank_7 q r F H ≤ normFinrank (z (.inl 0)) := by linarith
  have hKn : (K : ℝ) * (h - logFinrank_7 q r F H) ≤ K * normFinrank (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left hAbvIdentity hK
  have hLogEqMulLeMulOfNonnegLeft_4 : (r : ℝ) * varLocalHeight s₀ ≤ r * (2 * logInProof_25 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have b0Impl : varLocalHeight (z (.inl 0)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b1Impl : varLocalHeight (z (.inl 1)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b2Impl : varLocalHeight (z (.inl 2)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b3Impl : varLocalHeight (z (.inl 3)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phiInProof_2 : varLocalHeight (z (.inl 7)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b4Impl : varLocalHeight (z (.inl 4)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have pointSubmoduleLePow : varLocalHeight (z (.inl 5)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phiInProof : varLocalHeight (z (.inl 6)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have aclInProof : varLocalHeight (z (.inl 8)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have reindexFromBlocks : varLocalHeight (z (.inl 9)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨hA0Impl, by linarith⟩, ⟨isPrimeMemOrMem, by linarith, hAbvIdentity⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.mvPolynomialInProof_4], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [b0Impl, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof, reindexFromBlocks]
  · linarith [hu i]

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open Arithmetic.AllDegreesForm

theorem hcoefHleadHcoeffHnorm (hBEImpl : NumberFieldFractionalIdealCondition) (hSR : NumberFieldInfinitePlaceCondition) : NumberFieldMvPolynomialCondition_14 :=
  arithmeticAllDegreesForm_38 (finrankFinrankPos_13 finrankBoundValueNonneg)
    (hcoefHlead finrankBoundValueNonneg finrankFinrankPos_5
      (hcoeffHnorm_2 (infinitePlaceMax hBEImpl (Arithmetic.BinaryForms.hySumAddDistrib Arithmetic.F.finrankCastPos_2) finrankBoundValueNonneg)
          finrankBoundValueNonneg
        Arithmetic.BinaryForms.finrankSmall Arithmetic.BinaryForms.arithmeticInProof_47 Arithmetic.BinaryForms.castNonnegCoefficientNorm
        Arithmetic.BinaryForms.maxHouse_2 Arithmetic.BinaryForms.idealSpan_10
            Arithmetic.BinaryForms.unfoldFinsumCongr
        (Arithmetic.BinaryForms.unfoldMaxIdentity Arithmetic.BinaryForms.arithmeticInProof_47))
      (hrLog hBEImpl finrankBoundValueNonneg finrankFinrankPos_5)
          (arithmeticInProof_133 hBEImpl Arithmetic.F.group_ideal_powers_with_radical_bound finrankBoundValueNonneg finrankFinrankPos_5)
      (logBoundLeMaxLeft hSR finrankBoundValueNonneg) (hnormFractionalIdeal hBEImpl hSR finrankBoundValueNonneg))
    (castNonnegHr finrankBoundValueNonneg finrankFinrankPos_5)

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end
