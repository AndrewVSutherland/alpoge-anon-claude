import P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open NumberField Module
open Arithmetic.E.ConstantHAbcStatementCondition (traceEqMul mvPolynomialSupport_2 mvPolynomialSupport_3)

namespace LogDivLogPosTheory

theorem logBound_261 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem pIdentity_8 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have hClosedBallMembership : 0 < X := by nlinarith
  have h1 := logBound_261 X (2 * a) hClosedBallMembership (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem logLeX_2 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have hClosedBallMembership : 0 < X := by nlinarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log hq0Impl hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := pIdentity_8 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem logBound_141 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ cfInProof F) :
    Real.log (3 + finrankExp_2 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + finrankExp_2 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) := by
    unfold finrankExp_2
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have differentiableOnEqExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + finrankExp_2 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) :=
        Real.log_le_log (by unfold finrankExp_2; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by linarith

end LogDivLogPosTheory

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (mvPolynomialSupport mvPolynomialSupport_3 mvPolynomialSupport_2 zilberPinkHeightsIdentity subgroupInProof_14 logMvPolynomial)

private theorem unfoldLt_3 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < mvPolynomialSupport n k := by
  unfold mvPolynomialSupport
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem subgroupEqAdd_2 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    subgroupInProof_14 n k * (mvPolynomialSupport_2 k * J) = (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) * J := by
  have hs : (mvPolynomialSupport_2 k : ℝ) ≠ 0 := by
    unfold mvPolynomialSupport_2
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold subgroupInProof_14
  field_simp

private theorem logBound_374 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (mvPolynomialSupport n k : ℝ) ≤ logMvPolynomial n k q J * Real.log q := by
  have hr := unfoldLt_3 (n := n) hk
  have h := Nat.le_ceil (J / ((mvPolynomialSupport n k : ℝ) * Real.log q))
  unfold logMvPolynomial
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem logLeAdd_12 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (hJImpl : 0 < J)
    (hq : Real.log q ≤ mvPolynomialSupport_3 k * J) : logMvPolynomial n k q J * Real.log q ≤ (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) * J := by
  have hr := unfoldLt_3 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg hJImpl.le (mul_pos hr hL).le)
  unfold logMvPolynomial
  have e : J / ((mvPolynomialSupport n k : ℝ) * Real.log q) * Real.log q = 1 / (mvPolynomialSupport n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem endInProof_5 {F : Type} [Field F] [NumberField F] : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [varLocalHeight, h]

theorem logLogPos_2 : NumberFieldPrimeCondition_11 := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c hJImpl hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := unfoldLt_3 (n := n) hk
  have hupImpl := logLeAdd_12 (n := n) hk hL hJImpl hq
  have hlowImpl := logBound_374 (n := n) hk hL J
  have hscImpl : (0 : ℝ) ≤ mvPolynomialSupport_2 k * J := by positivity
  have hT := subgroupEqAdd_2 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l : ℕ) * Real.log q ≤ (zilberPinkHeightsIdentity n k τ l * subgroupInProof_14 n k) * (mvPolynomialSupport_2 k * J)
    push_cast
    rw [mul_assoc (zilberPinkHeightsIdentity n k τ l : ℝ) (subgroupInProof_14 n k), hT]
    have : (0 : ℝ) ≤ zilberPinkHeightsIdentity n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (varLocalHeight (z l) - ((logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l : ℕ) : ℝ) * Real.log q) ≤ mvPolynomialSupport_2 k * J
    have realInProof_51 : (mvPolynomialSupport n k : ℝ) * τ l ≤ zilberPinkHeightsIdentity n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ zilberPinkHeightsIdentity n k τ l * (J / (mvPolynomialSupport n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (zilberPinkHeightsIdentity n k τ l : ℝ) * (J / (mvPolynomialSupport n k : ℝ)) ≤ zilberPinkHeightsIdentity n k τ l * (logMvPolynomial n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left hlowImpl (Nat.cast_nonneg _)
    have hneg : varLocalHeight (z l) - ((logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (varLocalHeight (z l) - ((logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (logMvPolynomial n k q J : ℝ) * Real.log q ≤ subgroupInProof_14 n k * (mvPolynomialSupport_2 k * J)
    rw [hT]
    exact hupImpl
  · show (Q' : ℝ) * (varLocalHeight (1 : 𝓞 F) - (logMvPolynomial n k q J : ℝ) * Real.log q) ≤ mvPolynomialSupport_2 k * J
    rw [endInProof_5]
    have : 0 ≤ (logMvPolynomial n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (logMvPolynomial n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (inrInProof mvPolynomialSupport_3 zilberPinkHeightsIdentity mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup logMvPolynomial mvPolynomialSupport supportSup)

private lemma powLeHouse (hH : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ eeInProof q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (eeInProof q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold eeInProof
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma powEqLog_5 (hH : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    varLocalHeight ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [varLocalHeight, hh, max_eq_right h1, Real.log_pow]

private lemma mvPolynomialIdentity_279 {ι : Type} (w : ι → ℕ) (l : ι) : supportSup w (X l : MvPolynomial ι ℤ) = w l := by
  simp [supportSup, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem logLogPos_3 : NumberFieldPrimeCondition_14 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJImpl hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < mvPolynomialSupport_2 k := by simp only [mvPolynomialSupport_2]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := powLeHouse hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have hLogIdentity_144 : varLocalHeight (z (u j)) = Real.log (house (z (u j) : F)) := by rw [varLocalHeight, max_eq_right h1]
  have hLogEqBy_125 : (eeInProof q (z (u j)) : ℝ) * Real.log q ≤ varLocalHeight (z (u j)) := by
    rw [hLogIdentity_144, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : varLocalHeight (z (u j)) - eeInProof q (z (u j)) * Real.log q < Real.log q := by
    rw [hLogIdentity_144]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨hzlImpl, inlInProof_57, hLe_55⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [inlInr_20, mvPolynomialInProof_70, inlSubgroup, inlInr_19, inrInProof, mvPolynomialInProof_138, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (mvPolynomialSupport_2 k : ℝ)) * (mvPolynomialSupport_2 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (varLocalHeight (z (u j)) - eeInProof q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ mvPolynomialSupport_2 k * J := hQ
  · simp only [inlInr_20, mvPolynomialInProof_70, inlSubgroup, inlInr_19, inrInProof, mvPolynomialInProof_138, Matrix.cons_val_one,
        Matrix.cons_val_zero, mvPolynomialIdentity_279]
    have hR : (0 : ℝ) < mvPolynomialSupport n k := by simp only [mvPolynomialSupport]; push_cast; positivity
    have hCircleIntegrableEqContinuousOn : J / (mvPolynomialSupport n k * Real.log q) ≤ logMvPolynomial n k q J := Nat.le_ceil _
    have hLogEqCeilLtAddOne_2 : (logMvPolynomial n k q J : ℝ) < J / (mvPolynomialSupport n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
    have realInProof_51 : (mvPolynomialSupport n k : ℝ) * τ (u j) ≤ zilberPinkHeightsIdentity n k τ (u j) := Nat.le_ceil _
    have hdivImpl : J / (mvPolynomialSupport n k * Real.log q) * Real.log q = J / mvPolynomialSupport n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (zilberPinkHeightsIdentity n k τ (u j) : ℝ) * subgroupInProof_14 n k * (mvPolynomialSupport_2 k * J) =
          zilberPinkHeightsIdentity n k τ (u j) * (J / mvPolynomialSupport n k + mvPolynomialSupport_3 k * J) := by
        unfold subgroupInProof_14; field_simp
      have hb : (logMvPolynomial n k q J : ℝ) * Real.log q ≤ J / mvPolynomialSupport n k + mvPolynomialSupport_3 k * J := by
        have := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_2 hlq
        rw [add_mul, hdivImpl, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (logMvPolynomial n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [powEqLog_5 hH hq.one_lt.le]
      have hMulEqDivMulCancel : τ (u j) * J ≤ zilberPinkHeightsIdentity n k τ (u j) * (logMvPolynomial n k q J * Real.log q) := by
        have h3 : J / mvPolynomialSupport n k ≤ logMvPolynomial n k q J * Real.log q := by
          rw [← hdivImpl]; exact mul_le_mul_of_nonneg_right hCircleIntegrableEqContinuousOn hlq.le
        have h4 : τ (u j) * J = (mvPolynomialSupport n k * τ (u j)) * (J / mvPolynomialSupport n k) := by field_simp
        rw [h4]
        exact mul_le_mul realInProof_51 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (eeInProof q (z (u j)) : ℝ) * Real.log q - ((logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((eeInProof q (z (u j)) : ℝ) * Real.log
            q - ((logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ mvPolynomialSupport_2 k * J := by positivity

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

private theorem valueNonneg_207 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankExp_2 F := by
  unfold finrankExp_2; positivity

private theorem powLeHouse_2 (hH : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ eeInProof q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (eeInProof q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ eeInProof q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (eeInProof q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem logBound_89 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : varLocalHeight y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [Arithmetic.modularFormCard.varLocalHeight]
  linarith

private theorem mulBoundInProof_15 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem ltOfLtOfLeUnfold_3 : NumberFieldPrimeCondition_10 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJImpl hq houseInProof_16 _ negYInProof hz hbal_2 hrem j a ha
  set x := z (u j)
  set i := eeInProof q x
  have hx : x ≠ 0 := (hbal_2 j).1
  have hk : (0 : ℝ) < mvPolynomialSupport_2 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold mvPolynomialSupport_2; push_cast; positivity
  have logInProof_150 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := valueNonneg_207 F
  have hB : (1 : ℝ) ≤ 3 + finrankExp_2 F := by linarith
  obtain ⟨hDegreeOfNeZero, hSqrtIdentity_6⟩ := powLeHouse_2 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (inlInr_20 (s := s) n k q J τ z u (inrInProof j () 2) : ℝ) = i + 1 := by
      show ((eeInProof q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hUnfoldIdentity : mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () 2) * (mvPolynomialSupport_2 k * J) = (1 / 4 + mvPolynomialSupport_3 k) * J := by
      show (1 / 4 + mvPolynomialSupport_3 k) / (mvPolynomialSupport_2 k : ℝ) * (mvPolynomialSupport_2 k * J) = _
      field_simp
    rw [hden, hUnfoldIdentity]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ varLocalHeight x := by
        rw [← Real.log_pow]
        simp only [Arithmetic.modularFormCard.varLocalHeight]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (hDegreeOfNeZero.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ hJImpl.le
      nlinarith
    · refine mulBoundInProof_15 ?_ negYInProof
      have hnum : inlInr_19 (s := s) n k q J z u c (inrInProof j () 2) =
          (q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logBound_89 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ finrankExp_2 F * w (x : F) :=
            hrem j w
        _ ≤ finrankExp_2 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ finrankExp_2 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left hSqrtIdentity_6.le hr0
        _ ≤ (3 + finrankExp_2 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (inlInr_20 (s := s) n k q J τ z u (inrInProof j () 3) : ℝ) = logMvPolynomial n k q J + 1 := by
      show ((logMvPolynomial n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hUnfoldIdentity : mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () 3) * (mvPolynomialSupport_2 k * J) =
        (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) * J := by
      show (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) / (mvPolynomialSupport_2 k : ℝ) * (mvPolynomialSupport_2 k * J) = _
      field_simp
    rw [hden, hUnfoldIdentity]
    constructor
    · have hr : (0 : ℝ) < mvPolynomialSupport n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold mvPolynomialSupport; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg hJImpl.le (mul_pos hr logInProof_150).le)
      have h1 : (logMvPolynomial n k q J : ℝ) * Real.log q < J / mvPolynomialSupport n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc logInProof_150
        have h3 : J / ((mvPolynomialSupport n k : ℝ) * Real.log q) * Real.log q = J / mvPolynomialSupport n k := by
          field_simp
        unfold logMvPolynomial; nlinarith
      have h4 : J / (mvPolynomialSupport n k : ℝ) = 1 / mvPolynomialSupport n k * J := by ring
      nlinarith
    · refine mulBoundInProof_15 ?_ negYInProof
      have hnum : inlInr_19 (s := s) n k q J z u c (inrInProof j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((logMvPolynomial n k q J : ℝ) + 1) = ((logMvPolynomial n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logBound_89 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (hbal_2 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          finrankExp_2 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact hrem j w
      have hidImpl : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (logMvPolynomial n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have hprodImpl : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (logMvPolynomial n k q J + 1) * (3 * ‖e (x : F)‖) + finrankExp_2 F * ‖e (x : F)‖ := by
        rw [← norm_mul, hidImpl]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (logMvPolynomial n k q J + i + 1) =
            (q : ℝ) ^ (logMvPolynomial n k q J + 1) * (q : ℝ) ^ i := by ring
        have hq0Impl : (0 : ℝ) ≤ (q : ℝ) ^ (logMvPolynomial n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (hDegreeOfNeZero.trans hbx) hq0Impl
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (logMvPolynomial n k q J + 1) * 3 + finrankExp_2 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (logMvPolynomial n k q J + 1) * 3 + finrankExp_2 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have hq1Impl : (1 : ℝ) ≤ (q : ℝ) ^ (logMvPolynomial n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end
