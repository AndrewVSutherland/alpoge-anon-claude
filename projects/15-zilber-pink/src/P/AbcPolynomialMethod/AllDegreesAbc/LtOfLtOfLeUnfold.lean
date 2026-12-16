import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

private theorem valueNonneg_207 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankExp_2 F := by
  unfold finrankExp_2; positivity

private theorem powLeHouse_2 (hH : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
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
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (eeInProof q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem logBound_89 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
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
      calc w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ finrankExp_2 F * w (x : F) := hrem j w
        _ ≤ finrankExp_2 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ finrankExp_2 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left hSqrtIdentity_6.le hr0
        _ ≤ (3 + finrankExp_2 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (inlInr_20 (s := s) n k q J τ z u (inrInProof j () 3) : ℝ) = logMvPolynomial n k q J + 1 := by
      show ((logMvPolynomial n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hUnfoldIdentity : mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () 3) * (mvPolynomialSupport_2 k * J) = (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) * J := by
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
      have hsx : ‖e ((((q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ finrankExp_2 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact hrem j w
      have hidImpl : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (logMvPolynomial n k q J + i + 1) - e ((((q : 𝓞 F) ^ (logMvPolynomial n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have hprodImpl : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (logMvPolynomial n k q J + 1) * (3 * ‖e (x : F)‖) + finrankExp_2 F * ‖e (x : F)‖ := by
        rw [← norm_mul, hidImpl]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (logMvPolynomial n k q J + i + 1) = (q : ℝ) ^ (logMvPolynomial n k q J + 1) * (q : ℝ) ^ i := by ring
        have hq0Impl : (0 : ℝ) ≤ (q : ℝ) ^ (logMvPolynomial n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (hDegreeOfNeZero.trans hbx) hq0Impl
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (logMvPolynomial n k q J + 1) * 3 + finrankExp_2 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (logMvPolynomial n k q J + 1) * 3 + finrankExp_2 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have hq1Impl : (1 : ℝ) ≤ (q : ℝ) ^ (logMvPolynomial n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end Arithmetic.AllDegreesForm.WeightedHomogenization
