import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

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
