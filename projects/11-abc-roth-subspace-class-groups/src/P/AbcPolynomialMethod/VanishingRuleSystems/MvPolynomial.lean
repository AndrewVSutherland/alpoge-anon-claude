import Mathlib.NumberTheory.Height.Basic
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

section

namespace ExplicitBounds


def mvPolynomialInProof_373 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ :=
  ∏ l, (t l).den

private def numUniv {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

private def maxNumInProof_3 {ι : Type} (t : ι → ℚ) (l : ι) : ℕ :=
  max (t l).num.natAbs (t l).den

private theorem denLeMaxNum {ι : Type} (t : ι → ℚ) (l : ι) : (t l).den ≤ maxNumInProof_3 t l :=
  le_max_right _ _

private theorem logBound_278 {a : ℤ} {P : ℕ} (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    Arithmetic.intLogHeight a ≤ Real.log P := by
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  exact Real.log_le_log (by positivity) (max_le (by exact_mod_cast hP) ha)

private theorem logLeCard_9 {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log (∏ l, maxNumInProof_3 t l : ℕ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (maxNumInProof_3 t l : ℝ) ≠ 0 := fun l ↦ by
    have := (t l).den_pos.trans_le (denLeMaxNum t l)
    positivity
  push_cast
  rw [Real.log_prod fun l _ ↦ hpos l]
  calc ∑ l, Real.log (maxNumInProof_3 t l) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ ↦ (Rat.logHeight₁_eq_log_max (t l)).ge.trans (hB l)
    _ = Fintype.card ι * B := by simp

private theorem oneLeMaxNum {ι : Type} [Fintype ι] (t : ι → ℚ) :
    1 ≤ ∏ l, maxNumInProof_3 t l :=
  Finset.one_le_prod fun l _ ↦ (t l).den_pos.trans_le (denLeMaxNum t l)

private theorem numUnivEqMvPolynomial {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (numUniv t l : ℚ) = (mvPolynomialInProof_373 t : ℤ) * t l := by
  rw [numUniv, mvPolynomialInProof_373]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Rat.mul_den_eq_num (t l)]
  ring

private theorem padicValRatNeg {q : ℕ} (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  have := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := fun hn ↦ hq.one_lt.ne' <| Nat.dvd_one.mp <|
    r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) h
  have h1 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd hnum]
  omega

theorem mvPolynomialEqAlgebraMap {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) (hB₀ : 0 ≤ B) :
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ Arithmetic.intLogHeight N ≤ Fintype.card ι * B ∧
      (∀ l, Arithmetic.intLogHeight (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N := by
  classical
  have hsize {a : ℤ} (h : a.natAbs ≤ ∏ l, maxNumInProof_3 t l) : Arithmetic.intLogHeight a ≤ Fintype.card ι * B :=
    (logBound_278 (oneLeMaxNum t) h).trans (logLeCard_9 t hB)
  refine ⟨mvPolynomialInProof_373 t, numUniv t, ?_, numUnivEqMvPolynomial t, hsize ?_, fun l ↦ hsize ?_, ?_⟩
  · exact_mod_cast Finset.prod_pos fun l _ ↦ (t l).den_pos
  · rw [Int.natAbs_natCast, mvPolynomialInProof_373]
    exact Finset.prod_le_prod fun l _ ↦ denLeMaxNum t l
  · rw [numUniv, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod fun l' _ ↦ denLeMaxNum t l')
  · intro q hq hvImpl hdvd
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (Int.natCast_dvd_natCast.mp hdvd)
    exact (padicValRatNeg hq (t l) hl).not_ge (hvImpl l)

end ExplicitBounds
