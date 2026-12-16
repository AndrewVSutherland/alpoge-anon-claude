module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open scoped BigOperators

namespace Arithmetic.WittVectorMethod.IntegerPointTransfer

def mvPolynomialInProof_373 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den

def numUniv {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

def maxNumInProof_3 {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den

theorem logEqHeight {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (maxNumInProof_3 t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm

theorem logBound_278 (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    intLogHeight a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)

theorem logLeCard_9 {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, maxNumInProof_3 t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (maxNumInProof_3 t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ maxNumInProof_3 t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (maxNumInProof_3 t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (logEqHeight t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp

theorem oneLeMaxNum {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, maxNumInProof_3 t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)

theorem numUnivEqMvPolynomial {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (numUniv t l : ℚ) = (mvPolynomialInProof_373 t : ℤ) * t l := by
  rw [numUniv, mvPolynomialInProof_373]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring

theorem padicValRatNeg (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  haveI := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := by
    intro hn
    have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h
    rw [r.reduced] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have h0 : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
  have h3 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, h0]
  omega

theorem mvPolynomialNumUniv : HeightLogHeightCondition_2 := by
  intro ι _ t B hB _
  classical
  refine ⟨(mvPolynomialInProof_373 t : ℤ), numUniv t, ?_, fun l => numUnivEqMvPolynomial t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < mvPolynomialInProof_373 t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (logBound_278 _ _ (oneLeMaxNum t) ?_).trans (logLeCard_9 t B hB)
    rw [Int.natAbs_natCast, mvPolynomialInProof_373]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (logBound_278 _ _ (oneLeMaxNum t) ?_).trans (logLeCard_9 t B hB)
    rw [numUniv, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq hvImpl hdivImpl
    have blowupInProof : q ∣ mvPolynomialInProof_373 t := by exact_mod_cast hdivImpl
    rw [mvPolynomialInProof_373] at blowupInProof
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp blowupInProof
    exact absurd (hvImpl l) (not_le.mpr (padicValRatNeg q hq (t l) hl))

end Arithmetic.WittVectorMethod.IntegerPointTransfer
