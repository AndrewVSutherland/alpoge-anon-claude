import P.PointedCurveHeights.PointedCurveCells.CellsTrunc

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.DecreasingByTerminationByTheory
open HahnSeries (single)

variable {R : Type} [CommRing R]

def rangeSingle (b M : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  ∑ w ∈ Finset.range (M + 1), single ((w : ℤ) - b) (if w = 0 then 1 else c w)

open Classical in
def mvPolynomialInProof_617 (hF : ArithmeticFixedDegreeCarrier_3) (a b : ℕ) (y u : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  if h : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ CoeffCondition_2 a y ∧ CoeffCondition_2 b u then
    (hF R a b y u h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

open Classical in
def coeffConditionMvPolynomial_6 (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) (a b : ℕ) (ta : R) (y u : R⸨X⸩) : R⸨X⸩ :=
  if h : 0 < a ∧ 0 < b ∧ (a : R) * ta = 1 ∧ CoeffCondition_2 a y ∧ SupportCondition a b (mvPolynomialInProof_617 hF a b y u) then
    (hP R a b ta y (mvPolynomialInProof_617 hF a b y u) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

def smallInProof_4 (g : ℕ) (t : R) (a : ℕ) : R := ((small g / a : ℕ) : R) * t

section Construction
variable (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R)

def differentialEqAevalAeval : ℕ → R⸨X⸩
  | 0 => single (-(2 * g : ℕ) : ℤ) 1
  | k + 1 => coeffConditionMvPolynomial_6 hF hP (2 * g + k) (2 * g + k + 1) (smallInProof_4 g t (2 * g + k)) (differentialEqAevalAeval k)
      (rangeSingle (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))

def smallRangeSingle (h : ℕ) : R⸨X⸩ :=
  coeffConditionMvPolynomial_6 hF hP (2 * g) (2 * g + 1) (smallInProof_4 g t (2 * g)) (differentialEqAevalAeval hF hP g t x 0)
    (rangeSingle (2 * g + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1)))

def algebraMapIdentity (j : ℕ) : R⸨X⸩ :=
  if j = 0 then 1 else if j ∈ S then 0 else if j < 2 * g then smallRangeSingle hF hP g t x j - differentialEqAevalAeval hF hP g t x 1
    else differentialEqAevalAeval hF hP g t x (j - 2 * g)

end Construction

def coeffTerminationBy (g : ℕ) (b : ℕ → R⸨X⸩) (j : ℕ) : R⸨X⸩ :=
  if g = 0 ∨ j ≤ 4 * g + 1 then b j else
    b (2 * g) * coeffTerminationBy g b (j - 2 * g) -
      ∑ l : Fin j, (b (2 * g) * coeffTerminationBy g b (j - 2 * g)).coeff (-(l : ℤ)) • coeffTerminationBy g b l
termination_by j
decreasing_by all_goals omega

section Basic

theorem coeffConditionRangeSingle (b M : ℕ) (c : ℕ → R) : CoeffCondition_2 b (rangeSingle b M c) := by
  have key : ∀ n : ℤ, (rangeSingle b M c).coeff n = ∑ w ∈ Finset.range (M + 1),
      if n = (w : ℤ) - b then (if w = 0 then 1 else c w) else 0 := fun n => by
    unfold rangeSingle
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : n = (w : ℤ) - b
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact HahnSeries.coeff_single_of_ne h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [key, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp only [show ¬(-(b : ℤ) = (w : ℤ) - b) by omega, ↓reduceIte]
    · simp
  · rw [key]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [show ¬(n = (w : ℤ) - b) by omega, ↓reduceIte]

theorem rangeSingleIdentity (b M : ℕ) (c : ℕ → R) {w : ℕ} (hw : 1 ≤ w) (hWMemM : w ≤ M) :
    (rangeSingle b M c).coeff ((w : ℤ) - b) = c w := by
  unfold rangeSingle
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single w]
  · rw [HahnSeries.coeff_single_same]
    simp only [show w ≠ 0 by omega, ↓reduceIte]
  · intro w' _ hw'
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro hw'
    exact absurd (Finset.mem_range.2 (by omega)) hw'

theorem mvPolynomialInProof_515 (hF : ArithmeticFixedDegreeCarrier_3) {a b : ℕ} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hy : CoeffCondition_2 a y) (hu : CoeffCondition_2 b u) : SupportConditionAevalCondition a b y u (mvPolynomialInProof_617 hF a b y u) := by
  unfold mvPolynomialInProof_617
  split
  · exact (hF R a b y u ha hb hab hy hu).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, hab, hy, hu⟩ hn

theorem coeffConditionMvPolynomial_2 (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : CoeffCondition_2 a y) (hu : CoeffCondition_2 b u) :
    CoeffCondition_2 b (coeffConditionMvPolynomial_6 hF hP a b ta y u) ∧ MvPolynomialAevalCondition_4 a b y (coeffConditionMvPolynomial_6 hF hP a b ta y u) (mvPolynomialInProof_617 hF a b y u) := by
  have hs := (mvPolynomialInProof_515 hF ha hb hab hy hu).1
  unfold coeffConditionMvPolynomial_6
  split
  · exact (hP R a b ta y (mvPolynomialInProof_617 hF a b y u) ha hb ht hy hs).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, ht, hy, hs⟩ hn

theorem smallEqOne_2 {g a : ℕ} {t : R} (ht : small g * t = 1) (ha : 0 < a) (ha' : a ≤ 4 * g + 2) :
    (a : R) * smallInProof_4 g t a = 1 := by
  have hdvd : a ∣ small g := Nat.dvd_factorial ha
    (ha'.trans (Nat.le_self_pow (by norm_num) _))
  unfold smallInProof_4
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact ht

theorem coeffCondition_34 (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g + 1) : CoeffCondition_2 (2 * g + k) (differentialEqAevalAeval hF hP g t x k) := by
  induction k with
  | zero =>
    refine ⟨?_, fun n hn => ?_⟩
    · simp [differentialEqAevalAeval, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne (by push_cast at hn ⊢; omega)
  | succ k ih =>
    exact (coeffConditionMvPolynomial_2 hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
      (smallEqOne_2 ht (by omega) (by omega)) (ih (by omega)) (coeffConditionRangeSingle _ _ _)).1

theorem mvPolynomialGtAdd (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g) :
    MvPolynomialAevalCondition_4 (2 * g + k) (2 * g + k + 1) (differentialEqAevalAeval hF hP g t x k) (differentialEqAevalAeval hF hP g t x (k + 1))
      (mvPolynomialInProof_617 hF (2 * g + k) (2 * g + k + 1) (differentialEqAevalAeval hF hP g t x k)
        (rangeSingle (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))) := by
  exact (coeffConditionMvPolynomial_2 hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
    (smallEqOne_2 ht (by omega) (by omega)) (coeffCondition_34 hF hP x hg ht (by omega))
    (coeffConditionRangeSingle _ _ _)).2

theorem inrReduceIteEq {g j : ℕ} (b : ℕ → R⸨X⸩) (hj : j ≤ 4 * g + 1) : coeffTerminationBy g b j = b j := by
  rw [coeffTerminationBy]
  simp only [show g = 0 ∨ j ≤ 4 * g + 1 from Or.inr hj, ↓reduceIte]

theorem rangeIdentity_131 {g j : ℕ} (b : ℕ → R⸨X⸩) (hg : 0 < g) (hj : 4 * g + 1 < j) :
    coeffTerminationBy g b j = b (2 * g) * coeffTerminationBy g b (j - 2 * g) - ∑ l ∈ Finset.range j,
      (b (2 * g) * coeffTerminationBy g b (j - 2 * g)).coeff (-(l : ℤ)) • coeffTerminationBy g b l := by
  rw [coeffTerminationBy]
  simp only [show ¬(g = 0 ∨ j ≤ 4 * g + 1) by omega, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => (b (2 * g) * coeffTerminationBy g b (j - 2 * g)).coeff (-(l : ℤ)) •
    coeffTerminationBy g b l) j

end Basic

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.DecreasingByTerminationByTheory
