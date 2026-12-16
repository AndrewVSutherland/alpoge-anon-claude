import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem
import P.AbcPolynomialMethod.TowerConstants.Below
import P.AbcPolynomialMethod.TowerConstants.RelativeInequalityAtTowerCondition2
import P.AbcPolynomialMethod.TowerConstants.RelativeInequalityAtTowerCondition
import P.AbcPolynomialMethod.TowerConstants.CoprimeLogbCondition

namespace Arithmetic.DepZMODTheory
open AbcStatement

theorem addBound_116 {h h' x y : ℕ} (hh : h ≤ h') (hx : x ≤ y) : tower h x ≤ tower h' y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction i with
  | zero => exact E.LamIdentityAbcStatementCondition.monotoneTower h hx
  | succ i ih => exact (ih (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

theorem primrecTower (h : ℕ) : Primrec (tower h) := by
  induction h with
  | zero => exact .id
  | succ h ih => exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) ih

theorem abcStatementRelativeInequalityAt_2 {d : ℕ} {ε A A' : ℝ} (h : RelativeInequalityAt d ε A) (hA : A ≤ A') : RelativeInequalityAt d ε A' := fun F _ _ hF x h0 h1 =>
  (h F hF x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (zero_le_one.trans (modularFormCard.oneBound_5 F))))

theorem naturalInequalityAtTower {h x : ℕ} (n : ℕ) (hh : 3 ≤ h) (hx : 12 * n + 90 ≤ x) : NaturalInequalityAt (1 / (n + 1)) (tower h x : ℕ) :=
  fun a b c ha hb hab e => (abcInequalityRationals n a b c ha hb hab e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (addBound_116 hh hx)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem relativeInequalityAtTower {h c : ℕ} (d t : ℕ) (hh : 2 ≤ h) (hc : 2500 ≤ c) : RelativeInequalityAt d (1 / (t + 1)) (tower h (c * 2 ^ d * (t + 2)) : ℕ) :=
  abcStatementRelativeInequalityAt_2 (explicitRelativeAbc d t) (Nat.cast_le.2 (addBound_116 hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))))

theorem leRflNaturalAbcWithCoarseTower : NaturalInequalityAtTowerCondition_2 := fun n => naturalInequalityAtTower n le_rfl (by omega)
theorem leRflNaturalAbcWithCoarseTower_2 : NaturalInequalityAtTowerCondition := fun n => naturalInequalityAtTower n le_rfl (by omega)
theorem naturalAbcWithCoarseTower_2 : NaturalInequalityAtTowerCondition_3 := fun n => naturalInequalityAtTower n (by norm_num) (by omega)
theorem abcStatementNaturalAbcWithCoarse : NaturalAbcWithCoarseTower := fun n => naturalInequalityAtTower n (by norm_num) (by omega)
theorem abcStatementComputableNaturalAbc : ComputableNaturalAbc :=
  ⟨fun n => tower 3 (12 * n + 90), ((primrecTower 3).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 12) .id) (.const 90))).to_comp, abcInequalityRationals⟩
theorem logNatCastNonnegLogarithmicRadical : CoprimeLogbCondition_2 := fun a b c ha hb hab e hc hl => by
  have h := Real.log_natCast_nonneg c
  exact (logarithmicRadicalBound a b c ha hb hab e hc (by linarith)).trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))

theorem leRflRelativeAbcWithCoarseTower : RelativeInequalityAtTowerCondition := fun d t => relativeInequalityAtTower d t le_rfl (by norm_num)
theorem relativeAbcWithCoarseTowerPowAdd : RelativeInequalityAtTowerCondition_2 := fun d t => relativeInequalityAtTower d t (by norm_num) (by norm_num)
theorem abcStatementRelativeAbcWithCoarse : RelativeAbcWithCoarseTower := fun d t => by
  rw [pow_add, mul_comm (2 ^ d)]
  exact relativeInequalityAtTower d t (by norm_num) (by norm_num)
theorem abcStatementComputableRelativeAbc_6 : ComputableRelativeAbc := by
  have pow : Primrec fun d : ℕ => 2 ^ d := primrecTower 1
  have top (c : ℕ) : Primrec₂ fun d t : ℕ => tower 2 (c * 2 ^ d * (t + 2)) :=
    (primrecTower 2).comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c) (pow.comp .fst))
      (Primrec.nat_add.comp .snd (.const 2)))
  exact ⟨_, (top 2500).to_comp, explicitRelativeAbc⟩
theorem abcStatementComputableRelativeAbc_2 : ComputableRelativeAbcFixedExponent :=
  let ⟨A, hA, h⟩ := abcStatementComputableRelativeAbc_6
  ⟨_, fun d => A d 0, hA.comp .id (.const 0), fun d => h d 0⟩
theorem iocLeB : UniformImpl := fun ε hε d => by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun F _ _ hF x h0 h1 => (explicitRelativeAbc d t F hF x h0 h1).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abcStatementNonneg x)) le_rfl)⟩

end Arithmetic.DepZMODTheory
