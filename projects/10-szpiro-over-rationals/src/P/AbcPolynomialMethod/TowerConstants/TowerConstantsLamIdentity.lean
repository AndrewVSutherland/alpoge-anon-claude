import P.AbcPolynomialMethod.TowerConstants.SizeSizes
import P.AbcPolynomialMethod.TowerConstants.LamIdentityMonicConditionCondition

namespace Arithmetic.SubIffFamCondition_2
open E modularFormCard E.LamIdentityAbcStatementCondition WittCoordinateVanishing
open TowerConstantsImpl (belowInProof_3)

theorem belowInProof_4 {y c y' a : ℕ} (h : BelowInProof 0 y c a) (le : y + c ≤ y') : BelowInProof 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem belowInProof_7 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : BelowInProof 0 y 0 a :=
  belowInProof (h.trans (Nat.pow_le_pow_right two_pos le))

theorem belowConstantFamily {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : BelowInProof 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : BelowInProof 0 y 0 K) : BelowInProof 0 (y + 3 * i + 100) 0 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n := @belowBelow 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : BelowInProof 0 y 0 (a ^ 2) := belowInProof_7 ha hi
  have A : BelowInProof 0 y 0 a := b.lamInProof_2 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := belowInProof_3
    (((belowInProof_3 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (belowInProof_3 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, BelowInProof 0 y c z → c ≤ 30 → BelowInProof 0 (y + 2 * i + 30) 0 z := fun h hc => belowInProof_4 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (belowInProof_4 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := belowInProof_3 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact belowInProof_4 ((((belowInProof_4 X (show _ ≤ y + 3 * i + 60 by omega)).mul (belowInProof_4 Z (by omega))).add
    (belowInProof_4 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem maxLePow_31 {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * DenseGeometryEstimates.maxInProof_36 a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : DenseGeometryEstimates.maxInProof_24 a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold DenseGeometryEstimates.maxInProof_24 maxInProof_2
    omega
  have hh : DenseGeometryEstimates.maxInProof_24 a * DenseGeometryEstimates.maxInProof_23 a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold DenseGeometryEstimates.maxInProof_23; omega)).trans_eq (by ring)
  rw [DenseGeometryEstimates.maxInProof_36, show P ^ 3 = P * P * P by ring]
  omega

theorem belowInProof_49 {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : BelowInProof 0 y 0 k) : BelowInProof 0 (y + 10 * j + 200) 0 (constantFamilyComparisonConstant_2 a k) := by
  have n := @belowBelow 0 y hy
  have ha2Impl : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : BelowInProof 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := belowConstantFamily (y := y + 6) (by omega) ha2Impl (by omega) (belowInProof_4 (belowInProof_3 h2 ha2Impl) (by omega))
    K.isTranscendenceBasisInProof
  have m := ((belowInProof_4 (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((belowInProof_4 (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact belowInProof_4 (belowInProof_3 Q (maxLePow_31 ha)) (by omega)

theorem belowInProof_12 {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : BelowInProof 0 (2 * x + 100) 0 k) :
    BelowInProof 0 (50 * x + 500) 0 (towerConstantsSize a k) := by
  have n := @belowBelow 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : BelowInProof 0 (10 * x + 140) 0 (towerConstantsSize_2 (6 * a ^ 2) (1000 * k ^ 8)) :=
    belowInProof_4 (belowInProof_3
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := belowInProof_4 (belowInProof_49 (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @belowBelow 0 (50 * x + 450) (by omega) 1
  have A := belowInProof_4 (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact belowInProof_4 (((A.mul (((M.add one).mul (belowInProof_4 T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem belowBlockSize_5 {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : MonicCondition.inlInProof_6 l + 1 ≤ 2 ^ x) :
    BelowInProof 0 (2 * x + 100) 0 (blockSize (powEqMul d r MonicCondition.submoduleInProof_50 l (MonicCondition.inlInProof_6 l) (factorialInProof_7 l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → BelowInProof 0 x 0 a := fun h => belowInProof (h.trans Nat.lt_two_pow_self.le)
  have n := @belowBelow 0 x hx
  have M : BelowInProof 0 x 0 (MonicCondition.inlInProof_6 l + 1) := belowInProof hm
  have prodEqMul : 2 * MonicCondition.inlInProof_6 l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (MonicCondition.isAdicCompleteIdeal_2 + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, BelowInProof 0 x c z → c ≤ 20 → BelowInProof 0 (x + (x + 1)) 0 z := fun h hc => belowInProof_4 h (by omega)
  have fac : BelowInProof 0 (x + (x + 1)) 1 (2 * MonicCondition.inlInProof_6 l).factorial :=
    (belowInProof_3 (belowInProof prodEqMul) prodEqMul).lamInProof_2 (Nat.factorial_le_pow _)
  have κ : BelowInProof 0 (x + (x + 1)) 20 (factorialInProof_7 l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (belowInProof_3 (N.add (n 1)) prodEqMul)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : BelowInProof 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    belowInProof_3 ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : BelowInProof 0 (x + (x + 1)) 40 (powEqMul d r MonicCondition.submoduleInProof_50 l (MonicCondition.inlInProof_6 l) (factorialInProof_7 l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n MonicCondition.submoduleInProof_50 (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact belowInProof_4 (belowBlockSize (by omega) K.isTranscendenceBasisInProof) (by omega)

theorem towerConstantsLamIdentity : SubIffFamCondition_2.LamIdentityAbcStatementCondition := by
  intro d t
  have hs := (TowerConstantsImpl.lamIdentityMonicCondition d t).2.1
  have el : lamIdentity MonicCondition.submoduleInProof_50 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lamIdentity, MonicCondition.submoduleIdentity_49]; ring
  have erImpl : lamIdentityMatrix d t = 88 * (2 ^ d * (t + 2)) := by rw [lamIdentityMatrix]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = lamIdentity MonicCondition.submoduleInProof_50 d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : BelowInProof 0 (2 * x + 100) 0 (size d t) :=
    belowBlockSize_5 (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := belowInProof_12 (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → BelowInProof 0 (50 * x + 500) 0 a := fun h =>
    belowInProof_7 (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := lamIdentityMatrix d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @belowBelow 0 (50 * x + 500) (by omega)
  have C : BelowInProof 0 (50 * x + 500) 20 (lamIdentityMatrix d t * F.arithmeticInProof_18 d (lamIdentityMatrix d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : lamIdentity_6 towerConstantsSize d t + 1 ≤ AbcStatement.tower 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (belowInProof_4 Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have e5 : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (monotoneTower 2 (by rw [e5]; omega)))

end Arithmetic.SubIffFamCondition_2
