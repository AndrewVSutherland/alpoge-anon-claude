import P.AbcPolynomialMethod.AbcStatements.Tower
import P.AbcPolynomialMethod.AbcNullCertificates.ConstantZero

namespace Arithmetic.E
open modularFormCard AbcStatement

namespace LamIdentityAbcStatementCondition

theorem towerBoundInProof_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith

theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundInProof_2 h y c)

theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundInProof_2 h 0 y)

def BelowInProof (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)

variable {h y c c' a b : ℕ}

theorem BelowInProof.mono (ha : BelowInProof h y c a) (hc : c ≤ c') : BelowInProof h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
theorem BelowInProof.lamInProof_2 (ha : BelowInProof h y c a) (hb : b ≤ a) : BelowInProof h y c b := hb.trans ha
theorem belowInProof (ha : a ≤ 2 ^ (y + c)) : BelowInProof h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowInProof h y 0 a :=
  belowInProof (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem BelowInProof.pow (ha : BelowInProof h y c a) (e : ℕ) : BelowInProof h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (towerBoundInProof_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem BelowInProof.mul (ha : BelowInProof h y c a) (hb : BelowInProof h y c' b) : BelowInProof h y (max c c' + 2) (a * b) :=
  (BelowInProof.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lamInProof_2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem BelowInProof.add (ha : BelowInProof h y c a) (hb : BelowInProof h y c' b) : BelowInProof h y (max c c' + 2) (a + b) := by
  refine (BelowInProof.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lamInProof_2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem BelowInProof.exp (ha : BelowInProof h y c a) : BelowInProof (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem BelowInProof.up (ha : BelowInProof h y c a) : BelowInProof (h + 1) y c a := ha.exp.lamInProof_2 Nat.lt_two_pow_self.le
theorem BelowInProof.belowMax (ha : BelowInProof (h + 1) y c a) (hb : BelowInProof h y c' b) : BelowInProof (h + 1) y (max c c' + 2) (a ^ b) :=
  (BelowInProof.mul (a := 2 ^ 2 ^ tower h (y + c)) le_rfl hb).exp.lamInProof_2
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem BelowInProof.isTranscendenceBasisInProof (ha : BelowInProof h y c a) : BelowInProof h (y + c) 0 a := ha
theorem BelowInProof.belowInProof_5 (ha : BelowInProof h (y + c) c' a) : BelowInProof h y (c + c') a := by
  rwa [BelowInProof, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowInProof h y 0 k)
include hy hk

theorem belowBlockSize : BelowInProof h y 30 (blockSize k) := by
  have n := @belowBelow h y hy
  have k1Impl := hk.add (n 1)
  have k2Impl := hk.add (n 2)
  exact (((n 32).mul (k1Impl.pow 2)).mul (((((n 128).mul (k2Impl.pow 2)).mul (k2Impl.pow 5)).add ((n 16).mul (k2Impl.pow 5))).add
    ((n 16).mul (k1Impl.pow 3)))).mono (by decide)

theorem belowConstantFamily_2 : BelowInProof (h + 1) y 80 (ConstantFamily.comparisonConstantDiagonal k) := by
  have n₀ := @belowBelow h y hy
  have n := @belowBelow (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).belowMax b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).belowMax ((n₀ 25).add b₀)).mul (E.belowMax (b₀.add (n₀ 2)))).belowMax ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.belowMax ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem belowConstantM : BelowInProof (h + 3) y 100 (constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant k) := by
  have n := @belowBelow (h + 1) y hy
  have D := (belowConstantFamily_2 (le_add_right hy) ((belowBelow hy 20).mul (hk.pow 4)).isTranscendenceBasisInProof).belowInProof_5
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem belowConstantZero : BelowInProof (h + 6) y 130 (constantZero k) := by
  have n := @belowBelow (h + 6) y hy
  have S : BelowInProof (h + 3) y 12 (ConstantTuple.constantSizeC (1000 * k ^ 8)) :=
    (((belowBelow hy 1000).mul (hk.pow 8)).add (belowBelow hy 4)).exp.exp.exp.mono (by decide)
  have M := (belowConstantM (le_add_right hy) S.isTranscendenceBasisInProof).belowInProof_5
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem monicConditionLePow (S N : ℕ) : MonicCondition.inlInProof_14 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [MonicCondition.inlInProof_14]
  | succ S ih =>
    rw [MonicCondition.inlInProof_14, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [MonicCondition.inlInProof_2, MonicCondition.inlInProof_14]
    nlinarith

theorem belowLamIdentity (d t : ℕ) : BelowInProof 7 (lamIdentity MonicCondition.submoduleInProof_50 d t) 300 (A0Impl d t) := by
  have e : lamIdentity MonicCondition.submoduleInProof_50 d t = 100 * lamIdentityMatrix d t := by rw [lamIdentity, lamIdentityMatrix, MonicCondition.submoduleIdentity_49]; ring
  have h1 := unfoldLe d t
  have h2 := mulBoundInProof_88 d t
  rw [A0Impl, matrixBlockSize, lamIdentityBlockSize, matrixInProof_63]
  generalize lamIdentity MonicCondition.submoduleInProof_50 d t = l at e ⊢
  generalize lamIdentityMatrix d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n := @belowBelow 1 l hy
  have L : BelowInProof 0 l 0 l := belowInProof Nat.lt_two_pow_self.le
  have R : BelowInProof 0 l 0 r := L.lamInProof_2 (by omega)
  have D : BelowInProof 0 l 0 d := L.lamInProof_2 (by omega)
  have m0 : 2 * MonicCondition.inlInProof_6 l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [MonicCondition.inlInProof_6, MonicCondition.mBImpl, MonicCondition.boundedDegreeMvPolynomial_6, pow_succ]
    omega
  have M : BelowInProof 0 l 8 (MonicCondition.inlInProof_6 l) := belowInProof (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : BelowInProof 0 l 8 (2 ^ (2 * MonicCondition.inlInProof_6 l)) := Nat.pow_le_pow_right two_pos m0
  have κ : BelowInProof 1 l 30 (MonicCondition.inlInProof_18 l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (MonicCondition.isAdicCompleteIdeal_2 + 2) (by decide))))).add (n₀ 1)).up.belowMax S).lamInProof_2 (monicConditionLePow _ _)).mono
      (by decide)
  have K : BelowInProof 1 l 40 (powEqMul d r MonicCondition.submoduleInProof_50 l (MonicCondition.inlInProof_6 l) (MonicCondition.inlInProof_18 l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ MonicCondition.submoduleInProof_50 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).belowMax (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (belowBlockSize (le_add_right hy) K.isTranscendenceBasisInProof).belowInProof_5
  have B := (belowConstantZero (le_add_right hy) O.isTranscendenceBasisInProof).belowInProof_5
  have C : BelowInProof 0 l 20 (r * F.arithmeticInProof_18 d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @belowBelow 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem lamIdentityLePow_2 (d t : ℕ) : lamIdentity MonicCondition.submoduleInProof_50 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : lamIdentity MonicCondition.submoduleInProof_50 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lamIdentity, MonicCondition.submoduleIdentity_49]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end LamIdentityAbcStatementCondition
open LamIdentityAbcStatementCondition

theorem towerBoundInProof_4 (d n : ℕ) : A0Impl d n ≤ tower 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (belowLamIdentity d n) (monotoneTower 9 ((Nat.add_le_add_left (by decide) _).trans (lamIdentityLePow_2 d n)))

theorem towerBoundInProof_22 (n : ℕ) : submoduleMatrix_5 n ≤ tower 10 (2 ^ 15 * (n + 2)) := by
  have h3 : BelowInProof 8 (lamIdentity MonicCondition.submoduleInProof_50 1 n) 2 3 := belowInProof (by rw [pow_add]; have := Nat.two_pow_pos (lamIdentity MonicCondition.submoduleInProof_50 1 n); omega)
  exact le_trans ((h3.belowMax (belowLamIdentity 1 n)).mono (c' := 302) (by decide)) (monotoneTower 10 (lamIdentityLePow_2 1 n))

theorem relativeAbcWithCoarseTower (h : ∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (A0Impl d n)) : RelativeAbcWithCoarseTower := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundInProof_4 d n)) (zero_le_one.trans (oneBound_5 F))))

theorem naturalAbcWithCoarseTower (h : ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (submoduleMatrix_5 n)) : NaturalAbcWithCoarseTower := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerBoundInProof_22 n)) (by positivity))

end Arithmetic.E
