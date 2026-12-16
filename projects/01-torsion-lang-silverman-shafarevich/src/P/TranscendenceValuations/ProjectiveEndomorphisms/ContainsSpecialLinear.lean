import P.TranscendenceValuations.ProjectiveEndomorphisms.IteratedTower
set_option autoImplicit false

namespace EffectiveElimination
def ContainsSpecialLinearImpl (R : ℕ) : Prop := 65536 ≤ R
theorem addEqPow (k x : ℕ) : iteratedTower (k + 1) x = 2 ^ iteratedTower k x := rfl
theorem addIdentity_19 (a b x : ℕ) : iteratedTower a (iteratedTower b x) = iteratedTower (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [addEqPow, ih, Nat.add_right_comm, addEqPow]
theorem monotoneNatOfLeSuccAddBoundLe {a b : ℕ} (h : a ≤ b) (x : ℕ) : iteratedTower a x ≤ iteratedTower b x :=
  monotone_nat_of_le_succ (f := fun k => iteratedTower k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem xBound (k x : ℕ) : x ≤ iteratedTower k x := monotoneNatOfLeSuccAddBoundLe (Nat.zero_le k) x
theorem succPowLePowRightLe (k : ℕ) {x y : ℕ} (h : x ≤ y) : iteratedTower k x ≤ iteratedTower k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem ContainsSpecialLinearImpl.mono {R R2Impl : ℕ} (h : ContainsSpecialLinearImpl R) (h2 : R ≤ R2Impl) : ContainsSpecialLinearImpl R2Impl := le_trans h h2
def Le (j R a : ℕ) : Prop := ContainsSpecialLinearImpl R → a ≤ iteratedTower j R
theorem idealLeValuationBound {x : ℕ} (h : ContainsSpecialLinearImpl x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem ContainsSpecialLinearImpl.mapDomainEqDegree {R : ℕ} (h : ContainsSpecialLinearImpl R) (j : ℕ) : ContainsSpecialLinearImpl (iteratedTower j R) := h.mono (xBound j R)
namespace Le
variable {j R a b : ℕ}
theorem subInProof_2 (h : a ≤ R) : Le j R a := fun _ => h.trans (xBound j R)
theorem ackBound (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (xBound j R)
theorem mvPolynomialOfNat (h : a ≤ 65536) : Le j R a := ackBound h
theorem lamInProof_2 (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (monotoneNatOfLeSuccAddBoundLe hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (idealLeValuationBound (hR.mapDomainEqDegree j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := idealLeValuationBound (hR.mapDomainEqDegree j); have h4 : 65536 ≤ iteratedTower j R := hR.mapDomainEqDegree j
  rw [addEqPow]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ iteratedTower j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (iteratedTower j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ iteratedTower (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (idealLeValuationBound (hR.mapDomainEqDegree j)))
theorem primrecGtFactorial (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).lamInProof_2 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem intermediateFieldGt (ha : Le j R a) : Le j R (a - b) := ha.lamInProof_2 (Nat.sub_le _ _)
theorem mprInProof {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (idealLeValuationBound (hR.mapDomainEqDegree j)))
end Le
def AbsOfNonnegLeRflCondition (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace AbsOfNonnegLeRflCondition
variable {j R b : ℕ} {x y : ℝ}
theorem subInProof_2 (h0 : 0 ≤ x) (h : x ≤ R) : AbsOfNonnegLeRflCondition j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.subInProof_2 le_rfl⟩
theorem ackBound (h : |x| ≤ 65536 := by norm_num) : AbsOfNonnegLeRflCondition j R x := ⟨65536, by exact_mod_cast h, Le.ackBound⟩
theorem ofRealIdentity_3 (h : Le j R b) : AbsOfNonnegLeRflCondition j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem lamInProof_2 (h : |x| ≤ |y|) (hy : AbsOfNonnegLeRflCondition j R y) : AbsOfNonnegLeRflCondition j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : AbsOfNonnegLeRflCondition j R x) (hjk : j ≤ k := by norm_num) : AbsOfNonnegLeRflCondition k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : AbsOfNonnegLeRflCondition j R x) (hy : AbsOfNonnegLeRflCondition j R y) : AbsOfNonnegLeRflCondition (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : AbsOfNonnegLeRflCondition j R x) (hy : AbsOfNonnegLeRflCondition j R y) : AbsOfNonnegLeRflCondition (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : AbsOfNonnegLeRflCondition j R x) (hb : Le j R b) : AbsOfNonnegLeRflCondition (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : AbsOfNonnegLeRflCondition j R x) (hy : AbsOfNonnegLeRflCondition j R y) : AbsOfNonnegLeRflCondition j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem mulIdentityNatAbs (hx : AbsOfNonnegLeRflCondition j R x) : AbsOfNonnegLeRflCondition j R |x| := hx.lamInProof_2 (abs_abs x).le
theorem exp (hx : AbsOfNonnegLeRflCondition j R x) : AbsOfNonnegLeRflCondition (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.ackBound h2⟩
theorem primeLogbPrime (hx : AbsOfNonnegLeRflCondition j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.lamInProof_2 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end AbsOfNonnegLeRflCondition

def T (k x : ℕ) : ℕ := iteratedTower k (x + 65536)
theorem containsSpecialLinear (k x : ℕ) : ContainsSpecialLinearImpl (T k x) := (Nat.le_add_left _ _).trans (xBound k _)
theorem xBound_2 (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (xBound k _)
theorem unfoldContainsSpecialLinearLe {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (monotoneNatOfLeSuccAddBoundLe h _).trans (succPowLePowRightLe _ (Nat.add_le_add_right h' _))
theorem boxInProof {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (unfoldContainsSpecialLinearLe hjk hxy)
theorem cardLeMinpoly {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (xBound_2 k x)
theorem cMFieldProperties {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  boxInProof ((h (containsSpecialLinear k x)).trans_eq (addIdentity_19 j k _)) hn le_rfl
theorem xLeAdd {a : ℝ} {n x : ℕ} (j k : ℕ) (h : AbsOfNonnegLeRflCondition j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self a).trans h1).trans (Nat.cast_le.2 (cMFieldProperties j k h2 hn))
theorem Le.T {j R a : ℕ} (k : ℕ) (h : Le j R a) : Le (k + (j + 1)) R (T k a) := fun hR =>
  (succPowLePowRightLe k ((h.add Le.ackBound) hR)).trans_eq (addIdentity_19 _ _ _)
theorem addBound_16 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x := cMFieldProperties (j + (0 + 1)) k ((Le.subInProof_2 h).T j)
theorem powLeAdd_40 (j n x : ℕ) : (T j)^[n] x ≤ T ((j + 1) * n) x := by
  induction n with
  | zero => exact xBound_2 _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact boxInProof (addBound_16 ih) (le_of_eq (by ring))
theorem addBound_393 (k x : ℕ) : x + k ≤ iteratedTower k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)
theorem addBound_131 (k x : ℕ) : T k x ≤ iteratedTower (k + x + 4) 1 := by
  rw [← addIdentity_19, ← addIdentity_19, T, add_comm]
  exact succPowLePowRightLe _ (addBound_393 x _)

example {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ T 3 x) : (a + 2) ^ b * b.factorial + 7 ≤ T 20 x := by
  have ha := cardLeMinpoly 3 ha
  refine cMFieldProperties 9 3 ?_
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial

end EffectiveElimination
