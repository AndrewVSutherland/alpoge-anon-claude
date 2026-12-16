import P.SiegelModularVarieties.ThetaSeriesAnalysis.ContainsSpecialLinear

set_option autoImplicit false
namespace SiegelOptimalBounds

theorem tailIdentity (k x : ℕ) : iteratedTower k x = MaxSynthPendingDepthDifferentiableTheory.iteratedTower k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedTower, MaxSynthPendingDepthDifferentiableTheory.iteratedTower, ih]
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
theorem addIdentity_47 (k R : ℕ) : E (k + 1) R = iteratedTower (E k R) (E k R) := rfl
theorem rIdentity_4 (R : ℕ) : E 0 R = R := rfl
theorem addIdentity_3 (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [addIdentity_47, ih, Nat.add_right_comm, addIdentity_47]
theorem monotoneNatOfLeSuccXBoundLe {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => xBound _ _) h
theorem rBound (k R : ℕ) : R ≤ E k R := monotoneNatOfLeSuccXBoundLe (Nat.zero_le k) R
theorem stepIffWIdentityLe (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (monotoneNatOfLeSuccAddBoundLe ih _).trans (succPowLePowRightLe _ ih)
theorem ContainsSpecialLinearImpl.mono {R R' : ℕ} (h : ContainsSpecialLinearImpl R) (h' : R ≤ R') : ContainsSpecialLinearImpl R' := le_trans h h'
theorem ContainsSpecialLinearImpl.E {R : ℕ} (h : ContainsSpecialLinearImpl R) (k : ℕ) : ContainsSpecialLinearImpl (E k R) := h.mono (rBound k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (monotoneNatOfLeSuccXBoundLe hjk R)
theorem cardLeMinpoly {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (rBound k R)
theorem castLeRBound {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (monotoneNatOfLeSuccXBoundLe hjk R))
theorem xBound_4 {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (rBound k R))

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
theorem polynomialIdentity_2 {k R a : ℕ} (hR : ContainsSpecialLinearImpl R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (monotoneNatOfLeSuccAddBoundLe (le_trans (by norm_num) (hR.E k)) _)
theorem integralBoundEqMin {R a : ℕ} (hR : ContainsSpecialLinearImpl R) (h : Le 99 R a) : a ≤ E 1 R := polynomialIdentity_2 (k := 0) hR h
theorem isHomogeneousEqMatrix {R n : ℕ} (hR : ContainsSpecialLinearImpl R) (hn : n ≤ R) : iteratedTower (99 * n) R ≤ E 2 R :=
  (monotoneNatOfLeSuccAddBoundLe (integralBoundEqMin hR ((Le.mul Le.ackBound (Le.subInProof_2 hn) : Le 1 R _).mono)) R).trans (succPowLePowRightLe _ (rBound 1 R))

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
theorem xLeAdd {k R : ℕ} {x : ℝ} (hR : ContainsSpecialLinearImpl R) (h : AbsOfNonnegLeRflCondition 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (polynomialIdentity_2 hR h2))

example {R a b : ℕ} (hR : ContainsSpecialLinearImpl R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := cardLeMinpoly 4 ha
  have hb : b ≤ E 4 R := up hb
  refine polynomialIdentity_2 hR ?_
  repeat' first | exact Le.subInProof_2 ha | exact Le.subInProof_2 hb | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial

theorem ValuationCondition.factorialBound {g M b : ℕ} (h : ValuationCondition g M b) : ContainsSpecialLinearImpl b :=
  le_trans (le_trans (show 65536 ≤ iteratedTower 2 4 from le_rfl) ((succPowLePowRightLe 2 (by omega)).trans (monotoneNatOfLeSuccAddBoundLe (by norm_num) _)))
    (h.low.trans h.le.1)
theorem ValuationCondition.subalgebraBound_2 {g M b : ℕ} (h : ValuationCondition g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((xBound 3 _).trans (h.low.trans h.le.1))
theorem ValuationCondition.aIdentity {g M b : ℕ} (h : ValuationCondition g M b) : 0 < M := h.maxIdentity.1

end SiegelOptimalBounds
