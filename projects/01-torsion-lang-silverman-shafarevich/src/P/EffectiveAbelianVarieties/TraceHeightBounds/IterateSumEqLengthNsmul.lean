import P.EffectiveAbelianVarieties.TraceHeightBounds.MonotoneFactorial

namespace ExplicitAbelianVarieties.ClosedImpl

open Finset

variable {H : ℕ → ℕ} {s x y z u v w i j k l m n : ℕ}

theorem ValuationCondition.le (h : ValuationCondition H) (b : ℕ) : b ≤ H b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h.2 b)

theorem ValuationCondition.powLeSize (h : ValuationCondition H) (o : i ≤ j) (b : ℕ) : H^[i] b ≤ H^[j] b :=
  Function.monotone_iterate_of_id_le h.le o b

class GenElimCondition (H : ℕ → ℕ) (s x : ℕ) (i : outParam ℕ) : Prop where
  le : ValuationCondition H → x ≤ H^[i] s

structure BelowInProof (H : ℕ → ℕ) (s i : ℕ) where
  val : ℕ
  level : GenElimCondition H s val i

attribute [instance] BelowInProof.level

namespace GenElimCondition

theorem lamInProof_2 (h : GenElimCondition H s x i) (o : i ≤ j) : GenElimCondition H s x j := ⟨fun g => (h.le g).trans (g.powLeSize o s)⟩

theorem algebraMapIdentity (h : x ≤ s) : GenElimCondition H s x 0 := ⟨fun _ => h⟩

theorem polynomialIdentity_2 [a : GenElimCondition H s x i] [b : GenElimCondition H s y j] (h : ∀ t, x ≤ t → y ≤ t → z ≤ (t + 2) ^ (t + 2)) :
    GenElimCondition H s z (max i j + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h _ ((a.lamInProof_2 (le_max_left i j)).le g) ((b.lamInProof_2 (le_max_right i j)).le g)).trans (g.2 _)⟩

theorem powBoundInProof_866 (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)

instance add [GenElimCondition H s x i] [GenElimCondition H s y j] : GenElimCondition H s (no_index (x + y)) (max i j + 1) :=
  polynomialIdentity_2 (x := x) (y := y) fun t _ _ => le_trans (by nlinarith) (powBoundInProof_866 t)

instance mul [GenElimCondition H s x i] [GenElimCondition H s y j] : GenElimCondition H s (x * y) (max i j + 1) :=
  polynomialIdentity_2 fun t a b => le_trans ((Nat.mul_le_mul a b).trans (by nlinarith)) (powBoundInProof_866 t)

instance pow [GenElimCondition H s x i] [GenElimCondition H s y j] : GenElimCondition H s (x ^ y) (max i j + 1) :=
  polynomialIdentity_2 (x := x) (y := y) fun t _ _ =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

instance instFactorialMax [GenElimCondition H s x i] : GenElimCondition H s x.factorial (max i i + 1) :=
  ⟨fun g => x.factorial_le_pow.trans ((pow (x := x) (y := x)).le g)⟩

theorem powLePowLeftLeAddLeft (h : x ≤ 10 ^ 4) : GenElimCondition H s x 2 := ⟨fun g => by
  have : 4 ≤ H s := (Nat.pow_le_pow_left (Nat.le_add_left 2 s) 2).trans ((powBoundInProof_866 s).trans (g.2 s))
  exact h.trans (le_trans (by norm_num) ((g.2 4).trans (g.1 this)))⟩

instance : GenElimCondition H s 0 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 1 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 2 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 3 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 4 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 5 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 8 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 9 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 10 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 16 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 32 2 := powLePowLeftLeAddLeft (by decide)
instance : GenElimCondition H s 48 2 := powLePowLeftLeAddLeft (by decide)

instance mprInProof {f : ℕ → ℕ} [a : GenElimCondition H s x i] [b : ∀ g : BelowInProof H s i, GenElimCondition H s (f g.val) j] :
    GenElimCondition H s (∑ g ∈ range x, f g) (max i j + 1) :=
  have : GenElimCondition H s (H^[j] s) j := ⟨fun _ => le_rfl⟩
  ⟨fun g => (sum_le_card_nsmul _ _ _ fun t o => (b ⟨t, ⟨fun _ => (mem_range.1 o).le.trans (a.le g)⟩⟩).le g).trans (by
    rw [card_range]
    exact (mul (x := x) (y := H^[j] s)).le g)⟩

instance instRangeSum {f : ℕ → ℕ} [GenElimCondition H s x i] [∀ g : BelowInProof H s i, GenElimCondition H s (f g.val) j] :
    GenElimCondition H s ((List.range x).map f).sum (max i j + 1) := mprInProof

theorem isTranscendenceBasisInProof (c : ℕ) (h : ∀ t, (∀ y j, j ≤ i → GenElimCondition H s y j → GenElimCondition H t y 0) → GenElimCondition H t x c) :
    GenElimCondition H s x (i + c) := ⟨fun g => by
  rw [add_comm, Function.iterate_add_apply]
  exact (h _ fun y j o a => algebraMapIdentity ((a.lamInProof_2 o).le g)).le g⟩

variable [a : GenElimCondition H s x i] [b : GenElimCondition H s y j] [c : GenElimCondition H s z k] [d : GenElimCondition H s u l] [e : GenElimCondition H s v m]
  [f : GenElimCondition H s w n] {r q : ℕ}

variable (x)

include a in
theorem leRfl_3 (h : ∀ t [GenElimCondition H t x 0], GenElimCondition H t r q) : GenElimCondition H s r (i + q) :=
  isTranscendenceBasisInProof q fun t o => @h t (o _ _ le_rfl a)

variable (y)

include a b in
theorem lift₂ (h : ∀ t [GenElimCondition H t x 0] [GenElimCondition H t y 0], GenElimCondition H t r q) : GenElimCondition H s r (max i j + q) :=
  isTranscendenceBasisInProof q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b)

variable (z)

include a b c in
theorem lift₃ (h : ∀ t [GenElimCondition H t x 0] [GenElimCondition H t y 0] [GenElimCondition H t z 0], GenElimCondition H t r q) :
    GenElimCondition H s r (max i (max j k) + q) :=
  isTranscendenceBasisInProof q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c)

variable (u)

include a b c d in
theorem maxInProof_42 (h : ∀ t [GenElimCondition H t x 0] [GenElimCondition H t y 0] [GenElimCondition H t z 0] [GenElimCondition H t u 0], GenElimCondition H t r q) :
    GenElimCondition H s r (max i (max j (max k l)) + q) :=
  isTranscendenceBasisInProof q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d)

variable (v)

include a b c d e in
theorem maxInProof_43 (h : ∀ t [GenElimCondition H t x 0] [GenElimCondition H t y 0] [GenElimCondition H t z 0] [GenElimCondition H t u 0] [GenElimCondition H t v 0], GenElimCondition H t r q) :
    GenElimCondition H s r (max i (max j (max k (max l m))) + q) := isTranscendenceBasisInProof q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)

variable (w)

include a b c d e f in
theorem maxInProof_67 (h : ∀ t [GenElimCondition H t x 0] [GenElimCondition H t y 0] [GenElimCondition H t z 0] [GenElimCondition H t u 0] [GenElimCondition H t v 0] [GenElimCondition H t w 0],
    GenElimCondition H t r q) : GenElimCondition H s r (max i (max j (max k (max l (max m n)))) + q) := isTranscendenceBasisInProof q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)
    (o _ _ (by omega) f)

end GenElimCondition

theorem GenElimCondition.xLeJump (g : ValuationCondition H) (h : GenElimCondition H s x i) (o : GenElimCondition H s i j) (p : j ≤ 99) : x ≤ jump H s :=
  (h.le g).trans (g.powLeSize ((o.lamInProof_2 p).le g) s)

theorem ValuationCondition.xLeJump (g : ValuationCondition H) (b : ℕ) : H b ≤ jump H b :=
  GenElimCondition.xLeJump (i := 1) g ⟨fun _ => le_rfl⟩ inferInstance (by decide)

theorem ValuationCondition.jumpImpl (g : ValuationCondition H) : ValuationCondition (jump H) :=
  ⟨fun _ _ o => (g.1.iterate _ o).trans (g.powLeSize (g.1.iterate 99 o) _), fun b => (g.2 b).trans (g.xLeJump b)⟩

theorem GenElimCondition.iterate {A : Type} {F : A → A} {P : ℕ → A → Prop} {a : A} (c : ℕ) (zero : P i a)
    (succ : ∀ j b, i ≤ j → P j b → P (j + c) (F b)) (n : ℕ) : P (i + n * c) (F^[n] a) := by
  induction n with
  | zero => simpa using zero
  | succ n o => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact succ _ _ le_self_add o

class IterateClass (H : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  le : ∀ n d, C n d ≤ H (n + d)

instance (priority := 100) GenElimCondition.valueImpl {C : ℕ → ℕ → ℕ} [h : IterateClass H C] [GenElimCondition H s x i] [GenElimCondition H s y j] :
    GenElimCondition H s (C x y) (max i j + 1 + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h.le x y).trans (g.1 ((GenElimCondition.add (x := x) (y := y)).le g))⟩

abbrev BoundCondition (H : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : Prop := IterateClass H fun k => IsLeftHeightTheory.bound (e k)

instance {e : ℕ → ℕ} [h : BoundCondition H fun _ => e] [a : GenElimCondition H s x i] : GenElimCondition H s (IsLeftHeightTheory.bound e x) (i + 1) :=
  ⟨fun g => by
    rw [Function.iterate_succ_apply']
    exact (h.le 0 x).trans (g.1 ((zero_add x).trans_le (a.le g)))⟩

theorem sumEqPow_5 (b k : ℕ) : ((flatMapComputableGt b k).map List.length).sum = (2 * b + 1) ^ k * k := by
  have : (flatMapComputableGt b k).length = (2 * b + 1) ^ k ∧ ∀ l ∈ flatMapComputableGt b k, l.length = k := by
    unfold flatMapComputableGt
    induction k with
    | zero => simp
    | succ k o =>
      have e : (AlgebraicNumberSetting.PrImpl.computableGt_9 b).length = 2 * b + 1 := by simp [AlgebraicNumberSetting.PrImpl.computableGt_9]
      rw [Function.iterate_succ_apply']
      refine ⟨by simp [List.length_flatMap, e, o.1, pow_succ], ?_⟩
      simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨l, hl, x, -, rfl⟩
      simp [o.2 l hl]
  rw [List.sum_eq_length_nsmul _ k (List.forall_mem_map.2 this.2), List.length_map, this.1, smul_eq_mul]

theorem IterateClass.bound {e : ℕ → ℕ → ℕ} [IterateClass H e] (g : ValuationCondition H) : BoundCondition (jump H) e :=
  ⟨fun k n => by
    have a : GenElimCondition H (k + n) n 0 := .algebraMapIdentity le_add_self
    refine (GenElimCondition.iterate (P := fun j b => GenElimCondition H (k + n) b j) 16 a (fun j b _ _ => ?_) (n + 1)).xLeJump g
      inferInstance (by decide)
    have : GenElimCondition H (k + n) k j := (GenElimCondition.algebraMapIdentity le_self_add).lamInProof_2 j.zero_le
    exact max_self j ▸ GenElimCondition.lift₂ b k fun _ => by
      unfold IsLeftHeightTheory.polynomialIdentity_2
      exact .lamInProof_2 inferInstance (by decide)⟩

end ExplicitAbelianVarieties.ClosedImpl
