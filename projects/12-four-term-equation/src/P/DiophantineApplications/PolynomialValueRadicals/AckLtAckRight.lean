import P.DiophantineApplications.PolynomialValueRadicals.Frame
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries6
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries7

namespace Arithmetic.LevelSeven.ExplicitInequalitiesImpl
open Corollaries

theorem ackBound_38 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))

theorem ackBound_23 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (b + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h

theorem addLePow_206 {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : ack 4 (x + 3) ≤ y) :
    a + b ≤ y ∧ a * b ≤ y ∧ a ^ b ≤ y := by
  have p : ∀ y, 2 * 2 ^ y ≤ ack 3 y := fun y => by
    have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
  have q : ∀ y z, y ≤ z → 2 ^ y ≤ ack 3 z := fun y z h => by
    have := p y; have : ack 3 y ≤ ack 3 z := ack_mono_right 3 h; omega
  have l : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have h1 : x + x ≤ ack 3 x := by have := p x; omega
  have h2 : x * x ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul l l).trans (pow_add 2 x x ▸ q _ _ h1)
  have h3 : a ^ b ≤ ack 3 (ack 3 (ack 3 x)) := (Nat.pow_le_pow_left (ha.trans l) b).trans
    (pow_mul 2 x b ▸ q _ _ ((Nat.mul_le_mul_left x hb).trans h2))
  have h4 : ack 3 (ack 3 (ack 3 x)) ≤ y := (ackBound_23 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega

theorem addLeAck {a b x : ℕ} (m : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ ack (m + 7) x ∧ a * b ≤ ack (m + 7) x ∧ a ^ b ≤ ack (m + 7) x :=
  addLePow_206 ha hb ((ackBound_38 4 x 3).trans (ack_mono_left x (by omega)))

theorem powLeAck_8 (b : ℕ) : (b + 2) ^ (b + 2) ≤ (ack 4)^[5] b := by
  refine (addLePow_206 le_rfl le_rfl (ack_mono_right 4 (?_ : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega

structure Le (m j x a : ℕ) : Prop where
  le : a ≤ (ack (m + 7))^[j] x

variable {m i j x a b : ℕ}
theorem Le.polynomialIdentity_2 {c : ℕ} (h : c ≤ ack (m + 7) ((ack (m + 7))^[j] x)) : Le m (j + 1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a + b) := .polynomialIdentity_2 (addLeAck m ha.le hb.le).1
theorem Le.mul (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a * b) := .polynomialIdentity_2 (addLeAck m ha.le hb.le).2.1
theorem Le.pow (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a ^ b) := .polynomialIdentity_2 (addLeAck m ha.le hb.le).2.2
theorem Le.polynomialIdentityAckLeAck {k : ℕ} (h : b ≤ ack k a) (hk : k ≤ m + 7) (ha : Le m j x a) : Le m (j + 1) x b :=
  .polynomialIdentity_2 (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha : Le m i x a) (h : i ≤ j) : Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .polynomialIdentity_2 (k.le.trans (lt_ack_right _ _).le)
theorem Le.algebraMapIdentity (h : a ≤ x) : Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha : Le m j x a) (hb : Le m j x b) : Le m j x (max a b) := ⟨max_le ha.le hb.le⟩

macro "lLeSubring" : tactic => `(tactic| repeat' first
  | exact Le.mono (by with_reducible assumption) (by omega)
  | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))

theorem finiteDimensionalLeDegree {e H n : ℕ} (hx : 4 ≤ x) (he : Le 0 j x e) (hH : Le 0 j x H) (hn : Le 0 j x n) :
    (Le 0 (j + 30) x (corollariesInProof_95 e) ∧ Le 0 (j + 30) x (corollariesInProof_100 e H + H) ∧ Le 0 (j + 30) x (e * (n + 1))) ∧
    Le 0 (j + 30) x (corollariesInProof_91 e H n) ∧ Le 0 (j + 30) x (corollariesInProof_36 e H n) ∧
    Le 0 (j + 30) x (corollariesInProof_102 e H) ∧ Le 0 (j + 30) x (factorialInProof_8 e H) := by
  have a : Le 0 (j + 4) x (corollariesInProof_176 e H) := by unfold corollariesInProof_176; lLeSubring
  have b : Le 0 (j + 18) x (corollariesInProof_291 e H) := by
    unfold corollariesInProof_291; rw [corollariesInProof_176.eq_1 (2 * e + 1)]; unfold corollariesInProof_191 corollariesInProof_325 corollariesInProof_155; lLeSubring
  have c : Le 0 (j + 5) x (corollariesInProof_165 e H) := by unfold corollariesInProof_165; lLeSubring
  have d : Le 0 (j + 12) x (corollariesInProof_254 e H) := by unfold corollariesInProof_254; lLeSubring
  unfold corollariesInProof_95 corollariesInProof_100 corollariesInProof_115 corollariesInProof_91 corollariesInProof_36 corollariesInProof_102 factorialInProof_8
    corollariesInProof_54 arithmeticAbelianHeights_7 corollariesInProof_96 corollariesInProof_250
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> lLeSubring

theorem sizeBound_10 (hx : 4 ≤ x) (k : ℕ) : ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j + 32 * k + 30) x (maxDescendedBlowupData_2 k (e, H, n)) ∧ Le 0 (j + 32 * k + 30) x (maxDescendedBlowupData k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (finiteDimensionalLeDegree hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, s3Impl⟩, s4Impl, cardGt, -⟩ := finiteDimensionalLeDegree hx he hH hn
    have synthInstanceCheckSynthOrder : Le 0 (j + 30) x (corollariesInProof_100 e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 synthInstanceCheckSynthOrder s3Impl
    refine ⟨(s4Impl.mono (by omega)).max (t1.mono (by omega)), (cardGt.mono (by omega)).max ?_⟩
    exact ((t2.add ((finiteDimensionalLeDegree hx s1 synthInstanceCheckSynthOrder s3Impl).2.2.2.1.mono (by omega))).add
      ((finiteDimensionalLeDegree hx s1 s2 s3Impl).2.2.2.2.mono (by omega))).mono (by omega)

theorem sqrtLeExp {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (hx : 84 ≤ x) : Le 5 19 x (bound x ((x + 3) ^ 3) G (corollariesInProof_10 corollariesInProof_24 corollariesInProof_27 K)) ∧
      Le 5 19 x (2 * boundRangeBound_2 ((x + 3) ^ 3) + 2) := by
  have hn : Le 5 2 x ((x + 3) ^ 3) := by lLeSubring
  generalize (x + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (boundRangeBound_2 n) := by unfold boundRangeBound_2; lLeSubring
  have h2 : Le 5 4 x (boundRange n) := by unfold boundRange; lLeSubring
  have h3 : Le 5 6 x (G (boundRange n ^ 4)) := .polynomialIdentityAckLeAck (hG _) le_rfl (by lLeSubring)
  have h4 : Le 5 7 x (oneLeMulOfOneLeOfOneLe_3 n + 1) := by unfold oneLeMulOfOneLeOfOneLe_3; lLeSubring
  have h5 : Le 5 7 x (2 * boundRangeBound_2 n) := by lLeSubring
  have h6Impl : Le 5 4 x (6 * n ^ 2) := by lLeSubring
  have h7 : Le 5 16 x ((Finset.range (6 * n ^ 2 + 1)).sup fun d =>
      corollariesInProof_10 corollariesInProof_24 corollariesInProof_27 K d (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n)) := ⟨Finset.sup_le fun d hd => by
    have hd : Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans h6Impl.le⟩
    have hy : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := sizeBound_10 (Le.algebraMapIdentity (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = y at hy a b
    have a : Le 5 9 x (corollariesInProof_24 d (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n)) := .polynomialIdentityAckLeAck (a.le.trans (ackBound_23 _ _ _)) (by omega) (by lLeSubring)
    have b : Le 5 9 x (corollariesInProof_27 d (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n)) := .polynomialIdentityAckLeAck (b.le.trans (ackBound_23 _ _ _)) (by omega) (by lLeSubring)
    have c : Le 5 13 x (K (corollariesInProof_24 d (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n))) := .polynomialIdentityAckLeAck (hK _) (by omega) (by lLeSubring)
    refine Le.le ?_
    unfold corollariesInProof_10; lLeSubring⟩
  unfold bound boundRangeBound
  constructor <;> lLeSubring

theorem boundLeAck {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (he : x = ack 12 8) {R k : ℕ} (hR : R ≠ 0) (hk : k ≤ 2 * boundRangeBound_2 ((x + 3) ^ 3) + 2) :
    bound x ((x + 3) ^ 3) G (corollariesInProof_10 corollariesInProof_24 corollariesInProof_27 K) * R ^ k ≤ (2 * R) ^ ack 13 28 := by
  subst he
  have hx : 84 ≤ ack 12 8 := le_trans (by norm_num) (addLeAck (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := sqrtLeExp hG hK hx
  have c : (ack (5 + 7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (ackBound_23 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))

end Arithmetic.LevelSeven.ExplicitInequalitiesImpl
