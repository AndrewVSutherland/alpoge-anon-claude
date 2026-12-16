import Mathlib

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.Y
open Finset

class Sc where
  F : ℕ → ℕ
  mono : Monotone F
  le : ∀ R, ack 6 R ≤ F R
def ValuationSubringValuationCondition [Sc] (k R : ℕ) : ℕ := Sc.F^[k] R
structure EncArrTopEncData where
  p : ℕ → Prop
  mono : ∀ {R R'}, p R → R ≤ R' → p R'
class SizedImpl (α : Type*) where
  subringInProof_5 : α → EncArrTopEncData
def subringInProof_5 {α : Type*} [SizedImpl α] (x : α) : EncArrTopEncData := SizedImpl.subringInProof_5 x
def EncArrTopEncData.depGt (S T : EncArrTopEncData) : EncArrTopEncData := ⟨fun R => S.p R ∧ T.p R, fun h l => ⟨S.mono h.1 l, T.mono h.2 l⟩⟩
def EncArrTopEncData.top : EncArrTopEncData := ⟨fun _ => True, fun _ _ => trivial⟩
def EncArrTopEncData.all {ι : Sort*} (T : ι → EncArrTopEncData) : EncArrTopEncData := ⟨fun R => ∀ i, (T i).p R, fun h l i => (T i).mono (h i) l⟩
def EncArrTopEncData.subringLinearMap (p : ℕ → Prop) : EncArrTopEncData := ⟨fun R => ∃ R' ≤ R, p R', fun ⟨r, a, b⟩ l => ⟨r, a.trans l, b⟩⟩
class subalgebraInProof (S T : EncArrTopEncData) : Prop where
  le : ∀ R, S.p R → T.p R
class ReadCondition (a b : Bool) : Prop where
  eq : a = b
instance (a : Bool) : ReadCondition a a := ⟨rfl⟩
class Le (j k : ℕ) : Prop where
  le : j ≤ k
class PriorityBleLeOfBleEqTrueBleClass (j : ℕ) : Prop
instance (priority := 10) (j : ℕ) : PriorityBleLeOfBleEqTrueBleClass j := ⟨⟩
instance (i j : ℕ) [PriorityBleLeOfBleEqTrueBleClass i] [PriorityBleLeOfBleEqTrueBleClass j] : PriorityBleLeOfBleEqTrueBleClass (Nat.add i j) := ⟨⟩
instance {j k : ℕ} [PriorityBleLeOfBleEqTrueBleClass j] [PriorityBleLeOfBleEqTrueBleClass k] [h : ReadCondition (Nat.ble j k) true] : Le j k := ⟨Nat.le_of_ble_eq_true h.eq⟩
class CoeffConstantZeroCondition (j m : ℕ) : Prop where
  le : j ≤ m
class NormedAddCommGroupNormedSpace_2 (j m : ℕ) (n : outParam ℕ) : Prop where
  le : j ≤ n * m
section
variable {i j k m n c d : ℕ}
instance [PriorityBleLeOfBleEqTrueBleClass j] : PriorityBleLeOfBleEqTrueBleClass (Nat.mul n j) := ⟨⟩
instance : CoeffConstantZeroCondition j j := ⟨le_rfl⟩
instance [h : ReadCondition (Nat.ble j m) true] : CoeffConstantZeroCondition j m := ⟨Nat.le_of_ble_eq_true h.eq⟩
instance [h : CoeffConstantZeroCondition j m] : CoeffConstantZeroCondition j (Nat.add m i) := ⟨h.le.trans (m.le_add_right i)⟩
instance [h : CoeffConstantZeroCondition j m] : CoeffConstantZeroCondition j (Nat.add i m) := ⟨h.le.trans (m.le_add_left i)⟩
instance [x : NormedAddCommGroupNormedSpace_2 i m c] [y : NormedAddCommGroupNormedSpace_2 j m d] : NormedAddCommGroupNormedSpace_2 (Nat.add i j) m (Nat.add c d) := ⟨(Nat.add_le_add x.le y.le).trans (Nat.add_mul c d m).ge⟩
instance [x : NormedAddCommGroupNormedSpace_2 j m c] : NormedAddCommGroupNormedSpace_2 (Nat.mul n j) m (Nat.mul n c) := ⟨(Nat.mul_le_mul_left n x.le).trans (Nat.mul_assoc n c m).ge⟩
instance [h : CoeffConstantZeroCondition j m] : NormedAddCommGroupNormedSpace_2 j m 1 := ⟨h.le.trans (one_mul m).ge⟩
instance (priority := 10) [PriorityBleLeOfBleEqTrueBleClass j] [x : NormedAddCommGroupNormedSpace_2 j m c] [h : ReadCondition (Nat.ble c n) true] : Le j (Nat.mul n m) :=
  ⟨x.le.trans (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h.eq))⟩
end
abbrev mvPolynomialInProof_3 (h : ℕ) : ℕ := Nat.pow (Nat.pow 10 100) h
instance subalgebraInProof.self {S : EncArrTopEncData} : subalgebraInProof S S := ⟨fun _ => id⟩
instance subalgebraInProof.computableGt {S T U : EncArrTopEncData} [x : subalgebraInProof S T] : subalgebraInProof (S.depGt U) T := ⟨fun R s => x.le R s.1⟩
instance subalgebraInProof.snd {S T U : EncArrTopEncData} [x : subalgebraInProof S T] : subalgebraInProof (U.depGt S) T := ⟨fun R s => x.le R s.2⟩
section
variable [Sc]
class RelativeInequalityAt (S T : EncArrTopEncData) (k : ℕ) : Prop where
  le : ∀ R, S.p R → T.p (ValuationSubringValuationCondition k R)
class Bd (S T : EncArrTopEncData) (k : outParam ℕ) : Prop where
  le : ∀ R, S.p R → T.p (ValuationSubringValuationCondition k R)
inductive matrixInProof_7 {β : Type*} (S : EncArrTopEncData) (k : ℕ) (F : β → EncArrTopEncData) (P : β → Prop) : Prop
  | intro (c : β) [b : RelativeInequalityAt S (F c) k] (h : P c)

variable {S T U V : EncArrTopEncData} {i j k a b R R' : ℕ} {α β : Type*}
theorem addIdentity_45 (i j R : ℕ) : ValuationSubringValuationCondition (i + j) R = ValuationSubringValuationCondition i (ValuationSubringValuationCondition j R) := Function.iterate_add_apply _ _ _ _
theorem rBound_3 (k R : ℕ) : R ≤ ValuationSubringValuationCondition k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le.trans (Sc.le n)) k R
theorem monotoneInProof_5 (h : j ≤ k) (h' : R ≤ R') : ValuationSubringValuationCondition j R ≤ ValuationSubringValuationCondition k R' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (Sc.mono.iterate j h').trans (addIdentity_45 d j R' ▸ rBound_3 d _)
theorem factorialBound (M : ℕ) : (M + 2) ^ (M + 2) ≤ ValuationSubringValuationCondition 1 M ∧ 250 ≤ ValuationSubringValuationCondition 1 M := by
  have h : _ < ack 6 M := (ack_ack_lt_ack_max_add_two 3 3 M).trans_le (ack_mono_left M (show max 3 3 + 2 ≤ 6 by decide))
  have e : 8 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right two_pos (show 3 ≤ M + 3 by omega)
  have s : ∀ n, (n + 2) * (n + 2) + 1 ≤ 2 ^ (n + 3) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)] at h
  have u := Nat.pow_le_pow_right two_pos (s M)
  have v := Nat.pow_le_pow_right two_pos e
  have w := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M + 2)).le (M + 2)
  rw [← pow_mul] at w
  rw [pow_succ] at u
  exact ⟨le_trans (by omega) (Sc.le M), le_trans (by omega) (Sc.le M)⟩
theorem Bd.evalIdentity_31 (h : ∀ R, T.p R → U.p R) [x : Bd S T i] : Bd S U i := ⟨fun R s => h _ (x.le R s)⟩
theorem Bd.up (h : ∀ R, T.p R → U.p ((R + 2) ^ (R + 2))) [x : Bd S T i] : Bd S U (Nat.add 1 i) :=
  ⟨fun R s => U.mono (h _ (x.le R s)) ((factorialBound _).1.trans_eq (addIdentity_45 1 i R).symm)⟩
instance (priority := 50) RelativeInequalityAt.subringLinearMap [ReadCondition (Nat.ble k k) true] [x : Bd S T j] [Le j k] : RelativeInequalityAt S T k := ⟨fun R s => T.mono (x.le R s) (monotoneInProof_5 Le.le le_rfl)⟩
instance (priority := 100) Bd.subInProof_2 [x : RelativeInequalityAt U T i] [y : Bd S U j] : Bd S T (Nat.add i j) :=
  ⟨fun R s => T.mono (x.le _ (y.le R s)) (addIdentity_45 i j R).ge⟩
instance (priority := 2000) Bd.self [x : subalgebraInProof S T] : Bd S T 0 := ⟨x.le⟩
instance Bd.top : Bd S .top 0 := ⟨fun _ _ => trivial⟩
instance Bd.depGt [x : Bd S T i] [y : Bd S U j] : Bd S (T.depGt U) (Nat.add i j) :=
  ⟨fun R s => ⟨T.mono (x.le R s) (monotoneInProof_5 (i.le_add_right j) le_rfl), U.mono (y.le R s) (monotoneInProof_5 (j.le_add_left i) le_rfl)⟩⟩
theorem Bd.valuationBound_25 (h : ∀ R, T.p R → U.p R → V.p ((R + 2) ^ (R + 2))) [Bd S T i] [Bd S U j] : Bd S V (Nat.add 1 (Nat.add i j)) :=
  .up (T := T.depGt U) fun R s => h R s.1 s.2
theorem RelativeInequalityAt.mono (x : RelativeInequalityAt S T j) (h : j ≤ k) : RelativeInequalityAt S T k := ⟨fun R s => T.mono (x.le R s) (monotoneInProof_5 h le_rfl)⟩
instance (priority := 40) RelativeInequalityAt.existsArithmeticAbelianHeights [ReadCondition (Nat.ble a a) true] [x : Bd S T j] [Le j (Nat.mul a k)] : RelativeInequalityAt S T (Nat.mul a k) :=
  RelativeInequalityAt.mono ⟨x.le⟩ Le.le
class Ext (S U T V : EncArrTopEncData) : Prop where
  valuationLePow : ∀ {i}, Bd S U i → Bd T V i
instance : Ext S U S U := ⟨id⟩
instance {W : EncArrTopEncData} [e : Ext S U T V] : Ext S U (W.depGt T) (W.depGt V) := ⟨fun x => ⟨fun R s => ⟨W.mono s.1 (rBound_3 _ R), (e.valuationLePow x).le R s.2⟩⟩⟩

namespace matrixInProof_7
variable {F : β → EncArrTopEncData} {P Q : β → Prop}
theorem ex (h : matrixInProof_7 S k F P) : ∃ c, RelativeInequalityAt S (F c) k ∧ P c := by obtain ⟨c, h⟩ := h; exact ⟨c, inferInstance, h⟩
theorem toLexIdentity (h : matrixInProof_7 S k F P) : ∃ c, P c := h.ex.imp fun _ => And.right
theorem elim {q : Prop} (h : matrixInProof_7 S k F P) (f : ∀ c, P c → [RelativeInequalityAt S (F c) k] → q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem instMaxInProof (h : matrixInProof_7 T i F P) (f : ∀ c, P c → Q c) [Bd S T j] [Le (Nat.add i j) k] : matrixInProof_7 S k F Q := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := RelativeInequalityAt.mono ⟨(Bd.subInProof_2 (U := T) (i := i)).le⟩ Le.le) (f c h)
theorem up (h : matrixInProof_7 S j F P) [Le j k] : matrixInProof_7 S k F P := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := RelativeInequalityAt.mono (j := j) inferInstance Le.le) h
theorem lift (h : matrixInProof_7 V j F P) (x : Bd S U i) [e : Ext S U T V] [Le (Nat.add j i) k] : matrixInProof_7 T k F P := have := e.valuationLePow x; h.instMaxInProof fun _ h => h
theorem imp' (h : matrixInProof_7 S k F P) (f : ∀ c, P c → [RelativeInequalityAt S (F c) k] → Q c) : matrixInProof_7 S k F Q := by obtain ⟨c, h⟩ := h; exact ⟨c, f c h⟩
def choose (h : matrixInProof_7 S k F P) : β := h.ex.choose
theorem matrixRelativeInequalityAt (h : matrixInProof_7 S k F P) : P h.choose := h.ex.choose_spec.2
instance (h : matrixInProof_7 T i F P) : RelativeInequalityAt T (F h.choose) i := h.ex.choose_spec.1
theorem subringLinearMap (o : ∃ c, P c) (h : ∀ R, S.p R → ∃ c, (F c).p (ValuationSubringValuationCondition k R) ∧ P c) : matrixInProof_7 S k F P := by
  classical
  by_cases e : ∃ R, S.p R
  · obtain ⟨c, b, h⟩ := h _ (Nat.find_spec e)
    exact .intro c (b := ⟨fun R s => (F c).mono b (monotoneInProof_5 le_rfl (Nat.find_min' e s))⟩) h
  · exact o.elim fun c h => .intro c (b := ⟨fun R s => (e ⟨R, s⟩).elim⟩) h
theorem matrixAckMembership (h : matrixInProof_7 S k F P) (s : S.p R) : ∃ c, (F c).p (ValuationSubringValuationCondition k R) ∧ P c := h.ex.imp fun _ h => ⟨h.1.le R s, h.2⟩
end matrixInProof_7
end

variable {S T U V : EncArrTopEncData} {i j k a b R R' : ℕ} {α β : Type*}
instance : SizedImpl ℕ := ⟨fun a => ⟨(a ≤ ·), le_trans⟩⟩
instance : SizedImpl ℤ := ⟨fun a => subringInProof_5 a.natAbs⟩
instance : SizedImpl ℚ := ⟨fun a => (subringInProof_5 a.num).depGt (subringInProof_5 a.den)⟩
instance : SizedImpl ℝ := ⟨fun x => ⟨fun R => |x| ≤ R, fun h l => h.trans (Nat.cast_le.2 l)⟩⟩
instance (n : ℕ) : SizedImpl (Fin n) := ⟨fun _ => .top⟩
instance [SizedImpl β] : SizedImpl (α → β) := ⟨fun f => .all fun i => subringInProof_5 (f i)⟩
instance {α' : Type*} [SizedImpl β] : SizedImpl (Matrix α α' β) := ⟨fun f => .all fun i => .all fun j => subringInProof_5 (f i j)⟩
instance [SizedImpl α] [SizedImpl β] : SizedImpl (α × β) := ⟨fun x => (subringInProof_5 x.1).depGt (subringInProof_5 x.2)⟩
instance [SizedImpl α] : SizedImpl (Finset α) := ⟨fun s => (subringInProof_5 s.card).depGt (.all fun x : s => subringInProof_5 x.1)⟩
def idealMvPolynomial_2 (x : ℝ) : EncArrTopEncData := subringInProof_5 x⁻¹
theorem finrankEqSubmodule (R : ℕ) : R + R ≤ (R + 2) ^ (R + 2) ∧ R * R ≤ (R + 2) ^ (R + 2) ∧ R + 1 ≤ (R + 2) ^ (R + 2) := by
  have := Nat.pow_le_pow_right (show 0 < R + 2 by omega) (show 2 ≤ R + 2 by omega)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem powBoundInProof_29 (h : a ≤ R + 2) (h' : b ≤ R) : a ^ b ≤ (R + 2) ^ (R + 2) :=
  (Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (by omega) (by omega))
def FamImpl (s : Finset α) (f : α → ℕ) : EncArrTopEncData := (subringInProof_5 s.card).depGt (.all fun x : s => subringInProof_5 (f x))
variable [Sc]
namespace Bd
instance (priority := 1500) mvPolynomialOfNat [h : ReadCondition (Nat.ble a (Nat.pow 2 250)) true] : Bd S (subringInProof_5 a) 2 := ⟨fun R _ => show a ≤ _ from
  ((Nat.le_of_ble_eq_true h.eq).trans (powBoundInProof_29 (a := 2) (by omega) (factorialBound R).2)).trans ((factorialBound _).1.trans_eq (addIdentity_45 1 1 R).symm)⟩
section
variable [Bd S (subringInProof_5 a) i]
instance succImpl : Bd S (subringInProof_5 a.succ) (Nat.add 1 i) := up (T := subringInProof_5 a) fun R h => (Nat.succ_le_succ h).trans (finrankEqSubmodule R).2.2
instance intermediateFieldGt : Bd S (subringInProof_5 (a - b)) i := evalIdentity_31 (T := subringInProof_5 a) fun _ h => (Nat.sub_le a b).trans h
instance evalLePow : Bd S (subringInProof_5 (a / b)) i := evalIdentity_31 (T := subringInProof_5 a) fun _ h => (Nat.div_le_self a b).trans h
instance cardEqAlgebraMap : Bd S (subringInProof_5 a.factorial) (Nat.add 1 i) := up (T := subringInProof_5 a) fun _ h => (Nat.factorial_le_pow a).trans (powBoundInProof_29 (le_add_right h) h)
instance instSubring_4 : Bd S (subringInProof_5 (a.choose b)) (Nat.add 1 i) := up (T := subringInProof_5 a) fun _ h => (Nat.choose_le_two_pow a b).trans (powBoundInProof_29 (by omega) h)
instance instSubringRange : Bd S (subringInProof_5 (range a)) i := evalIdentity_31 (T := subringInProof_5 a) fun _ h => ⟨(card_range a).trans_le h, fun x => (mem_range.1 x.2).le.trans h⟩
instance tSubsetS : Bd S (subringInProof_5 (Fintype.card (Fin a))) i := evalIdentity_31 (T := subringInProof_5 a) fun _ h => (Fintype.card_fin a).trans_le h
instance adjoinEqA : Bd S (subringInProof_5 (a : ℤ)) i := evalIdentity_31 (T := subringInProof_5 a) fun _ h => h
instance matrixInProof_12 : Bd S (subringInProof_5 (a : ℝ)) i := evalIdentity_31 (T := subringInProof_5 a) fun _ h => (Nat.abs_cast a).trans_le (Nat.cast_le.2 h)
instance pderivGt [a.AtLeastTwo] : Bd S (subringInProof_5 (no_index (OfNat.ofNat a : ℝ))) i := matrixInProof_12
variable [Bd S (subringInProof_5 b) j]
instance add : Bd S (subringInProof_5 (a + b)) (Nat.add 1 (Nat.add i j)) := valuationBound_25 (T := subringInProof_5 a) (U := subringInProof_5 b) fun R h h' => (Nat.add_le_add h h').trans (finrankEqSubmodule R).1
instance mul : Bd S (subringInProof_5 (a * b)) (Nat.add 1 (Nat.add i j)) := valuationBound_25 (T := subringInProof_5 a) (U := subringInProof_5 b) fun R h h' => (Nat.mul_le_mul h h').trans (finrankEqSubmodule R).2.1
instance pow : Bd S (subringInProof_5 (a ^ b)) (Nat.add 1 (Nat.add i j)) := valuationBound_25 (T := subringInProof_5 a) (U := subringInProof_5 b) fun _ h => powBoundInProof_29 (le_add_right h)
instance valuationBound : Bd S (subringInProof_5 (max a b)) (Nat.add i j) := evalIdentity_31 (T := (subringInProof_5 a).depGt (subringInProof_5 b)) fun _ h => max_le h.1 h.2
instance instSubringLcm : Bd S (subringInProof_5 (a.lcm b)) (Nat.add 1 (Nat.add i j)) := evalLePow
instance computableGt_2 {c : Prop} [Decidable c] : Bd S (subringInProof_5 (if c then a else b)) (Nat.add i j) :=
  evalIdentity_31 (T := (subringInProof_5 a).depGt (subringInProof_5 b)) fun _ h => by split_ifs; exacts [h.1, h.2]
end
instance instSubringNatAbs {z : ℤ} [x : Bd S (subringInProof_5 z) i] : Bd S (subringInProof_5 z.natAbs) i := x
instance instSubringToNat {z : ℤ} [Bd S (subringInProof_5 z) i] : Bd S (subringInProof_5 z.toNat) i := evalIdentity_31 (T := subringInProof_5 z) fun R (h : z.natAbs ≤ R) => show z.toNat ≤ R by omega
instance mulEqOne_39 {z : ℤ} [Bd S (subringInProof_5 z) i] : Bd S (subringInProof_5 (-z)) i := evalIdentity_31 (T := subringInProof_5 z) fun _ h => z.natAbs_neg.trans_le h
instance instSubring_5 {z : ℤ} [Bd S (subringInProof_5 z) i] : Bd S (subringInProof_5 |z|) i := evalIdentity_31 (T := subringInProof_5 z) fun _ h => z.natAbs_abs.trans_le h
instance addLePow_4 {z w : ℤ} [Bd S (subringInProof_5 (z.natAbs + w.natAbs)) i] : Bd S (subringInProof_5 (z + w)) i :=
  evalIdentity_31 (T := subringInProof_5 (z.natAbs + w.natAbs)) fun _ h => (z.natAbs_add_le w).trans h
instance castMatrix_2 {z w : ℤ} [Bd S (subringInProof_5 (z.natAbs * w.natAbs)) i] : Bd S (subringInProof_5 (z * w)) i :=
  evalIdentity_31 (T := subringInProof_5 (z.natAbs * w.natAbs)) fun _ h => (z.natAbs_mul w).trans_le h
instance adjoinEqPow_2 {z : ℤ} [Bd S (subringInProof_5 (z.natAbs ^ a)) i] : Bd S (subringInProof_5 (z ^ a)) i := evalIdentity_31 (T := subringInProof_5 (z.natAbs ^ a)) fun _ h => (z.natAbs_pow a).trans_le h
instance det {M : Matrix (Fin a) (Fin a) ℤ} [Bd S (subringInProof_5 a) i] [Bd S (subringInProof_5 M) j] : Bd S (subringInProof_5 M.det) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  have : Bd S ⟨fun R => M.det.natAbs ≤ R * R, fun h l => h.trans (Nat.mul_le_mul l l)⟩ (Nat.add 1 (Nat.add i j)) :=
    valuationBound_25 (T := subringInProof_5 a) (U := subringInProof_5 M) fun R h h' => by
      have := Matrix.det_le (A := M) (abv := .abs) (x := R) fun x y => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h' x y))
      rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
      exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul ((Nat.factorial_le_pow a).trans (powBoundInProof_29 (le_add_right h) h))
        (powBoundInProof_29 (a := R) (by omega) h))
  up (x := this) fun R h => le_trans h (finrankEqSubmodule R).2.1
instance den {q : ℚ} [Bd S (subringInProof_5 q) i] : Bd S (subringInProof_5 q.den) i := evalIdentity_31 (T := subringInProof_5 q) fun _ h => h.2
instance ackBound {q : ℚ} [Bd S (subringInProof_5 q) i] : Bd S (subringInProof_5 q.num) i := evalIdentity_31 (T := subringInProof_5 q) fun _ h => h.1
instance card [SizedImpl α] {s : Finset α} [Bd S (subringInProof_5 s) i] : Bd S (subringInProof_5 s.card) i := evalIdentity_31 (T := subringInProof_5 s) fun _ h => h.1
instance (priority := 60) eNNRealIdentity [SizedImpl β] {f : α → β} {x : α} [Bd S (subringInProof_5 f) i] : Bd S (subringInProof_5 (f x)) i := evalIdentity_31 (T := subringInProof_5 f) fun _ h => h x
instance (priority := 60) prioritySized {α' : Type*} [SizedImpl β] {f : Matrix α α' β} {x y} [Bd S (subringInProof_5 f) i] : Bd S (subringInProof_5 (f x y)) i :=
  evalIdentity_31 (T := subringInProof_5 f) fun _ h => h x y
instance evalEqZero [SizedImpl α] [SizedImpl β] {x : α} {y : β} [Bd S (subringInProof_5 x) i] [Bd S (subringInProof_5 y) j] : Bd S (subringInProof_5 (x, y)) (Nat.add i j) := Bd.depGt
instance computableGt [SizedImpl α] [SizedImpl β] {x : α × β} [Bd S (subringInProof_5 x) i] : Bd S (subringInProof_5 x.1) i := evalIdentity_31 (T := subringInProof_5 x) fun _ h => h.1
instance snd [SizedImpl α] [SizedImpl β] {x : α × β} [Bd S (subringInProof_5 x) i] : Bd S (subringInProof_5 x.2) i := evalIdentity_31 (T := subringInProof_5 x) fun _ h => h.2
variable {s : Finset α} {f : α → ℕ}
instance evalEqZero_3 [SizedImpl α] [x : Bd S (subringInProof_5 s) i] [y : ∀ z, Bd (S.depGt (subringInProof_5 z)) (subringInProof_5 (f z)) j] : Bd S (FamImpl s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(x.le R h).1.trans (monotoneInProof_5 (i.le_add_left j) le_rfl), fun z => ((y z).le _ ⟨S.mono h (rBound_3 i R), (x.le R h).2 z⟩).trans (addIdentity_45 j i R).ge⟩⟩
instance instFam [Fintype α] [x : Bd S (subringInProof_5 (Fintype.card α)) i] [y : ∀ z, Bd S (subringInProof_5 (f z)) j] : Bd S (FamImpl s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(card_le_univ s).trans ((x.le R h).trans (monotoneInProof_5 (i.le_add_left j) le_rfl)), fun z => ((y z).le R h).trans
    (monotoneInProof_5 (j.le_add_right i) le_rfl)⟩⟩
section
variable [Bd S (FamImpl s f) i]
instance mprInProof : Bd S (subringInProof_5 (∑ x ∈ s, f x)) (Nat.add 1 i) := up (T := FamImpl s f) fun R h =>
  (sum_le_card_nsmul s f R fun x m => h.2 ⟨x, m⟩).trans ((Nat.mul_le_mul_right R h.1).trans (finrankEqSubmodule R).2.1)
instance inlMemInr : Bd S (subringInProof_5 (∏ x ∈ s, f x)) (Nat.add 1 i) := up (T := FamImpl s f) fun R h =>
  (prod_le_pow_card s f R fun x m => h.2 ⟨x, m⟩).trans (powBoundInProof_29 (by omega) h.1)
omit [Bd S (FamImpl s f) i] in
instance sumLePow {g : α → ℤ} [Bd S (subringInProof_5 (∑ x ∈ s, (g x).natAbs)) j] : Bd S (subringInProof_5 (∑ x ∈ s, g x)) j :=
  evalIdentity_31 (T := subringInProof_5 (∑ x ∈ s, (g x).natAbs)) fun _ h => (Int.natAbs_sum_le s g).trans h
instance submoduleEqTop : Bd S (subringInProof_5 (s.sup f)) i := evalIdentity_31 (T := FamImpl s f) fun _ h => Finset.sup_le fun x m => h.2 ⟨x, m⟩
end
variable {x y : ℝ}
instance tendstoGtAtTop : Bd S (subringInProof_5 (0 : ℝ)) 0 := ⟨fun R _ => abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance residueIffSub : Bd S (subringInProof_5 (1 : ℝ)) 2 := Nat.cast_one (R := ℝ) ▸ matrixInProof_12
instance matrixZModEqOne [h : Bd S (idealMvPolynomial_2 x) i] : Bd S (subringInProof_5 x⁻¹) i := h
instance isHomogeneousMemAlgebraMap : Bd S (idealMvPolynomial_2 (a : ℝ)) 2 := evalIdentity_31 (T := subringInProof_5 (1 : ℝ)) fun _ h => le_trans (by
  rw [abs_one, abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one a) h
instance instNoIndexOfNat [a.AtLeastTwo] : Bd S (idealMvPolynomial_2 (no_index (OfNat.ofNat a))) 2 := isHomogeneousMemAlgebraMap
instance expLeY : Bd S (idealMvPolynomial_2 1) 2 := Nat.cast_one (R := ℝ) ▸ isHomogeneousMemAlgebraMap
section
variable [h : Bd S (subringInProof_5 x) i]
instance mulEqOne_8 : Bd S (idealMvPolynomial_2 x⁻¹) i := (congrArg (Bd S · i) (congrArg subringInProof_5 (inv_inv x))).mpr h
instance instSubring_2 : Bd S (subringInProof_5 (-x)) i := evalIdentity_31 (T := subringInProof_5 x) fun _ h => (abs_neg x).trans_le h
instance instSubring_3 : Bd S (subringInProof_5 |x|) i := evalIdentity_31 (T := subringInProof_5 x) fun _ h => (abs_abs x).trans_le h
instance primeLogbPrime : Bd S (subringInProof_5 ⌈x⌉₊) i := evalIdentity_31 (T := subringInProof_5 x) fun _ h => Nat.ceil_le.2 ((le_abs_self x).trans h)
instance aevalIdentityLeAlgebraMap : Bd S (subringInProof_5 ⌊x⌋₊) i := evalIdentity_31 (T := subringInProof_5 ⌈x⌉₊) fun _ h => (Nat.floor_le_ceil x).trans h
instance powMemMul_4 [Bd S (subringInProof_5 b) j] : Bd S (subringInProof_5 (x ^ b)) (Nat.add 1 (Nat.add i j)) := valuationBound_25 (T := subringInProof_5 x) (U := subringInProof_5 b) fun R h h' =>
  (abs_pow x b).trans_le ((pow_le_pow_left₀ (abs_nonneg x) h b).trans (by exact_mod_cast powBoundInProof_29 (by omega) h'))
instance exp : Bd S (subringInProof_5 (Real.exp x)) (Nat.add 1 i) := up (T := subringInProof_5 x) fun R h => (Real.abs_exp x).trans_le
  ((Real.exp_le_exp.2 ((le_abs_self x).trans h)).trans (by
    rw [← Real.exp_one_pow]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) R).trans ?_
    obtain rfl | r := R.eq_zero_or_pos
    · norm_num
    · exact_mod_cast powBoundInProof_29 (by omega) le_rfl))
instance liftExp_2 : Bd S (idealMvPolynomial_2 (Real.exp x)) (Nat.add 1 i) := (congrArg (Bd S · _) (congrArg subringInProof_5 (Real.exp_neg x))).mp exp
variable [Bd S (subringInProof_5 y) j]
instance addIdentity_113 : Bd S (subringInProof_5 (x + y)) (Nat.add 1 (Nat.add i j)) := valuationBound_25 (T := subringInProof_5 x) (U := subringInProof_5 y) fun R h h' =>
  (abs_add_le x y).trans ((add_le_add h h').trans (by exact_mod_cast (finrankEqSubmodule R).1))
instance rangeIdentity_19 : Bd S (subringInProof_5 (x * y)) (Nat.add 1 (Nat.add i j)) := valuationBound_25 (T := subringInProof_5 x) (U := subringInProof_5 y) fun R h h' =>
  (abs_mul x y).trans_le ((mul_le_mul h h' (abs_nonneg y) R.cast_nonneg).trans (by exact_mod_cast (finrankEqSubmodule R).2.1))
instance instSubring : Bd S (subringInProof_5 (x - y)) (Nat.add 1 (Nat.add i j)) := (sub_eq_add_neg x y).symm ▸ addIdentity_113
instance instSubringMax : Bd S (subringInProof_5 (max x y)) (Nat.add i j) := evalIdentity_31 (T := (subringInProof_5 x).depGt (subringInProof_5 y)) fun _ h => (max_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
instance instSubringMin : Bd S (subringInProof_5 (min x y)) (Nat.add i j) := evalIdentity_31 (T := (subringInProof_5 x).depGt (subringInProof_5 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end
instance submoduleIdentity_55 [Bd S (subringInProof_5 x) i] [Bd S (idealMvPolynomial_2 y) j] : Bd S (subringInProof_5 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ rangeIdentity_19
variable [Bd S (idealMvPolynomial_2 x) i]
instance powLeAdd_4 [Bd S (subringInProof_5 b) j] : Bd S (idealMvPolynomial_2 (x ^ b)) (Nat.add 1 (Nat.add i j)) := (congrArg (Bd S · _) (congrArg subringInProof_5 (inv_pow x b))).mp powMemMul_4
instance mulLeAdd_7 [Bd S (idealMvPolynomial_2 y) j] : Bd S (idealMvPolynomial_2 (x * y)) (Nat.add 1 (Nat.add i j)) := (congrArg (Bd S · _) (congrArg subringInProof_5 (mul_inv x y))).mpr rangeIdentity_19
instance xMemDetLog_2 [Bd S (subringInProof_5 y) j] : Bd S (idealMvPolynomial_2 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ mulLeAdd_7
instance evalEqT [Bd S (idealMvPolynomial_2 y) j] : Bd S (idealMvPolynomial_2 (min x y)) (Nat.add i j) :=
  evalIdentity_31 (T := (idealMvPolynomial_2 x).depGt (idealMvPolynomial_2 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end Bd

example (f : ℕ → ℕ) [∀ d, RelativeInequalityAt (subringInProof_5 d) (subringInProof_5 (f d)) (mvPolynomialInProof_3 3)] (x : ℝ) [RelativeInequalityAt (subringInProof_5 a) (idealMvPolynomial_2 x) (mvPolynomialInProof_3 2)] :
    RelativeInequalityAt ((subringInProof_5 a).depGt (subringInProof_5 b)) (subringInProof_5 (∑ d ∈ range (a + 1), f d * b.factorial + ⌈2 * (a : ℝ) ^ 3 / x + 1⌉₊)) (mvPolynomialInProof_3 4) := inferInstance
theorem matrixGt_33 {P Q : ℕ → Prop} (x : matrixInProof_7 S i subringInProof_5 fun c => ∀ d ≥ c, P d) (y : matrixInProof_7 S j subringInProof_5 fun c => ∀ d ≥ c, Q d) :
    matrixInProof_7 S (Nat.mul 50 (Nat.add (mvPolynomialInProof_3 1) (Nat.add i j))) subringInProof_5 fun c => ∀ d ≥ c, P d ∧ Q d := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  exact ⟨c + c', fun d h => ⟨x d (by omega), y d (by omega)⟩⟩
example {P : ℕ → Prop} (x : matrixInProof_7 S i subringInProof_5 fun c => ∀ d ≥ c, P d) : matrixInProof_7 S (Nat.mul 2500 (Nat.add (mvPolynomialInProof_3 2) i)) subringInProof_5 fun c => ∀ d ≥ c, P d :=
  (matrixGt_33 x x).instMaxInProof fun _ h d e => (h d e).1
theorem RelativeInequalityAt.differentiableOnGtEval (h : a ≤ b) : RelativeInequalityAt (subringInProof_5 b) (subringInProof_5 a) 0 := ⟨fun _ e => h.trans e⟩
example {P : ℕ → Prop} (x : matrixInProof_7 S (mvPolynomialInProof_3 3) subringInProof_5 fun c => ∀ d ≥ c, P d) : matrixInProof_7 S (mvPolynomialInProof_3 4) subringInProof_5 fun c => ∀ d ≥ c, P d ∧ P d ∧ P d :=
  .up (by have y := x; exact matrixGt_33 x (matrixGt_33 y x))

end PureShimuraBounds.Y
