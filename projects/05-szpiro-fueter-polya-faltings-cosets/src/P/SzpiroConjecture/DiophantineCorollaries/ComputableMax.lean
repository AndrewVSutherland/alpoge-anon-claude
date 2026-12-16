module
public import P.SzpiroConjecture.DiophantineCorollaries.LogMaxCondition
import Mathlib.Data.Nat.Log

@[expose] public section

namespace Corollaries

private theorem computableGtAdd_6 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGtMul_6 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGtPow_11 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computableMax_4 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem rangeEqRec (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i s ↦ s + f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

private theorem computableGtRange_2 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n ↦ ∑ i ∈ Finset.range n, f i := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦ q.2 + f q.1 :=
    computableGtAdd_6 (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec Computable.id (Computable.const 0) step).of_eq fun n ↦
    (rangeEqRec f n).symm

private theorem factorialEqRec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ ↦ ℕ) 1 (fun i p ↦ (i + 1) * p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem computableGtFactorial_2 : Computable fun n : ℕ ↦ n.factorial := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦ (q.1 + 1) * q.2 :=
    computableGtMul_6 (computableGtAdd_6 (Computable.fst.comp Computable.snd) (Computable.const 1))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const 1) step).of_eq fun n ↦
    (factorialEqRec n).symm

private theorem logIdentity_57 (m : ℕ) :
    Nat.log 2 (m + 1) =
      if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  set l := Nat.log 2 m with hl
  have hlt : m < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ l ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [hl, h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ m)
  split_ifs with h
  · apply Nat.log_eq_of_pow_le_of_lt_pow h
    rw [pow_succ 2 (l + 1)]
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

private theorem logEqRec (n : ℕ) :
    Nat.log 2 n = Nat.rec (motive := fun _ ↦ ℕ) 0
      (fun m l ↦ if 2 ^ (l + 1) ≤ m + 1 then l + 1 else l) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [logIdentity_57, ih]

private theorem computableLog : Computable fun n : ℕ ↦ Nat.log 2 n := by
  have le : PrimrecPred fun q : ℕ × ℕ ↦ 2 ^ (q.2 + 1) ≤ q.1 + 1 :=
    Primrec.nat_le.comp
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  have step : Primrec fun q : ℕ × ℕ ↦ if 2 ^ (q.2 + 1) ≤ q.1 + 1 then q.2 + 1 else q.2 :=
    Primrec.ite le (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) Primrec.snd
  have step₂ : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦
      if 2 ^ (q.2 + 1) ≤ q.1 + 1 then q.2 + 1 else q.2 :=
    step.to_comp.comp Computable.snd
  exact (Computable.nat_rec Computable.id (Computable.const 0) step₂).of_eq fun n ↦
    (logEqRec n).symm

private theorem computableRange_10 {κ : ℕ → ℕ} (hκ : Computable κ) :
    Computable fun p : ℕ × ℕ ↦ rangeInProof_38 κ p.2 :=
  (computableGtRange_2 hκ).comp (computableGtAdd_6 Computable.snd (Computable.const 2))

private theorem computableRangeFactorial_2 {κ C : ℕ → ℕ} (hκ : Computable κ)
    (hC : Computable C) : Computable fun p : ℕ × ℕ ↦ rangeFactorial_10 C κ p.1 p.2 :=
  computableGtAdd_6
    (computableGtMul_6
      (computableGtMul_6 Computable.fst
        ((computableGtRange_2 hC).comp (computableGtAdd_6 Computable.snd (Computable.const 2))))
      (computableGtPow_11 (computableGtFactorial_2.comp Computable.fst)
        (computableRange_10 hκ)))
    Computable.fst

private theorem computableLog_2 {κ C : ℕ → ℕ} (hκ : Computable κ) (hC : Computable C) :
    Computable fun p : ℕ × ℕ ↦ Nat.log 2 (max (rangeFactorial_10 C κ p.1 p.2) 1) :=
  computableLog.comp (computableMax_4 (computableRangeFactorial_2 hκ hC)
    (Computable.const 1))

theorem computableMax_2 : ComputableRangeFactorialCondition := by
  intro κ C hκ hC
  have hmax : Computable fun p : ℕ × ℕ ↦ max (rangeInProof_38 κ p.2) 1 :=
    computableMax_4 (computableRange_10 hκ) (Computable.const 1)
  refine ⟨computableRangeFactorial_2 hκ hC, ?_, ?_⟩
  · exact computableGtAdd_6 (computableGtAdd_6 hmax (computableLog_2 hκ hC)) (Computable.const 1)
  · exact computableGtAdd_6 (computableGtAdd_6 (computableLog_2 hκ hC) (Computable.const 1))
      (computableGtMul_6 (Computable.const 2) hmax)

end Corollaries
