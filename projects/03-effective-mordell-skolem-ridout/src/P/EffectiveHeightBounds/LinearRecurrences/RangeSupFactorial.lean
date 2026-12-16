import P.EffectiveHeightBounds.LinearRecurrences.IsClassForm
import P.EffectiveHeightBounds.LinearRecurrences.TorsionBound

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace

def factorialInProof_144 (k B : ℕ) : ℕ := arithmeticRoth_25 k.factorial (B + 1)

def rangeSup_9 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    A n k d (2 * factorialInProof_144 k B * (B + 1))

def rangeSup_7 (C : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k * (k + 2) + 1)).sup fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d

def factorialInProof_135 (k B : ℕ) : ℕ :=
  k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) * (4 * factorialInProof_144 k B) ^ (k * (k.factorial + 1)) *
    (k * (k.factorial + 1)).factorial

def rangeSupFactorial (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  rangeSup_9 A k B * (1 + (k + 1) * (B + 1) + rangeSup_7 C k * (B + 2)) +
    4 * factorialInProof_144 k B * factorialInProof_135 k B + B + 4

section Computable

variable {α : Type*} [Primcodable α]

private theorem primrecGtPow_3 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrecFactorial_3 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computableGtAdd_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGtMul_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGtPow_11 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrecGtPow_3.to_comp.comp hf hg

private theorem computableGtFactorial_21 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrecFactorial_3.to_comp.comp hf

private theorem computableGtRange_22 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computableGtFactorial_24 {k B : α → ℕ} (hk : Computable k) (hB : Computable B) :
    Computable fun a => factorialInProof_144 (k a) (B a) := by
  unfold factorialInProof_144 arithmeticRoth_25
  exact computableGtMul_6 (.const 2) (computableGtPow_11 (.const 3)
    (computableGtMul_6 (computableGtFactorial_21 hk) (computableGtAdd_6
      (computableGtMul_6 (.const 4) (computableGtAdd_6 hB (.const 1))) (.const 1))))

end Computable

theorem computableGt_101 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) (hB : Computable₂ B) :
    Computable₂ fun k H => rangeSupFactorial A C k (B k H) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := .fst
  have hB' : Computable fun p : ℕ × ℕ => B p.1 p.2 := hB
  have hG := computableGtFactorial_24 hk hB'
  have hFactorialBound : Computable fun p : ℕ × ℕ => rangeSup_9 A p.1 (B p.1 p.2) := by
    unfold rangeSup_9
    refine computableGtRange_22 (computableGtAdd_6 hk (.const 1)) ?_
    refine computableGtRange_22 (computableGtAdd_6 (computableGtFactorial_21 (hk.comp .fst)) (.const 1)) ?_
    exact hA.comp ((Computable.snd.comp .fst).pair ((hk.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (computableGtMul_6 (computableGtMul_6 (.const 2)
        (hG.comp (Computable.fst.comp .fst))) (computableGtAdd_6 (hB'.comp
          (Computable.fst.comp .fst)) (.const 1))))))
  have carrierInProof_16 : Computable fun p : ℕ × ℕ => rangeSup_7 C p.1 := by
    unfold rangeSup_7
    refine computableGtRange_22 (computableGtAdd_6 (computableGtMul_6 hk (computableGtAdd_6 hk (.const 2)))
      (.const 1)) ?_
    refine computableGtRange_22 (computableGtAdd_6 (computableGtFactorial_21 (hk.comp .fst)) (.const 1)) ?_
    exact hC.comp ((Computable.snd.comp .fst).pair .snd)
  have hE : Computable fun p : ℕ × ℕ => p.1 * (p.1.factorial + 1) :=
    computableGtMul_6 hk (computableGtAdd_6 (computableGtFactorial_21 hk) (.const 1))
  have hP : Computable fun p : ℕ × ℕ => factorialInProof_135 p.1 (B p.1 p.2) := by
    unfold factorialInProof_135
    exact computableGtMul_6 (computableGtMul_6 (computableGtMul_6 hk (computableGtPow_11
      (computableGtMul_6 (computableGtAdd_6 hk (.const 1)) (computableGtAdd_6 hB' (.const 1)))
      (computableGtAdd_6 (computableGtFactorial_21 hk) (.const 1))))
      (computableGtPow_11 (computableGtMul_6 (.const 4) hG) hE)) (computableGtFactorial_21 hE)
  unfold rangeSupFactorial
  exact computableGtAdd_6 (computableGtAdd_6 (computableGtAdd_6 (computableGtMul_6 hFactorialBound
    (computableGtAdd_6 (computableGtAdd_6 (.const 1) (computableGtMul_6 (computableGtAdd_6 hk (.const 1))
      (computableGtAdd_6 hB' (.const 1)))) (computableGtMul_6 carrierInProof_16 (computableGtAdd_6 hB' (.const 2)))))
    (computableGtMul_6 (computableGtMul_6 (.const 4) hG) hP)) hB') (.const 4)

end Arithmetic.Roth.Positivity
