module

public import P.SzpiroConjecture.NewformLevels.ComputableCondition

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem primrecGtPow : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem factorialEqRec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem primrecFactorial : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (factorialEqRec n).symm

private theorem computableGt_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGt_7 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrecGtPow.to_comp.comp hf hg

private theorem computableGtMax {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computableGtFactorial_2 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrecFactorial.to_comp.comp hf

private theorem computableGtSucc {f : α → ℕ} (hf : Computable f) :
    Computable fun a => f a + 1 :=
  computableGt_6 hf (Computable.const 1)

private theorem computableFactorial_18 : Computable factorialInProof_8 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computableGt_7 (computableGt_5 (Computable.const 2) (computableGtSucc Computable.id))
      (computableGt_7 (Computable.const 2) (computableGtSucc Computable.id))

private theorem computableInProof_100 : Computable₂ corollariesInProof_116 := by
  have hA : Computable fun p : ℕ × ℕ => p.1 + 1 := computableGtSucc Computable.fst
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := computableGtSucc Computable.snd
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Computable f → Computable fun p => f p ^ 2 :=
    fun hf => computableGt_7 hf (Computable.const 2)
  have hQ : Computable fun p : ℕ × ℕ => 192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 :=
    computableGt_5 (computableGt_5 (Computable.const _) (hsq hA)) (hsq hn)
  have hE : Computable fun p : ℕ × ℕ => 24 * (p.1 + 1) * (p.2 + 1) :=
    computableGt_5 (computableGt_5 (Computable.const 24) hA) hn
  have hB : Computable fun p : ℕ × ℕ =>
      3 * ((p.1 + 1) + 1 + (p.1 + 1) ^ 2) + 6 +
        3 ^ 25 * (192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2) ^ (24 * (p.1 + 1) * (p.2 + 1)) :=
    computableGt_6
      (computableGt_6
        (computableGt_5 (Computable.const 3)
          (computableGt_6 (computableGtSucc hA) (hsq hA)))
        (Computable.const 6))
      (computableGt_5 (Computable.const _) (computableGt_7 hQ hE))
  exact computableGt_7 (Computable.const 3) hB

private theorem computableInProof_109 : Computable₂ factorialMaxFactorial := by
  have hL : Computable fun p : ℕ × ℕ => corollariesInProof_116 factorialInProof_133 p.2 :=
    computableInProof_100.comp (Computable.const factorialInProof_133) Computable.snd
  have hV : Computable fun p : ℕ × ℕ => corollariesInProof_111 factorialInProof_8 p.2 :=
    show Computable fun p : ℕ × ℕ => 320 * 3 ^ 44 * factorialInProof_8 p.2 from
      computableGt_5 (Computable.const _) (computableFactorial_18.comp Computable.snd)
  have h : Computable fun p : ℕ × ℕ => p.1.factorial *
      max (corollariesInProof_116 factorialInProof_133 p.2 * (6 * (factorialInProof_133 + 1) * (p.2 + 1)) ^ p.1)
        (corollariesInProof_111 factorialInProof_8 p.2 * (p.2 + 4) ^ p.1) :=
    computableGt_5 (computableGtFactorial_2 Computable.fst)
      (computableGtMax
        (computableGt_5 hL
          (computableGt_7
            (computableGt_5 (Computable.const _) (computableGtSucc Computable.snd))
            Computable.fst))
        (computableGt_5 hV
          (computableGt_7 (computableGt_6 Computable.snd (Computable.const 4))
            Computable.fst)))
  exact h

private theorem computableInProof_89 : Computable₂ corollariesInProof_109 :=
  show Computable fun p : ℕ × ℕ => 3 * factorialMaxFactorial p.1 p.2 from
    computableGt_5 (Computable.const 3) computableInProof_109

theorem computableInProof_15 : ComputableCondition_63 :=
  ⟨computableInProof_100, computableInProof_109, computableInProof_89⟩

end Corollaries
