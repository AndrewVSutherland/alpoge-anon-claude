module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

namespace ComputableCondition_50

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

theorem primrecInProof : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem recEqFactorial (n : ℕ) :
    (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem primrecFactorial : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq recEqFactorial

theorem primrecGtMinDiscr (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => minDiscr (f a) (g a) :=
  Primrec.nat_mul.comp (primrecFactorial.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
    (primrecInProof.comp (Primrec.succ.comp (Primrec.nat_mul.comp hf hg)) (Primrec.nat_mul.comp (Primrec.const 2) hf))

theorem primrecGt_34 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => minDiscr_2 (f a) (g a) (h a) :=
  primrecInProof.comp (Primrec.nat_mul.comp (primrecGtMinDiscr hf hg) hg) hh

theorem primrecGt_9 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => arithmeticExplicitInequalities_3 (f a) (g a) :=
  primrecInProof.comp (Primrec.succ.comp hf) (primrecInProof.comp (Primrec.succ.comp hf) hg)

theorem primrecGt_37 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => arithmeticExplicitInequalities_15 (f a) (g a) (h a) :=
  Primrec.nat_mul.comp
    (primrecGt_9 (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) hh))
    (Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg))

end ComputableCondition_50

open ComputableCondition_50 in
theorem computableCondition_70 : ComputableCondition_50 := by
  have hr : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hH : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK₂ := Primrec.nat_mul.comp (primrecGt_34 hr hH (Primrec.const 2)) (primrecGt_9 hr (Primrec.const 100))
  have hK := Primrec.nat_mul.comp (primrecGt_34 hr hH hk) (primrecGt_9 hr (Primrec.const 100))
  have h := Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (Primrec.nat_mul.comp (primrecGt_37 hr hH hN)
      (Primrec.nat_add.comp hC (Primrec.nat_mul.comp (Primrec.const 5) hK₂))))
    (Primrec.nat_mul.comp (Primrec.const 5) hK)
  exact (h.of_eq fun _ => rfl).to_comp

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
