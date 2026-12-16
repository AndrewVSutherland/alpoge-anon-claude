import P.EffectiveHeightBounds.FormHeights.SkolemExplicit

namespace Arithmetic.Roth.Subspace

namespace NatAddToCompTheory

variable {α : Type} [Primcodable α]

theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem primrecFactorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

theorem mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

theorem pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrecInProof.comp hf hg

theorem primrecGtFactorial {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  primrecFactorial.comp hf

theorem towerImpl (h : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => AbcStatement.tower h (f a) := by
  induction h with
  | zero => exact hf.of_eq fun a => by rw [AbcStatement.tower]
  | succ h ih => exact (pow (Primrec.const 2) ih).of_eq fun a => by rw [AbcStatement.tower]

end NatAddToCompTheory

open NatAddToCompTheory in
theorem primrecSkolemExplicit : Primrec₂ skolemExplicit := by
  have c : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have N : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have M : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have submoduleMatrix := add N (c 1)
  have M1Impl := add M (c 1)
  have F := primrecGtFactorial N
  have hcoordEach := add F (c 1)
  have P := primrecGtFactorial (pow (mul (c 2) F) hcoordEach)
  have R := mul (mul (mul (pow N (c 2)) (pow M1Impl P)) (pow (mul (c 2) P) N))
    (mul F (pow (mul (pow N N) (pow M1Impl N)) N))
  have W := pow (c 2) (pow (c 2) (towerImpl 4 (add (add (add N N) F) (c 440))))
  have S := add (add (add (c 1) (mul P M1Impl)) (mul N R))
    (mul (mul submoduleMatrix (mul hcoordEach (mul (c 2) (pow F (c 3))))) (add M (c 2)))
  have T := add (add (mul (mul submoduleMatrix (mul hcoordEach W)) S) R) (c 1)
  have B := add (add (mul submoduleMatrix (mul P (add T (c 1)))) N) P
  exact Primrec₂.mk (B.of_eq fun p => by simp only [skolemExplicit])

theorem computable_skolemExplicit : Computable₂ skolemExplicit :=
  primrecSkolemExplicit.to_comp

end Arithmetic.Roth.Subspace
