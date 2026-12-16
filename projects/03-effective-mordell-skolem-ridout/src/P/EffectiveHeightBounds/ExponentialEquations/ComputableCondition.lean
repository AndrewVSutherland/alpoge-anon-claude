module

public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace

variable {α : Type} [Primcodable α]

private theorem primrecGtPow : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem primrecFactorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    rw [Nat.factorial_succ, ← ih]

private theorem computableGt_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGt_7 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrecGtPow.to_comp.comp hf hg

private theorem computableGtFactorial_2 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrecFactorial.to_comp.comp hf

private theorem computableGtFactorial_16 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => factorialInProof_34 (f a) (g a) := by
  unfold factorialInProof_34
  exact computableGt_5 (computableGtFactorial_2 hf)
    (computableGt_7 (computableGt_6 hg (Computable.const 1)) hf)

private theorem computableGtFactorial_18 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => factorialInProof_126 (f a) (g a) := by
  unfold factorialInProof_126
  exact computableGt_5 (computableGt_5 (computableGt_6 hf (Computable.const 1))
    (computableGtFactorial_16 hf hg)) (computableGt_6 hg (Computable.const 1))

private theorem computableGtRange_12 {A : ℕ → ℕ} (hA : Computable A) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => rangeInProof_52 A (f a) := by
  have hrec : Computable fun s : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (A 0) (fun y sum => sum + A (y + 1)) s :=
    Computable.nat_rec Computable.id (Computable.const (A 0))
      (computableGt_6 (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (hrec.comp hf).of_eq fun a => ?_
  unfold rangeInProof_52
  induction f a with
  | zero => simp
  | succ n ih => simp only at ih ⊢; rw [Finset.sum_range_succ, ← ih]

private theorem computableGtRange_19 {A : ℕ → ℕ} (hA : Computable A) {s G P : α → ℕ}
    (hs : Computable s) (hG : Computable G) (hP : Computable P) :
    Computable fun a => rangeInProof_27 A (s a) (G a) (P a) := by
  unfold rangeInProof_27
  have hs1 := computableGt_6 hs (Computable.const 1)
  exact computableGt_5 (computableGt_7 (computableGt_5 (computableGt_5 (Computable.const 2)
    (computableGt_7 hG hs1)) (computableGt_7 hP hs1)) (computableGtRange_12 hA hs)) hG

private theorem computableGt_132 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => succMaxLe A (s a) (L a) (H a) := by
  unfold succMaxLe
  have hF := computableGtFactorial_16 hL hH
  exact computableGt_6 (computableGt_6 hF (computableGtFactorial_2 hF))
    (computableGt_5 (computableGt_6 hs (Computable.const 2))
      (computableGtRange_19 hA hs (computableGtFactorial_18 hL hH)
        (computableGt_6 hH (Computable.const 1))))

private theorem computableGt_189 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => arithmeticRoth_73 A (s a) (L a) (H a) := by
  unfold arithmeticRoth_73
  have expInProof_149 := computableGt_6 hH (Computable.const 1)
  exact computableGt_6 expInProof_149 (computableGt_5 (computableGt_5 hs expInProof_149)
    (computableGt_7 expInProof_149 (computableGt_132 hA hs hL hH)))

theorem computableCondition_37 : ComputableCondition_82 := by
  intro A hA
  have hs : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hH : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  unfold factorialInProof_68
  have hF := computableGtFactorial_16 hL hH
  exact computableGt_6 (computableGt_6 (computableGt_132 hA hs hL hH) hF)
    (computableGt_5 (computableGt_5 hL hF) (computableGt_6 (computableGt_189 hA hs hL hH)
      (computableGt_5 (computableGt_5 hD (computableGt_6 hH (Computable.const 1))) hF)))

end Arithmetic.Roth.Subspace
