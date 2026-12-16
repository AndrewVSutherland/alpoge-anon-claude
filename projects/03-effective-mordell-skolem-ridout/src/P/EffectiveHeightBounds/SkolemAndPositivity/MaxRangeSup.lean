import P.EffectiveHeightBounds.LinearRecurrences.Factorial

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace

def rangeSup_11 (k b : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    factorialInProof_115 d n (2 * n)
      (factorialInProof_28 n (arithmeticRoth_19 n d (2 * (2 * b) * torsionBound d))) k
      (2 * (2 * b) + 2 * (2 * b) * torsionBound d + 2)

def maxRangeSup (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) (rangeSup_11 k (B k H) + 1)

variable {α : Type*} [Primcodable α]

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrecFactorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computableGt_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGt_7 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrecInProof.to_comp.comp hf hg

private theorem computableGtFactorial_2 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrecFactorial.to_comp.comp hf

private theorem computableGtRange_6 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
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

private theorem computableGt_40 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => arithmeticRoth_29 (d a) := by
  unfold arithmeticRoth_29
  exact computableGt_5 (computableGt_5 (.const 4) (computableGt_7 hd (.const 2)))
    (computableGt_7 (computableGt_6 (computableGt_7 (.const 2)
      (computableGt_6 hd (.const 2))) (.const 1)) (computableGt_6 hd (.const 1)))

private theorem computableGt_34 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => arithmeticRoth_19 (n a) (d a) (h a) := by
  have hL := computableGt_40 hd
  unfold arithmeticRoth_19
  exact computableGt_6 (computableGt_7 (computableGt_6 (computableGt_6 (computableGt_5
    (computableGt_5 hn hh) hL) (computableGt_5 (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computableGt_36 {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => factorialInProof_28 (n a) (b a) := by
  unfold factorialInProof_28
  exact computableGt_5 (computableGtFactorial_2 hn) (computableGt_7 (computableGt_6 hb (.const 1)) hn)

private theorem computableGt_42 {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => arithmeticRoth_8 (s a) (D a) := by
  unfold arithmeticRoth_8
  exact computableGt_6 (computableGt_5 (computableGt_5 (.const 2) hs) hD) (.const 1)

private theorem computableGt_51 {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => arithmeticRoth_14 (s a) (D a) := by
  unfold arithmeticRoth_14
  exact computableGt_5 (computableGt_6 (computableGt_5 hs (computableGt_6 (computableGt_6
    (computableGt_5 (computableGt_5 (.const 2) hs) hD) (computableGt_5 (.const 2) hD))
    (.const 1))) (.const 1)) (computableGt_6 hs (.const 1))

private theorem computableGt_38 {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => arithmeticRoth_17 (s a) (m a) (D a) (h a) := by
  have hT := computableGt_51 hs hD
  unfold arithmeticRoth_17
  exact computableGt_5 hm (computableGt_6 (computableGt_6 (computableGt_5
    (computableGt_7 (computableGt_6 hm (.const 1)) hT)
    (computableGt_6 (computableGt_5 hT (computableGt_6 (computableGt_6 hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computableGt_48 {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => factorialInProof_32 (N a) (T a) (h a) := by
  unfold factorialInProof_32
  exact computableGt_5 (computableGt_5 (computableGtFactorial_2 hN)
    (computableGt_7 (computableGt_6 hT (.const 2)) hN))
    (computableGt_6 (computableGt_5 hN hh) (.const 1))

private theorem computableTorsionBound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound (d a) := by
  unfold torsionBound
  exact computableGt_7 (computableGt_5 (.const 2) hd) (computableGt_6 hd (.const 1))

private theorem computableGt_216 {E h n : α → ℕ} (hE : Computable E) (hh : Computable h)
    (hn : Computable n) : Computable fun a => arithmeticRoth_67 (E a) (h a) (n a) := by
  unfold arithmeticRoth_67
  exact computableGt_5 (computableGt_6 hE (.const 1))
    (computableGt_6 (computableGt_6 hh (computableGt_5 hE hn)) (.const 1))

private theorem computableGt_152 {n H : α → ℕ} (hn : Computable n)
    (hH : Computable H) : Computable fun a => arithmeticRoth_75 (n a) (H a) := by
  unfold arithmeticRoth_75
  exact computableGt_5 (computableGt_6 hn (.const 1))
    (computableGt_6 (computableGt_6 (computableGt_6 hH
      (computableGt_5 (computableGt_6 hn (.const 1)) hn))
      (computableGt_5 (computableGt_7 (.const 3) (computableGt_6 hn (.const 1)))
        (computableGt_6 hn (.const 1)))) (.const 1))

private theorem computableGt_212 {s D E : α → ℕ} (hs : Computable s)
    (hD : Computable D) (hE : Computable E) :
    Computable fun a => arithmeticRoth_80 (s a) (D a) (E a) := by
  unfold arithmeticRoth_80
  exact computableGt_5 (computableGt_7 (computableGt_5 (.const 2) (computableGt_42 hs hD)) hs)
    (computableGt_5 (computableGt_6 (computableGt_51 hs hD) (.const 1)) hE)

private theorem computableGtFactorial_23 {d s m D E h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hE : Computable E)
    (hh : Computable h) :
    Computable fun a => factorialInProof_115 (d a) (s a) (m a) (D a) (E a) (h a) := by
  have hn := computableGt_212 hs hD hE
  have hH : Computable fun a => factorialInProof_140 (s a) (m a) (D a) (E a) (h a) := by
    unfold factorialInProof_140
    exact computableGt_152 hn (computableGt_48
      (computableGt_7 (computableGt_5 (.const 2) (computableGt_42 hs hD)) hs)
      (computableGt_51 hs hD)
      (computableGt_38 hs hm hD (computableGt_216 hE hh hn)))
  unfold factorialInProof_115
  exact computableGt_5 (computableGt_6 hn (.const 1))
    (computableGt_7 (.const 3) (computableGt_5 (computableGt_5 (.const 2) hd) hH))

private theorem computableGtFactorial_28 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    factorialInProof_115 q.2 q.1.2 (2 * q.1.2)
      (factorialInProof_28 q.1.2 (arithmeticRoth_19 q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound q.2)))
      q.1.1.1 (2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound q.2 + 2) := by
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hb : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) :=
    computableGt_5 (.const 2) (computableGt_5 (.const 2)
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hn : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
  have hd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := .snd
  have hT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => torsionBound q.2 := computableTorsionBound hd
  have hbT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) * torsionBound q.2 :=
    computableGt_5 hb hT
  have h2n : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.2 := computableGt_5 (.const 2) hn
  have hD : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      factorialInProof_28 q.1.2 (arithmeticRoth_19 q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound q.2)) :=
    computableGt_36 hn (computableGt_34 hn hd hbT)
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound q.2 + 2 :=
    computableGt_6 (computableGt_6 hb hbT) (.const 2)
  exact computableGtFactorial_23 hd hn h2n hD hk hh

private theorem computableRangeSup_2 : Computable₂ rangeSup_11 := by
  have hinImpl : Computable fun q : (ℕ × ℕ) × ℕ => (Finset.range (q.1.1.factorial + 1)).sup fun d =>
      factorialInProof_115 d q.2 (2 * q.2)
        (factorialInProof_28 q.2 (arithmeticRoth_19 q.2 d (2 * (2 * q.1.2) * torsionBound d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound d + 2) :=
    computableGtRange_6 (N := fun q : (ℕ × ℕ) × ℕ => q.1.1.factorial + 1)
      (F := fun q d => factorialInProof_115 d q.2 (2 * q.2)
        (factorialInProof_28 q.2 (arithmeticRoth_19 q.2 d (2 * (2 * q.1.2) * torsionBound d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound d + 2))
      (computableGt_6 (computableGtFactorial_2 (Computable.fst.comp .fst)) (.const 1))
      computableGtFactorial_28
  exact computableGtRange_6 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      factorialInProof_115 d n (2 * n)
        (factorialInProof_28 n (arithmeticRoth_19 n d (2 * (2 * p.2) * torsionBound d))) p.1
        (2 * (2 * p.2) + 2 * (2 * p.2) * torsionBound d + 2))
    (computableGt_6 .fst (.const 1)) hinImpl

theorem computableInProof_43 {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (maxRangeSup B N) :=
  Primrec.nat_max.to_comp.comp hN
    (computableGt_6 (computableRangeSup_2.comp .fst hB) (.const 1))

end Arithmetic.Roth.Positivity
