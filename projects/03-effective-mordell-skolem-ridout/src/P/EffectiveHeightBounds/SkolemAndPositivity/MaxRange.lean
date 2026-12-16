import P.EffectiveHeightBounds.LinearRecurrences.TorsionBoundFactorial

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace

def rangeSup_8 (B : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    torsionBoundFactorial_3 n d (2 * B k H)

def maxRange_3 (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) ((Finset.range (k + 1)).sup (fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    torsionBoundFactorial_2 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H))) + 1)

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

private theorem computableGt_79 {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => arithmeticRoth_28 (n a) (k a) := by
  unfold arithmeticRoth_28
  exact computableGt_5 (computableGt_5 (.const 16)
    (computableGt_7 (computableGt_6 hn (.const 1)) (.const 2)))
    (computableGt_7 hk (.const 4))

private theorem computableGt_100 {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => arithmeticRoth_35 (n a) (k a) (κ a) := by
  have hR := computableGt_79 hn hk
  unfold arithmeticRoth_35
  exact computableGt_6 (computableGt_5 (computableGt_5 (.const 4) hκ)
    (computableGt_7 (computableGt_6 (computableGt_5 (.const 2) hR) (.const 1)) hn))
    (.const 1)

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

private theorem computableGt_69 {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => factorialInProof_36 (d a) (s a) (m a) (D a) (h a) := by
  have hB := computableGt_42 hs hD
  have hN : Computable fun a => (2 * arithmeticRoth_8 (s a) (D a)) ^ s a :=
    computableGt_7 (computableGt_5 (.const 2) hB) hs
  have hdetImpl := computableGt_48 hN (computableGt_51 hs hD)
    (computableGt_38 hs hm hD hh)
  unfold factorialInProof_36
  exact computableGt_5 (computableGt_6 hN (.const 1)) (computableGt_7 (.const 3)
    (computableGt_5 (computableGt_5 (.const 2) hd) hdetImpl))

private theorem computableTorsionBound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound (d a) := by
  unfold torsionBound
  exact computableGt_7 (computableGt_5 (.const 2) hd) (computableGt_6 hd (.const 1))

private theorem computableGt_202 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => torsionBoundFactorial_3 (n a) (d a) (h a) := by
  have hL := computableTorsionBound hd
  have hν : Computable fun a => 2 * h a * torsionBound (d a) :=
    computableGt_5 (computableGt_5 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound (d a) + 2 :=
    computableGt_6 (computableGt_6 (computableGt_5 (.const 2) hh) hν) (.const 2)
  have hδ := computableGt_69 hd hn (computableGt_5 (.const 2) hn)
    (computableGt_36 hn (computableGt_34 hn hd hν)) hc
  have hk : Computable fun a => 4 * n a * 3 ^ (d a * (2 * h a + 2 * h a * torsionBound (d a) + 2)) *
      factorialInProof_36 (d a) (n a) (2 * n a)
        (factorialInProof_28 (n a) (arithmeticRoth_19 (n a) (d a) (2 * h a * torsionBound (d a))))
        (2 * h a + 2 * h a * torsionBound (d a) + 2) + 1 :=
    computableGt_6 (computableGt_5 (computableGt_5 (computableGt_5 (.const 4) hn)
      (computableGt_7 (.const 3) (computableGt_5 hd hc))) hδ) (.const 1)
  have hR := computableGt_79 hn hk
  have hW := computableGt_100 hn hk (computableGt_7 (.const 3)
    (computableGt_5 hd (computableGt_6 (computableGt_5 (computableGt_5 hn hR) hν)
      (.const 1))))
  unfold torsionBoundFactorial_3
  exact computableGt_5 (computableGt_5 (.const 2) hL) (computableGt_6 hW (.const 2))

private theorem computableGt_223 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => torsionBoundFactorial_2 (n a) (d a) (h a) := by
  have hL := computableTorsionBound hd
  have hν : Computable fun a => 2 * h a * torsionBound (d a) :=
    computableGt_5 (computableGt_5 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound (d a) + 2 :=
    computableGt_6 (computableGt_6 (computableGt_5 (.const 2) hh) hν) (.const 2)
  have hδ := computableGt_69 hd hn (computableGt_5 (.const 2) hn)
    (computableGt_36 hn (computableGt_34 hn hd hν)) hc
  unfold torsionBoundFactorial_2
  exact computableGt_5 (computableGt_5 (.const 4) hδ) (computableGt_7 (.const 3) (computableGt_5 hd hh))

theorem computableRangeSup {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ (rangeSup_8 B) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computableGt_5 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hinImpl : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => torsionBoundFactorial_3 p.2 d (2 * B p.1.1 p.1.2) :=
    computableGtRange_6 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => torsionBoundFactorial_3 p.2 d (2 * B p.1.1 p.1.2))
      (computableGt_6 (computableGtFactorial_2 (Computable.fst.comp .fst)) (.const 1))
      (computableGt_202 (Computable.snd.comp .fst) .snd hh)
  exact computableGtRange_6 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      torsionBoundFactorial_3 n d (2 * B p.1 p.2))
    (computableGt_6 .fst (.const 1)) hinImpl

theorem computableMaxRange {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (maxRange_3 B N) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computableGt_5 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have htermImpl : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      torsionBoundFactorial_2 q.1.2 q.2 (2 * B q.1.1.1 q.1.1.2) * q.1.1.1 * q.1.1.1 *
        3 ^ (q.2 * (2 * B q.1.1.1 q.1.1.2)) :=
    computableGt_5 (computableGt_5 (computableGt_5
      (computableGt_223 (Computable.snd.comp .fst) .snd hh) hk) hk)
      (computableGt_7 (.const 3) (computableGt_5 .snd hh))
  have hinImpl : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => torsionBoundFactorial_2 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)) :=
    computableGtRange_6 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => torsionBoundFactorial_2 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)))
      (computableGt_6 (computableGtFactorial_2 (Computable.fst.comp .fst)) (.const 1)) htermImpl
  have hout : Computable fun p : ℕ × ℕ => (Finset.range (p.1 + 1)).sup fun n =>
      (Finset.range (p.1.factorial + 1)).sup fun d =>
        torsionBoundFactorial_2 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)) :=
    computableGtRange_6 (N := fun p : ℕ × ℕ => p.1 + 1)
      (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
        torsionBoundFactorial_2 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)))
      (computableGt_6 .fst (.const 1)) hinImpl
  exact Primrec.nat_max.to_comp.comp hN (computableGt_6 hout (.const 1))

end Arithmetic.Roth.Positivity
