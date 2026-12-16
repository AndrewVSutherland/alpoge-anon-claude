module
public import P.EffectiveHeightBounds.LinearRecurrences.ComputableCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace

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

private theorem computableGt_217 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {f₁ f₂ f₃ f₄ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂)
    (h₃ : Computable f₃) (h₄ : Computable f₄) :
    Computable fun a => A (f₁ a) (f₂ a) (f₃ a) (f₄ a) :=
  hA.comp (h₁.pair (h₂.pair (h₃.pair h₄)))

private theorem computableGt_218 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2)
    {f₁ f₂ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂) :
    Computable fun a => C (f₁ a) (f₂ a) :=
  hC.comp (h₁.pair h₂)

private theorem computableGt_285 {d h : α → ℕ} (hd : Computable d)
    (hh : Computable h) :
    Computable fun a => arithmeticRoth_25 (d a) (h a) := by
  unfold arithmeticRoth_25
  exact computableGt_5 (.const 2) (computableGt_7 (.const 3)
    (computableGt_5 hd (computableGt_6 (computableGt_5 (.const 4) hh) (.const 1))))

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

private theorem computableGt_174 {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun a => arithmeticRoth_44 (k a) (H a) := by
  unfold arithmeticRoth_44
  exact computableGt_5 (computableGt_5 (.const 8) (computableGt_7 hk (.const 3)))
    (computableGt_6 hH (.const 1))

private theorem computableGt_271 {k H d : α → ℕ} (hk : Computable k) (hH : Computable H)
    (hd : Computable d) : Computable fun a => torsionBoundInProof (k a) (H a) (d a) := by
  have h₁ := computableGt_174 hk hH
  have h₂ := computableTorsionBound hd
  unfold torsionBoundInProof
  exact computableGt_5 hk (computableGt_6 (computableGt_6 h₁ (computableGt_5 h₂ hH)) (.const 1))

private theorem computableGt_280 {n d h : α → ℕ} (hn : Computable n) (hd : Computable d)
    (hh : Computable h) : Computable fun a => torsionBoundFactorial (n a) (d a) (h a) := by
  have hL := computableTorsionBound hd
  have hν : Computable fun a => 2 * h a * torsionBound (d a) :=
    computableGt_5 (computableGt_5 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound (d a) + 2 :=
    computableGt_6 (computableGt_6 (computableGt_5 (.const 2) hh) hν) (.const 2)
  have hδ := computableGt_69 hd hn (computableGt_5 (.const 2) hn)
    (computableGt_36 hn (computableGt_34 hn hd hν)) hc
  have hk : Computable fun a => 2 * n a * 3 ^ (d a * (2 * h a + 2 * h a * torsionBound (d a) + 2)) *
      factorialInProof_36 (d a) (n a) (2 * n a)
        (factorialInProof_28 (n a) (arithmeticRoth_19 (n a) (d a) (2 * h a * torsionBound (d a))))
        (2 * h a + 2 * h a * torsionBound (d a) + 2) + 1 :=
    computableGt_6 (computableGt_5 (computableGt_5 (computableGt_5 (.const 2) hn)
      (computableGt_7 (.const 3) (computableGt_5 hd hc))) hδ) (.const 1)
  have hR := computableGt_79 hn hk
  have hW := computableGt_100 hn hk (computableGt_7 (.const 3)
    (computableGt_5 hd (computableGt_6 (computableGt_5 (computableGt_5 hn hR) hν)
      (.const 1))))
  unfold torsionBoundFactorial
  exact computableGt_5 (computableGt_5 (.const 2) hL) (computableGt_6 hW (.const 2))

private theorem computableGt_241 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {n d h D : α → ℕ} (hn : Computable n) (hd : Computable d) (hh : Computable h)
    (hD : Computable D) : Computable fun a => rangeSup_2 A (n a) (d a) (h a) (D a) := by
  have hG := computableGt_285 hd hh
  have hsup : Computable fun a => (Finset.range (n a + 1)).sup
      (fun n' => A n' 0 (d a) (2 * arithmeticRoth_25 (d a) (h a) * n a * h a)) := by
    refine computableGtRange_6 (computableGt_6 hn (.const 1)) ?_
    have hn' : Computable fun p : α × ℕ => n p.1 := hn.comp .fst
    have hd' : Computable fun p : α × ℕ => d p.1 := hd.comp .fst
    have hh' : Computable fun p : α × ℕ => h p.1 := hh.comp .fst
    have hG' : Computable fun p : α × ℕ => arithmeticRoth_25 (d p.1) (h p.1) := hG.comp .fst
    exact computableGt_217 hA .snd (.const 0) hd'
      (computableGt_5 (computableGt_5 (computableGt_5 (.const 2) hG') hn') hh')
  unfold rangeSup_2
  exact computableGt_6 (computableGt_6 (computableGt_5 hsup (computableGt_6 (computableGt_6
    (.const 1) (computableGt_5 (computableGt_5 (.const 2) hn) hh)) hD))
    (computableGt_5 (computableGt_5 (.const 2) hG)
      (computableGt_6 hn (computableGt_5 (computableGt_5 (.const 2) hd) hh))))
    (.const 1)

private theorem computableGtAdd_21
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun p : (α × ℕ) × ℕ => rangeSup_2 A p.2 p.1.2
      (torsionBoundInProof (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) := by
  have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
    hk.comp (Computable.fst.comp .fst)
  have hHImpl : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
    hH.comp (Computable.fst.comp .fst)
  have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
  exact computableGt_241 hA .snd hd (computableGt_271 hk' hHImpl hd)
    (computableGt_5 (computableGt_218 hC hk' hd)
      (computableGt_6 (.const 1) (computableGt_5 hk' hHImpl)))

private theorem computableGt_226
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => rangeFactorial_5 A C (k a) (H a) := by
  have dualNumber_2 : Computable fun p : α × ℕ => torsionBound p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => rangeSup_2 A n p.2
        (torsionBoundInProof (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1))) + 1) :=
    computableGt_5 (computableTorsionBound .snd)
      (computableGt_6 (computableGtRange_6 (computableGt_6 (hk.comp .fst)
        (.const 1)) (computableGtAdd_21 hA hC hk hH)) (.const 1))
  unfold rangeFactorial_5
  exact computableGtRange_6 (computableGt_6 (computableGtFactorial_2 hk) (.const 1)) dualNumber_2

private theorem computableGt_247
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => rangeFactorial_3 A C (k a) (H a) := by
  have htermImpl : Computable fun p : (α × ℕ) × ℕ => rangeSup_2 A p.2 p.1.2
      (torsionBoundInProof (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) +
      torsionBoundFactorial p.2 p.1.2 (torsionBoundInProof (k p.1.1) (H p.1.1) p.1.2) := by
    have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
      hk.comp (Computable.fst.comp .fst)
    have hHImpl : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
      hH.comp (Computable.fst.comp .fst)
    have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
    exact computableGt_6 (computableGtAdd_21 hA hC hk hH)
      (computableGt_280 .snd hd (computableGt_271 hk' hHImpl hd))
  have dualNumber_2 : Computable fun p : α × ℕ => torsionBound p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => rangeSup_2 A n p.2
        (torsionBoundInProof (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1)) +
        torsionBoundFactorial n p.2 (torsionBoundInProof (k p.1) (H p.1) p.2)) + 1) :=
    computableGt_5 (computableTorsionBound .snd)
      (computableGt_6 (computableGtRange_6 (computableGt_6 (hk.comp .fst)
        (.const 1)) htermImpl) (.const 1))
  unfold rangeFactorial_3
  exact computableGtRange_6 (computableGt_6 (computableGtFactorial_2 hk) (.const 1)) dualNumber_2

theorem hAOfEq : ComputableCondition_47 := by
  intro A C hA hC
  have hA' := hA.of_eq fun q : ℕ × ℕ × ℕ × ℕ =>
    show A q = A (q.1, q.2.1, q.2.2.1, q.2.2.2) from rfl
  have hC' := hC.of_eq fun q : ℕ × ℕ => show C q = C (q.1, q.2) from rfl
  exact ⟨computableGt_226 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd,
    computableGt_247 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd⟩

end Arithmetic.Roth.Subspace
