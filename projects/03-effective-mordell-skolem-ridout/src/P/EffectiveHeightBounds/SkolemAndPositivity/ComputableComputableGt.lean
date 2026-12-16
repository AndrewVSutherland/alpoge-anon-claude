module

public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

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

private theorem computableGtRange_7 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => ∑ i ∈ Finset.range (N a), F a i := by
  refine (Computable.nat_rec (h := fun a p => F a p.1 + p.2) hN (.const 0)
    (Primrec.nat_add.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _

private theorem computableTorsionBound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound (d a) := by
  unfold torsionBound
  exact computableGt_7 (computableGt_5 (.const 2) hd) (computableGt_6 hd (.const 1))

private theorem computableGtSkolemPeriod {N : α → ℕ} (hN : Computable N) :
    Computable fun a => skolemPeriod (N a) := by
  unfold skolemPeriod
  exact computableGtFactorial_2 (computableTorsionBound (computableGtFactorial_2 hN))

private theorem computableGtFactorial_20 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => factorialInProof_57 (N a) (M a) := by
  unfold factorialInProof_57
  exact computableGt_5 (computableGtFactorial_2 hN) (computableGt_7 (computableGt_5
    (computableGt_7 hN hN) (computableGt_7 (computableGt_6 hM (.const 1)) hN)) hN)

private theorem computableGt_276 {N M L R : α → ℕ} (hN : Computable N)
    (hM : Computable M) (hL : Computable L) (hR : Computable R) :
    Computable fun a => arithmeticRoth_31 (N a) (M a) (L a) (R a) := by
  unfold arithmeticRoth_31
  exact computableGt_5 (computableGt_5 (computableGt_5 (computableGt_7 hN (.const 2))
    (computableGt_7 (computableGt_6 hM (.const 1)) hL))
    (computableGt_7 (computableGt_5 (.const 2) hL) hN)) hR

private theorem computableGt_180 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => skolemPeriodFactorial (N a) (M a) := by
  unfold skolemPeriodFactorial
  exact computableGt_276 hN hM (computableGtSkolemPeriod hN)
    (computableGtFactorial_20 hN hM)

private theorem computableGtRangeFactorial_3 {A : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => rangeFactorial_12 A (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), A p.2 (N p.1) d :=
    computableGtRange_7 (computableGt_6 (computableGtFactorial_2 hN') (.const 1))
      (hA.comp (Computable.pair (Computable.snd.comp .fst)
        (Computable.pair (hN'.comp .fst) .snd)))
  unfold rangeFactorial_12
  exact computableGtRange_7 (computableGt_6 hN (.const 1)) inner

private theorem computableGtRangeFactorial_2 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => rangeFactorial_13 C (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), C p.2 d :=
    computableGtRange_7 (computableGt_6 (computableGtFactorial_2 hN') (.const 1))
      (hC.comp (Computable.pair (Computable.snd.comp .fst) .snd))
  unfold rangeFactorial_13
  exact computableGtRange_7 (computableGt_6 hN (.const 1)) inner

private theorem computableGt_200 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => rangeFactorialSkolemPeriod A C (N a) (M a) := by
  have hR := computableGt_180 hN hM
  unfold rangeFactorialSkolemPeriod
  exact computableGt_6 (computableGt_6 (computableGt_5 (computableGtRangeFactorial_3 hA hN)
    (computableGt_6 (computableGt_6 (computableGt_6 (.const 1)
      (computableGt_5 (computableGtSkolemPeriod hN) (computableGt_6 hM (.const 1))))
      (computableGt_5 hN hR))
      (computableGt_5 (computableGtRangeFactorial_2 hC hN) (computableGt_6 hM (.const 2))))) hR)
    (.const 1)

private theorem computableGt_288 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => rangeSkolemPeriod A C (N a) (M a) := by
  have term : Computable fun p : α × ℕ =>
      skolemPeriod p.2 * (rangeFactorialSkolemPeriod A C p.2 (M p.1) + 1) :=
    computableGt_5 (computableGtSkolemPeriod .snd)
      (computableGt_6 (computableGt_200 hA hC .snd (hM.comp .fst)) (.const 1))
  unfold rangeSkolemPeriod
  exact computableGt_6 (computableGtRange_7 (computableGt_6 hN (.const 1)) term) hN

private theorem computableGtSkolemPeriod_2 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => skolemPeriodInProof A C (N a) (M a) := by
  unfold skolemPeriodInProof
  exact computableGt_6 (computableGt_288 hA hC hN hM) (computableGtSkolemPeriod hN)

theorem computableComputableGt : ComputableSkolemPeriodCondition := by
  intro A C hA hC
  exact ⟨computableGtSkolemPeriod Computable.id,
    computableGt_288 hA hC .fst .snd,
    computableGtSkolemPeriod_2 hA hC .fst .snd⟩

end Arithmetic.Roth.Subspace
