module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

private theorem primrecInProof : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  show (fun x => a * x)^[n] 1 = a ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private theorem primrecFactorial : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun k acc => (k + 1) * acc) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrecGtRange_2 {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun x n => ∑ i ∈ Finset.range n, f x i := by
  have h := Primrec.nat_rec (f := fun _ : α => 0) (g := fun x p => p.2 + f x p.1) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine h.of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem primrecInProof_34 : Primrec arithmeticExplicitInequalities_6 := by
  have hrunImpl : Primrec arithmeticExplicitInequalities_22 :=
    Primrec.nat_add.comp (primrecInProof.comp (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id)
      (Primrec.const 2)) (Primrec.const 100)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrecInProof.comp hrunImpl Primrec.id))
    (Primrec.nat_mul.comp (Primrec.const 5)
      (primrecInProof.comp (Primrec.nat_mul.comp (Primrec.const 1200) Primrec.id) Primrec.id))

private theorem primrecInProof_52 : Primrec₂ arithmeticExplicitInequalities_26 := by
  have ha2Impl : Primrec fun p : ℕ × ℕ => p.1 + 2 := Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (primrecInProof.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))))
        (Primrec.nat_mul.comp (Primrec.const 2) (primrecInProof_34.comp ha2Impl)))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const 1)

private theorem primrecFactorial_9 : Primrec₂ factorialInProof_82 := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hj : Primrec fun p : ℕ × ℕ => p.2 + 1 := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => f p ^ 2 :=
    fun hf => primrecInProof.comp hf (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) (hsq hg)) (hsq hj))
        (Primrec.const 1))
      Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hj)
      (hsq (primrecFactorial.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hg) hj) (Primrec.const 1)))))

private theorem primrecGtRange_4 : Primrec₂ fun a j : ℕ =>
    ∑ g ∈ Finset.range (arithmeticExplicitInequalities_26 a j + 1),
      factorialInProof_82 g (2 * (j + 1) * arithmeticExplicitInequalities_26 a j ^ (a + 1)) := by
  have hCutEqMin : Primrec fun q : (ℕ × ℕ) × ℕ => arithmeticExplicitInequalities_26 q.1.1 q.1.2 :=
    primrecInProof_52.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hf : Primrec₂ fun (p : ℕ × ℕ) (g : ℕ) =>
      factorialInProof_82 g (2 * (p.2 + 1) * arithmeticExplicitInequalities_26 p.1 p.2 ^ (p.1 + 1)) :=
    primrecFactorial_9.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
        (primrecInProof.comp hCutEqMin (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))))
  exact (primrecGtRange_2 hf).comp Primrec.id
    (Primrec.nat_add.comp (primrecInProof_52.comp Primrec.fst Primrec.snd) (Primrec.const 1))

private theorem computableInProof_90 {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable (arithmeticExplicitInequalities_7 c) := by
  have hk : Computable fun k : ℕ => 60 * k := (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id).to_comp
  exact Primrec.nat_add.to_comp.comp
    (primrecInProof.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (primrecInProof.to_comp.comp (Computable.const 4) hk)
        (hc.comp hk (Computable.const 1)))
      (Computable.const 2))
    (Computable.const 1)

theorem computableCondition_44 : ComputableCondition_93 := by
  intro c hc
  have hOneBound_24 : Computable fun p : ℕ × ℕ => 8 * (p.2 + 1) * arithmeticExplicitInequalities_7 c (p.1 + 2) ^ (p.1 + 1) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp
      (primrecInProof.to_comp.comp
        ((computableInProof_90 hc).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).to_comp)
  exact (Primrec.nat_add.to_comp.comp hOneBound_24 primrecGtRange_4.to_comp).to₂

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
