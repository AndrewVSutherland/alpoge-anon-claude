import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

namespace Arithmetic.TangentFormHeights

namespace ComputableValuationIdentityCondition

theorem computableGt_6 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

theorem computableGt_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem computableGt_7 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

theorem computableGtMax {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

theorem powEqRec (f : ℕ → ℕ) (n j : ℕ) :
    f^[j] n = Nat.rec (motive := fun _ => ℕ) n (fun _ value => f value) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

theorem rangeEqRec_2 (g : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup g = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k value => max (g (k + 1)) value) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computableGtRange_9 {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ} (hg : Computable₂ g)
    (hn : Computable n) : Computable fun a => (Finset.range (n a + 1)).sup (g a) := by
  have step : Computable₂ fun (a : α) (q : ℕ × ℕ) => max (g a (q.1 + 1)) q.2 :=
    computableGtMax (hg.comp Computable.fst (computableGt_6 (Computable.fst.comp Computable.snd) (Computable.const 1)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0)) step).of_eq fun a =>
    (rangeEqRec_2 (g a) (n a)).symm

theorem computableInProof_57 {e : ℕ → ℕ} (he : Computable e) : Computable (matrixEqFinitePlace e) := by
  have next : Computable fun n => e n + 1 := computableGt_6 he (Computable.const 1)
  exact (computableGt_6 Computable.id (computableGt_7 next next)).of_eq fun n => rfl

theorem computableMvPolynomial {e : ℕ → ℕ} (he : Computable e) : Computable₂ (mvPolynomialInProof_105 e) := by
  have step : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => matrixEqFinitePlace e q.2 :=
    (computableInProof_57 he).comp (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd Computable.fst step).of_eq fun p =>
    (powEqRec (matrixEqFinitePlace e) p.1 p.2).symm

theorem computableInProof_75 : Computable factorialMvPolynomial_2 := by
  have three : Computable fun n : ℕ => n + 3 := computableGt_6 Computable.id (Computable.const 3)
  have four : Computable fun n : ℕ => n + 4 := computableGt_6 Computable.id (Computable.const 4)
  exact (computableGt_6 (computableGt_6 (computableGt_5 three (computableGt_7 four three)) Computable.id)
    (Computable.const 4)).of_eq fun n => rfl

theorem computableInProof_104 : Computable factorialMvPolynomial := by
  have two : Computable fun n : ℕ => n + 2 := computableGt_6 Computable.id (Computable.const 2)
  exact (computableGt_7 two (computableGt_5 (Computable.const 2) (computableGt_7 two (Computable.const 2)))).of_eq
    fun n => rfl

theorem computableGtAdd_17 : Computable fun n => factorialMvPolynomial_4 3 (n + 2) := by
  have two : Computable fun n : ℕ => n + 2 := computableGt_6 Computable.id (Computable.const 2)
  have null : Computable fun n : ℕ => factorialInProof_4 3 (n + 2) :=
    (computableGt_6 (computableGt_5 (Computable.const 3) (computableGt_7 two (Computable.const (2 ^ 3))))
      (Computable.const 1)).of_eq fun n => rfl
  exact (computableGt_7 (computableGt_6 null (Computable.const 1)) (Computable.const (2 * 3))).of_eq fun n => rfl

theorem computableValuationIdentity {e : ℕ → ℕ} (he : Computable e) : Computable (valuationIdentity_5 e) := by
  have one : Computable fun n : ℕ => n + 1 := computableGt_6 Computable.id (Computable.const 1)
  have size : Computable fun n => mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) (factorialMvPolynomial_2 n) :=
    (computableMvPolynomial he).comp computableInProof_75 computableInProof_75
  exact (computableGt_6 (computableGt_6 (computableGt_6 (computableGt_6
    (computableGt_5 one (computableInProof_104.comp size)) computableInProof_75) (Computable.const 1))
    (computableGt_5 (Computable.const 8) (computableGt_7 one (Computable.const 3))))
    (computableGt_5 computableGtAdd_17 one)).of_eq fun n => rfl

theorem computableLift {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (lift e C) := by
  have family : Computable₂ fun (p : ℕ × ℕ) (j : ℕ) => C (mvPolynomialInProof_105 e (factorialMvPolynomial_2 p.1) j) p.2 :=
    hC.comp ((computableMvPolynomial he).comp (computableInProof_75.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.snd.comp Computable.fst)
  exact (computableGtRange_9 family (computableInProof_75.comp Computable.fst)).of_eq fun p => rfl

end ComputableValuationIdentityCondition

open ComputableValuationIdentityCondition in
theorem computable_liftedBounds : ComputableValuationIdentityCondition := fun _ _ he hC => ⟨computableValuationIdentity he, computableLift he hC⟩

end Arithmetic.TangentFormHeights
