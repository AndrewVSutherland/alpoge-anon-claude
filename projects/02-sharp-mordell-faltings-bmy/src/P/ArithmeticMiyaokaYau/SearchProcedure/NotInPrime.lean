import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition

noncomputable section

namespace Arithmetic.EffectiveFormImpl.ArithmeticCondition_71

open V.SchemeSetting SearchHeights

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem arithmeticEffectiveForm_15 {R S : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) (e : ∀ a x, S a x ↔ R a x) :
    ComputableEncodeBoundCondition S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem notCongr_2 {R S : α → (ℕ → ℂ) → Prop} (h : MvPolynomialIdealCondition_2 R) (e : ∀ a x, S a x ↔ R a x) :
    MvPolynomialIdealCondition_2 S :=
  ⟨arithmeticEffectiveForm_15 h.1 e, arithmeticEffectiveForm_15 h.2 fun a x => not_congr (e a x)⟩

theorem inlEqMonomial {φ ψ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) (e : ∀ a x, ψ a x = φ a x) : VarNatNegPairCases ψ := by
  rwa [show ψ = φ from funext fun a => funext fun x => e a x]

theorem parGt (T : BallEtaleSizedIteratesData) {R : β → (ℕ → ℂ) → Prop} (h : MvPolynomialIdealCondition_2 R) {f : α → β}
    (hf : Computable f) {v : α × ℕ → ℕ} (hvImpl : Computable v) :
    MvPolynomialIdealCondition_2 fun a x => R (f a) fun i => x (v (a, i)) :=
  ⟨T.parInProof_3.comp h.1 hf hvImpl, T.parInProof_3.comp h.2 hf hvImpl⟩

theorem aevalIff (T : BallEtaleSizedIteratesData) {φ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) : MvPolynomialIdealCondition_2 fun a x => φ a x = 0 :=
  notCongr_2 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem termVarGt (T : BallEtaleSizedIteratesData) {c : α → SearchProcedure} (hc : Computable c) : VarNatNegPairCases fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem addGt_51 (T : BallEtaleSizedIteratesData) {c : α → SearchProcedure} (hc : Computable c) :
    VarNatNegPairCases fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

@[reducible] def subalgebraInProof (q : List SearchProcedure × SearchProcedure) (x : ℕ → ℂ) : Prop := (∀ c ∈ q.1, c.val x = 0) ∧ q.2.val x ≠ 0

theorem searchProcedureGtSubalgebra (T : BallEtaleSizedIteratesData) : MvPolynomialIdealCondition_2 fun (q : List SearchProcedure × SearchProcedure) x => subalgebraInProof q x := by
  have h0 : MvPolynomialIdealCondition_2 fun (p : (List SearchProcedure × SearchProcedure) × SearchProcedure) x => p.2.val x = 0 :=
    aevalIff T (termVarGt T Computable.snd)
  have h1 := (T.term.computableInProof_7 h0 (l := fun q : List SearchProcedure × SearchProcedure => q.1) Computable.fst).1
  have h2 := T.term.not (aevalIff T (termVarGt T (c := fun q : List SearchProcedure × SearchProcedure => q.2) Computable.snd))
  exact notCongr_2 (T.term.and h1 h2) fun q x => Iff.rfl

abbrev RingExpCharProveClosedDistance : Type := List SearchProcedure × List SearchProcedure × List SearchProcedure × SearchProcedure × ℕ

abbrev PostCarrier : Type := List SearchProcedure × SearchProcedure

abbrev MonicCondition : Type := List RingExpCharProveClosedDistance × List PostCarrier

theorem computableGt_115 : Computable fun p : RingExpCharProveClosedDistance => p.1 := Computable.fst
theorem computableGt_43 : Computable fun p : RingExpCharProveClosedDistance => p.2.1 := Computable.fst.comp Computable.snd
theorem computableGt_266 : Computable fun p : RingExpCharProveClosedDistance => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computableGt_92 : Computable fun p : RingExpCharProveClosedDistance => p.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem computableGt_287 : Computable fun p : RingExpCharProveClosedDistance => p.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))

def SubmonoidMatrixSubmoduleIdealData (p : RingExpCharProveClosedDistance) (z : ℕ → ℂ) : ℂ := p.2.2.2.1.val (fun i => z (i + 1)) * z 0 ^ (p.2.2.2.2 + 1) +
  ((List.range (p.2.2.2.2 + 1)).map fun i => (p.2.1.getD i []).val (fun i => z (i + 1)) * z 0 ^ i).sum

def mvPowerSeries_2 (p : RingExpCharProveClosedDistance) (z : ℕ → ℂ) : ℕ → ℂ :=
  normLeBoundedContinuousFunction (fun i => z (i + 1)) fun j => (p.2.2.1.getD j []).val z / p.2.2.2.1.val fun i => z (i + 1)

@[reducible] def notInPrime (E : α → List SearchProcedure) (q : α × RingExpCharProveClosedDistance) (z : ℕ → ℂ) : Prop :=
  subalgebraInProof (q.2.1, q.2.2.2.2.1) (fun i => z (i + 1)) ∧ SubmonoidMatrixSubmoduleIdealData q.2 z = 0 ∧ ∃ c ∈ E q.1, c.val (mvPowerSeries_2 q.2 z) ≠ 0

theorem termVarGt_2 (T : BallEtaleSizedIteratesData) : VarNatNegPairCases fun (p : RingExpCharProveClosedDistance) z => SubmonoidMatrixSubmoduleIdealData p z := by
  have hθ : VarNatNegPairCases fun (_ : RingExpCharProveClosedDistance) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hIcoMembership : VarNatNegPairCases fun (_ : RingExpCharProveClosedDistance × ℕ) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hs : VarNatNegPairCases fun (pi : RingExpCharProveClosedDistance × ℕ) (z : ℕ → ℂ) =>
      (pi.1.2.1.getD pi.2 []).val (fun i => z (i + 1)) * z 0 ^ pi.2 :=
    T.term.mul (addGt_51 T ((Primrec.list_getD []).to_comp.comp (computableGt_43.comp Computable.fst) Computable.snd))
      (T.term.pow hIcoMembership Computable.snd)
  have hsum := T.term.sum hs (l := fun p : RingExpCharProveClosedDistance => List.range (p.2.2.2.2 + 1))
    (Primrec.list_range.to_comp.comp (Computable.succ.comp computableGt_287))
  exact T.term.add (T.term.mul (addGt_51 T computableGt_92) (T.term.pow hθ (Computable.succ.comp computableGt_287))) hsum

theorem computablePredPrimrecRelGt (T : BallEtaleSizedIteratesData) : VarNatNegPairCases fun (pj : RingExpCharProveClosedDistance × ℕ) z => mvPowerSeries_2 pj.1 z pj.2 := by
  have hb : ComputablePred fun pj : RingExpCharProveClosedDistance × ℕ => pj.2 % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hA : VarNatNegPairCases fun (pj : RingExpCharProveClosedDistance × ℕ) (z : ℕ → ℂ) => z (pj.2 / 2 + 1) :=
    T.term.var (Computable.succ.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
  have hB : VarNatNegPairCases fun (pj : RingExpCharProveClosedDistance × ℕ) (z : ℕ → ℂ) =>
      (pj.1.2.2.1.getD (pj.2 / 2) []).val z / pj.1.2.2.2.1.val fun i => z (i + 1) :=
    T.term.div (termVarGt T ((Primrec.list_getD []).to_comp.comp (computableGt_266.comp Computable.fst)
      (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))) (addGt_51 T (computableGt_92.comp Computable.fst))
  exact inlEqMonomial (T.term.ite hb hA hB) fun pj z => rfl

theorem notInPrimeGt (T : BallEtaleSizedIteratesData) {E : α → List SearchProcedure} (hE : Computable E) :
    ComputableEncodeBoundCondition fun (q : α × RingExpCharProveClosedDistance) z => notInPrime E q z := by
  have h1 : ComputableEncodeBoundCondition fun (q : α × RingExpCharProveClosedDistance) (z : ℕ → ℂ) => subalgebraInProof (q.2.1, q.2.2.2.2.1) fun i => z (i + 1) :=
    T.parInProof_3.comp (searchProcedureGtSubalgebra T).1 (f := fun q : α × RingExpCharProveClosedDistance => (q.2.1, q.2.2.2.2.1))
      ((computableGt_115.comp Computable.snd).pair (computableGt_92.comp Computable.snd))
      (v := fun submoduleMatrix_20 : (α × RingExpCharProveClosedDistance) × ℕ => submoduleMatrix_20.2 + 1) (Computable.succ.comp Computable.snd)
  have h2 : ComputableEncodeBoundCondition fun (q : α × RingExpCharProveClosedDistance) (z : ℕ → ℂ) => SubmonoidMatrixSubmoduleIdealData q.2 z = 0 :=
    (aevalIff T (T.term.comp (termVarGt_2 T) (f := fun q : α × RingExpCharProveClosedDistance => q.2) Computable.snd
      (v := fun submoduleMatrix_20 : (α × RingExpCharProveClosedDistance) × ℕ => submoduleMatrix_20.2) Computable.snd)).1
  have hvImpl : VarNatNegPairCases fun (qc : (α × RingExpCharProveClosedDistance) × SearchProcedure) (z : ℕ → ℂ) => qc.2.val (mvPowerSeries_2 qc.1.2 z) :=
    T.term.val (c := fun qc : (α × RingExpCharProveClosedDistance) × SearchProcedure => qc.2) Computable.snd
      (φ := fun (termInProof_8 : ((α × RingExpCharProveClosedDistance) × SearchProcedure) × ℕ) z => mvPowerSeries_2 termInProof_8.1.1.2 z termInProof_8.2)
      (T.term.comp (computablePredPrimrecRelGt T) (f := fun termInProof_8 : ((α × RingExpCharProveClosedDistance) × SearchProcedure) × ℕ => (termInProof_8.1.1.2, termInProof_8.2))
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
        (v := fun p : (((α × RingExpCharProveClosedDistance) × SearchProcedure) × ℕ) × ℕ => p.2) Computable.snd)
  have h3 : ComputableEncodeBoundCondition fun (q : α × RingExpCharProveClosedDistance) (z : ℕ → ℂ) => ∃ c ∈ E q.1, c.val (mvPowerSeries_2 q.2 z) ≠ 0 :=
    T.parInProof_3.any (R := fun (qc : (α × RingExpCharProveClosedDistance) × SearchProcedure) z => qc.2.val (mvPowerSeries_2 qc.1.2 z) ≠ 0)
      (T.term.not (aevalIff T hvImpl)).1 (hE.comp Computable.fst)
  exact arithmeticEffectiveForm_15 (T.parInProof_3.and h1 (T.parInProof_3.and h2 h3)) fun q z => Iff.rfl

theorem addEqZ (z : ℕ → ℂ) : logGtRec (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem rangeIdentity_232 (g : ℕ → ℂ) (m : ℕ) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

open Polynomial in
theorem rangeEqZero_17 (d : ℂ) (hd : d ≠ 0) (w : ℕ → ℂ) (n : ℕ) :
    ∃ θ : ℂ, d * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => w i * θ ^ i).sum = 0 := by
  let f : ℂ[X] := C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)
  have h1 : (C d * X ^ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow _ hd
  have h2 : (∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree < (C d * X ^ (n + 1)).degree := by
    rw [h1]; exact degree_sum_fin_lt (fun i : Fin (n + 1) => w i)
  have hdegImpl : 0 < f.degree := by
    change 0 < (C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree
    rw [degree_add_eq_left_of_degree_lt h2, h1]
    exact_mod_cast Nat.succ_pos n
  obtain ⟨θ, hθ⟩ := Complex.exists_root hdegImpl
  refine ⟨θ, ?_⟩
  have h := hθ.eq_zero
  simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
  rw [rangeIdentity_232, ← h, Fin.sum_univ_eq_sum_range (fun i => w i * θ ^ i)]

end Arithmetic.EffectiveFormImpl.ArithmeticCondition_71
