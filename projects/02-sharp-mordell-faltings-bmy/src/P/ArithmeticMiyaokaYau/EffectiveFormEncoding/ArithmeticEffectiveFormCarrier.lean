import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.SearchProcedure
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

theorem searchProcedureGtEffectiveForm_2 (T : BallEtaleSizedIteratesData) : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ) x => EffectiveFormImpl.Proj a.1 a.2 x := by
  have hvImpl : Primrec fun s : (List SearchProcedure × ℕ) × ℕ => if s.2 < 2 * s.1.2 then 2 * s.2 else 2 * s.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  have hR : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ) w =>
      ArithmeticSearchHeightsCondition a.1 fun i => w (if i < 2 * a.2 then 2 * i else 2 * i + 1) :=
    arithmeticEffectiveForm_19 T searchProcedureGt_2 (f := fun a : List SearchProcedure × ℕ => a.1) Computable.fst hvImpl.to_comp fun _ _ => Iff.rfl
  refine arithmeticEffectiveForm_12 (addIdentityGt T hR) fun a x => ?_
  have e : ∀ y : ℕ → ℂ, (fun i => normLeBoundedContinuousFunction x y (if i < 2 * a.2 then 2 * i else 2 * i + 1)) =
      fun i => if i < 2 * a.2 then x i else y i := fun y => by
    funext i
    split_ifs <;> simp
  show (∃ y, _) ↔ _
  exact exists_congr fun y => by rw [e y]

theorem effectiveFormGt_5 (T : BallEtaleSizedIteratesData) : MvPolynomialIdealCondition_2 fun (r : ℕ) x => EffectiveFormImpl.IntermediateFieldSubmoduleRangeData r x := by
  have h1 : MvPolynomialIdealCondition_2 fun (p : ℕ × ℕ) x => x (2 * p.2) ≠ 0 :=
    termNotGt T (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp) (evalIdentityTermGt T)
  have h2 : MvPolynomialIdealCondition_2 fun (p : ℕ × ℕ) x => x (2 * p.2 + 1) ≠ 0 :=
    termNotGt T (T.term.var (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp)
      (evalIdentityTermGt T)
  exact addIdentityHgEq (T.term.and (T.term.below h1 (n := fun r : ℕ => r) Computable.id).2
    (T.term.below h2 (n := fun r : ℕ => r) Computable.id).2) fun _ _ => Iff.rfl

def EffectiveFormMonicConditionCondition (r n N l i e : ℕ) (x γ : ℕ → ℂ) (τ f : ℂ) : Prop :=
  x (2 * l + 1) = 0 ∨ EffectiveFormImpl.MonicCondition N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else EffectiveFormImpl.aevalEqRange r x u / x (2 * l + 1)

theorem iffTautoMulLeftCancel (r : ℕ) (x : ℕ → ℂ) (n N : ℕ) (γ : ℕ → ℂ) (τ : ℂ) :
    EffectiveFormImpl.MonicConditionCondition r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ ∀ l < r, ∀ i < r, ∀ e ≤ 1, EffectiveFormMonicConditionCondition r n N l i e x γ τ f := Iff.rfl

abbrev ArithmeticEffectiveFormCarrier_2 : Type := (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem addGt_118 (T : BallEtaleSizedIteratesData) : MvPolynomialIdealCondition_2 fun (p : ArithmeticEffectiveFormCarrier_2) w =>
    EffectiveFormMonicConditionCondition p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * (2 * k + 1)))
      (fun k => w (2 * (2 * (k + 1)))) (w (2 * 0)) (w 1) := by
  have pa : Primrec fun p : ArithmeticEffectiveFormCarrier_2 => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : ArithmeticEffectiveFormCarrier_2 => p.1.1.1.1 := Primrec.fst.comp pa
  have existsIsUnitFactorial_2 : Primrec fun p : ArithmeticEffectiveFormCarrier_2 => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have filterIdentity : Primrec fun p : ArithmeticEffectiveFormCarrier_2 => p.1.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp pa)
  have pl : Primrec fun p : ArithmeticEffectiveFormCarrier_2 => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pi : Primrec fun p : ArithmeticEffectiveFormCarrier_2 => p.1.2 := Primrec.snd.comp Primrec.fst
  have valuationLtOne_3 : Primrec fun p : ArithmeticEffectiveFormCarrier_2 => p.2 := Primrec.snd
  have aevalIdentity_25 : ∀ {γ : Type} [Primcodable γ] {g : γ → ℕ}, Primrec g → Primrec fun c => 2 * (2 * g c + 1) :=
    fun hg => Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  have hxl : VarNatNegPairCases fun (p : ArithmeticEffectiveFormCarrier_2) w => w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) :=
    T.term.var (aevalIdentity_25 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hxi : VarNatNegPairCases fun (p : ArithmeticEffectiveFormCarrier_2) w => w (2 * (2 * (2 * p.1.2) + 1)) :=
    T.term.var (aevalIdentity_25 (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hτ : VarNatNegPairCases fun (_ : ArithmeticEffectiveFormCarrier_2) w => w (2 * 0) := T.term.var (Computable.const (2 * 0))
  have hf : VarNatNegPairCases fun (_ : ArithmeticEffectiveFormCarrier_2) w => w 1 := T.term.var (Computable.const 1)
  have hy : VarNatNegPairCases fun (p : ArithmeticEffectiveFormCarrier_2) w => w 1 * w (2 * (2 * (2 * p.1.2) + 1)) ^ p.1.1.1.2.1 * w (2 * 0) ^ p.2 /
      w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) ^ p.1.1.1.2.1 :=
    T.term.div (T.term.mul (T.term.mul hf (T.term.pow hxi existsIsUnitFactorial_2.to_comp)) (T.term.pow hτ valuationLtOne_3.to_comp))
      (T.term.pow hxl existsIsUnitFactorial_2.to_comp)
  have hγ : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier_2 × ℕ) w => w (2 * (2 * (q.2 / 2 + 1))) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to_comp
  have hCutEqMin : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier_2 × ℕ) w => EffectiveFormImpl.aevalEqRange q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 :=
    T.term.comp (effectiveFormGt T) (f := fun q : ArithmeticEffectiveFormCarrier_2 × ℕ => (q.1.1.1.1.1, q.2))
      (v := fun s : (ArithmeticEffectiveFormCarrier_2 × ℕ) × ℕ => 2 * (2 * s.2 + 1))
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp (aevalIdentity_25 Primrec.snd).to_comp
  have hAddIdentity_265 : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier_2 × ℕ) w => w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.var (aevalIdentity_25 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (pl.comp Primrec.fst)))).to_comp
  have hz : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier_2 × ℕ) w => if q.2 % 2 = 0 then w (2 * (2 * (q.2 / 2 + 1))) else
      EffectiveFormImpl.aevalEqRange q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 / w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.ite (b := fun q : ArithmeticEffectiveFormCarrier_2 × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      hγ (T.term.div hCutEqMin hAddIdentity_265)
  have h0 := valueEqZero_353 T hxl
  have hc := effectiveFormGt_2 T (N := fun p : ArithmeticEffectiveFormCarrier_2 => p.1.1.1.2.2) filterIdentity.to_comp hy hz
  exact addIdentityHgEq (T.term.or h0 hc) fun p w => Iff.rfl

theorem effectiveFormGt_7 (T : BallEtaleSizedIteratesData) : ComputableEncodeBoundCondition fun (b : ℕ × ℕ × ℕ) u =>
    EffectiveFormImpl.MonicConditionCondition b.1 (fun i => u (2 * i + 1)) b.2.1 b.2.2 (fun i => u (2 * (i + 1))) (u 0) := by
  have h2 := submonoidEndLeMatrix T (addGt_118 T) (n := fun _ => 1) (Computable.const 1)
  have h1 := (T.term.below h2 (n := fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1)
    (Primrec.fst.comp Primrec.fst).to_comp).1
  have h0 := (T.term.below h1 (n := fun b : ℕ × ℕ × ℕ => b.1) Computable.fst).1
  have hf := termNotGt T (T.term.var (f := fun _ : ℕ × ℕ × ℕ => 1) (Computable.const 1)) (evalIdentityTermGt T)
  refine arithmeticEffectiveForm_12 (addIdentityGt T (T.term.and hf h0).1) fun b u => ?_
  simp only [yIdentity, mulIdentity_58, Nat.mul_zero, mulIdentityEq_2, iffTautoMulLeftCancel]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

theorem searchProcedureGtEffectiveForm (T : BallEtaleSizedIteratesData) : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ × ℕ × ℕ) z => ∃ x, EffectiveFormImpl.Proj a.1 a.2.1 x ∧
    EffectiveFormImpl.IntermediateFieldSubmoduleRangeData a.2.1 x ∧ EffectiveFormImpl.MonicConditionCondition a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0) := by
  have odd : Computable fun s : (List SearchProcedure × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
  have hP : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ × ℕ × ℕ) w => EffectiveFormImpl.Proj a.1 a.2.1 fun i => w (2 * i + 1) :=
    arithmeticEffectiveForm_19 T (searchProcedureGtEffectiveForm_2 T) (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => (a.1, a.2.1))
      (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)) odd fun _ _ => Iff.rfl
  have hL : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ × ℕ × ℕ) w => EffectiveFormImpl.IntermediateFieldSubmoduleRangeData a.2.1 fun i => w (2 * i + 1) :=
    arithmeticEffectiveForm_19 T (effectiveFormGt_5 T).1 (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => a.2.1)
      (Computable.fst.comp Computable.snd) odd fun _ _ => Iff.rfl
  have hN : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ × ℕ × ℕ) w =>
      EffectiveFormImpl.MonicConditionCondition a.2.1 (fun i => w (2 * i + 1)) a.2.2.1 a.2.2.2 (fun i => w (2 * (i + 1))) (w 0) :=
    arithmeticEffectiveForm_19 T (effectiveFormGt_7 T) (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => a.2)
      (v := fun s : (List SearchProcedure × ℕ × ℕ × ℕ) × ℕ => s.2) Computable.snd Computable.snd fun _ _ => Iff.rfl
  refine arithmeticEffectiveForm_12 (addIdentityGt T (T.parInProof_3.and hP (T.parInProof_3.and hL hN))) fun a z => ?_
  simp only [addIdentity_38, mulIdentity_58, mulIdentityEq_2]

end Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
