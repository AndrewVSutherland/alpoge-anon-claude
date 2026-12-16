import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.SearchProcedure
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

def EffectiveFormMonicConditionCondition_2 (r m n N i j l : ℕ) (x : ℕ → ℂ) (f : ℂ) : Prop :=
  x (2 * i) * logGtRec 1 x j = 0 ∨ EffectiveFormImpl.MonicCondition N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * logGtRec 1 x j ^ n))
    fun u => if u % 2 = 0 then EffectiveFormImpl.aevalEqRange r x u / x (2 * i) else logGtRec 1 (EffectiveFormImpl.aevalEqRange r x) (u / 2) / logGtRec 1 x j

theorem linearIndependentIff_3 (r : ℕ) (x : ℕ → ℂ) (m n N : ℕ) :
    EffectiveFormImpl.ElimInrCondition_2 r x m n N ↔ ∃ f, f ≠ 0 ∧ ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, EffectiveFormMonicConditionCondition_2 r m n N i j l x f := Iff.rfl

abbrev ArithmeticEffectiveFormCarrier : Type := (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem mulGt_111 (T : BallEtaleSizedIteratesData) : MvPolynomialIdealCondition_2 fun (p : ArithmeticEffectiveFormCarrier) w =>
    EffectiveFormMonicConditionCondition_2 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * k)) (w 1) := by
  have pa : Primrec fun p : ArithmeticEffectiveFormCarrier => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : ArithmeticEffectiveFormCarrier => p.1.1.1.1 := Primrec.fst.comp pa
  have pm : Primrec fun p : ArithmeticEffectiveFormCarrier => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have existsIsUnitFactorial_2 : Primrec fun p : ArithmeticEffectiveFormCarrier => p.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have filterIdentity : Primrec fun p : ArithmeticEffectiveFormCarrier => p.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have pi : Primrec fun p : ArithmeticEffectiveFormCarrier => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec fun p : ArithmeticEffectiveFormCarrier => p.1.2 := Primrec.snd.comp Primrec.fst
  have pl : Primrec fun p : ArithmeticEffectiveFormCarrier => p.2 := Primrec.snd
  have two : Primrec fun s : ℕ × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have elimInProof_64 : Primrec fun s : (ArithmeticEffectiveFormCarrier × ℕ) × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hxi : VarNatNegPairCases fun (p : ArithmeticEffectiveFormCarrier) w => w (2 * (2 * p.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hxl : VarNatNegPairCases fun (p : ArithmeticEffectiveFormCarrier) w => w (2 * (2 * p.2 + 1)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hf : VarNatNegPairCases fun (_ : ArithmeticEffectiveFormCarrier) w => w 1 := T.term.var (Computable.const 1)
  have hcj : VarNatNegPairCases fun (p : ArithmeticEffectiveFormCarrier) w => logGtRec 1 (fun k => w (2 * k)) p.1.2 :=
    T.term.comp (evalIdentityTermGt_3 T) (f := fun p : ArithmeticEffectiveFormCarrier => p.1.2) (v := fun s : ArithmeticEffectiveFormCarrier × ℕ => 2 * s.2) pj.to_comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
  have hy : VarNatNegPairCases fun (p : ArithmeticEffectiveFormCarrier) w => w 1 * w (2 * (2 * p.2 + 1)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1 + 1) /
      (w (2 * (2 * p.1.1.2)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1) * logGtRec 1 (fun k => w (2 * k)) p.1.2 ^ p.1.1.1.2.2.1) :=
    T.term.div (T.term.mul hf (T.term.pow hxl (Primrec.succ.comp (Primrec.nat_mul.comp pm existsIsUnitFactorial_2)).to_comp))
      (T.term.mul (T.term.pow hxi (Primrec.nat_mul.comp pm existsIsUnitFactorial_2).to_comp) (T.term.pow hcj existsIsUnitFactorial_2.to_comp))
  have hCutEqMin : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier × ℕ) w => EffectiveFormImpl.aevalEqRange q.1.1.1.1.1 (fun k => w (2 * k)) q.2 :=
    T.term.comp (effectiveFormGt T) (f := fun q : ArithmeticEffectiveFormCarrier × ℕ => (q.1.1.1.1.1, q.2)) (v := fun s : (ArithmeticEffectiveFormCarrier × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp elimInProof_64.to_comp
  have hcc : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier × ℕ) w => logGtRec 1 (EffectiveFormImpl.aevalEqRange q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) :=
    T.term.comp (effectiveFormGt_4 T) (f := fun q : ArithmeticEffectiveFormCarrier × ℕ => (q.1.1.1.1.1, q.2 / 2))
      (v := fun s : (ArithmeticEffectiveFormCarrier × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))).to_comp elimInProof_64.to_comp
  have hAlgebraicIndependentIdentity_9 : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier × ℕ) w => w (2 * (2 * q.1.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (pi.comp Primrec.fst))).to_comp
  have hMulIdentity_221 : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier × ℕ) w => logGtRec 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.comp (evalIdentityTermGt_3 T) (f := fun q : ArithmeticEffectiveFormCarrier × ℕ => q.1.1.2) (v := fun s : (ArithmeticEffectiveFormCarrier × ℕ) × ℕ => 2 * s.2)
      (pj.comp Primrec.fst).to_comp elimInProof_64.to_comp
  have hz : VarNatNegPairCases fun (q : ArithmeticEffectiveFormCarrier × ℕ) w => if q.2 % 2 = 0 then EffectiveFormImpl.aevalEqRange q.1.1.1.1.1 (fun k => w (2 * k)) q.2 /
      w (2 * (2 * q.1.1.1.2)) else logGtRec 1 (EffectiveFormImpl.aevalEqRange q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) /
        logGtRec 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.ite (b := fun q : ArithmeticEffectiveFormCarrier × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      (T.term.div hCutEqMin hAlgebraicIndependentIdentity_9) (T.term.div hcc hMulIdentity_221)
  have h0 := valueEqZero_353 T (T.term.mul hxi hcj)
  have hc := effectiveFormGt_2 T (N := fun p : ArithmeticEffectiveFormCarrier => p.1.1.1.2.2.2) filterIdentity.to_comp hy hz
  exact addIdentityHgEq (T.term.or h0 hc) fun p w => Iff.rfl

theorem effectiveFormGt_6 (T : BallEtaleSizedIteratesData) : ComputableEncodeBoundCondition fun (a : ℕ × ℕ × ℕ × ℕ) x => EffectiveFormImpl.ElimInrCondition_2 a.1 x a.2.1 a.2.2.1 a.2.2.2 := by
  have h2 := (T.term.below (mulGt_111 T) (n := fun q : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp).1
  have h1 := submonoidEndLeMatrix T h2 (n := fun s : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 * s.1.1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)).to_comp
  have h0 := (T.term.below h1 (n := fun a : ℕ × ℕ × ℕ × ℕ => a.1) Computable.fst).1
  have hf := termNotGt T (T.term.var (f := fun _ : ℕ × ℕ × ℕ × ℕ => 1) (Computable.const 1)) (evalIdentityTermGt T)
  refine arithmeticEffectiveForm_12 (addIdentityGt T (T.term.and hf h0).1) fun a x => ?_
  simp only [yIdentity, mulIdentity_58, linearIndependentIff_3]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

end Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
