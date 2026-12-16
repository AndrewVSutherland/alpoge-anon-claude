import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ArithmeticEffectiveFormCarrier
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

abbrev SearchProcedureCarrier_5 : Type := (List SearchProcedure × ℕ × ℕ × ℕ) × SearchProcedure

theorem effectiveFormGt_3 (T : BallEtaleSizedIteratesData) (C : EffectiveFormImpl.NumberFieldMvPolynomialCondition_6) :
    ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ × ℕ × ℕ) (_ : ℕ → ℂ) => EffectiveFormImpl.SearchProcedureEncodeCondition_2 a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hc : VarNatNegPairCases fun (q : SearchProcedureCarrier_5 × ℕ) w => logGtRec (w 1) (fun i => w (2 * i)) q.2 :=
    T.term.cons (φ := fun (_ : SearchProcedureCarrier_5) w => w 1) (ψ := fun (q : SearchProcedureCarrier_5 × ℕ) w => w (2 * q.2))
      (T.term.var (Computable.const 1)) (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp)
  have hvalImpl : VarNatNegPairCases fun (b : SearchProcedureCarrier_5) w => b.2.val (logGtRec (w 1) fun i => w (2 * i)) :=
    T.term.val (c := fun b : SearchProcedureCarrier_5 => b.2) Computable.snd hc
  have S1 : MvPolynomialIdealCondition_2 fun (b : SearchProcedureCarrier_5) w => b.2.val (logGtRec (w 1) fun i => w (2 * i)) ≠ 0 :=
    termNotGt T hvalImpl (evalIdentityTermGt T)
  have hvImpl : Primrec fun s : SearchProcedureCarrier_5 × ℕ => if s.2 = 0 then 1 else 2 * (s.2 - 1) :=
    Primrec.ite (primrecPredEqZero.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hNF : ComputableEncodeBoundCondition fun (b : SearchProcedureCarrier_5) w => ∃ x, EffectiveFormImpl.Proj b.1.1 b.1.2.1 x ∧ EffectiveFormImpl.IntermediateFieldSubmoduleRangeData b.1.2.1 x ∧
      EffectiveFormImpl.MonicConditionCondition b.1.2.1 x b.1.2.2.1 b.1.2.2.2 (fun i => logGtRec (w 1) (fun i => w (2 * i)) (i + 1))
        (logGtRec (w 1) (fun i => w (2 * i)) 0) :=
    arithmeticEffectiveForm_19 T (searchProcedureGtEffectiveForm T) (f := fun b : SearchProcedureCarrier_5 => b.1) Computable.fst hvImpl.to_comp fun b w => by simp
  have S2Impl := C SearchProcedureCarrier_5 _ hNF
  have E1Impl : ComputableEncodeBoundCondition fun (b : SearchProcedureCarrier_5) γ => ∃ τ, b.2.val (logGtRec τ γ) ≠ 0 :=
    arithmeticEffectiveForm_12 (addIdentityGt T S1.1) fun b γ => by
      simp only [yIdentity, mulIdentity_58]
      exact iffArithmeticEffectiveForm
  have E2 : ComputableEncodeBoundCondition fun (b : SearchProcedureCarrier_5) γ => ¬∃ τ, b.2.val (logGtRec τ γ) ≠ 0 ∧ ¬∃ x, EffectiveFormImpl.Proj b.1.1 b.1.2.1 x ∧
      EffectiveFormImpl.IntermediateFieldSubmoduleRangeData b.1.2.1 x ∧ EffectiveFormImpl.MonicConditionCondition b.1.2.1 x b.1.2.2.1 b.1.2.2.2 γ τ :=
    C SearchProcedureCarrier_5 _ (arithmeticEffectiveForm_12 (addIdentityGt T (T.parInProof_3.and S1.1 S2Impl)) fun b γ => by
      simp only [yIdentity, mulIdentity_58]
      exact iffArithmeticEffectiveForm)
  have hHcountIdentity := T.parInProof_3.any (l := fun a : List SearchProcedure × ℕ × ℕ × ℕ => searchProcedure_3 a.2.2.2) (T.parInProof_3.and E1Impl E2)
    (computableSearchProcedure.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hodd := arithmeticEffectiveForm_19 T hHcountIdentity (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => a)
    (v := fun s : (List SearchProcedure × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1) Computable.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
    (S := fun a w => ∃ p ∈ searchProcedure_3 a.2.2.2, (∃ τ, p.val (logGtRec τ fun i => w (2 * i + 1)) ≠ 0) ∧
      ¬∃ τ, p.val (logGtRec τ fun i => w (2 * i + 1)) ≠ 0 ∧ ¬∃ x, EffectiveFormImpl.Proj a.1 a.2.1 x ∧ EffectiveFormImpl.IntermediateFieldSubmoduleRangeData a.2.1 x ∧
        EffectiveFormImpl.MonicConditionCondition a.2.1 x a.2.2.1 a.2.2.2 (fun i => w (2 * i + 1)) τ) fun _ _ => Iff.rfl
  refine arithmeticEffectiveForm_12 (addIdentityGt T hodd) fun a _ => ?_
  simp only [addIdentity_38]
  constructor
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, searchProcedureIffEncode.2 hp, h1, ?_⟩
    rintro ⟨τ, hτ, hn⟩
    exact hn (h2 τ hτ)
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, searchProcedureIffEncode.1 hp, h1, fun τ hτ => ?_⟩
    by_contra hn
    exact h2 ⟨τ, hτ, hn⟩

end Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
