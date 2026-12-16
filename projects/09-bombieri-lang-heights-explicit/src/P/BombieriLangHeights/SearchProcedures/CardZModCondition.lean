import P.BombieriLangHeights.SearchProcedures.ConsToCompGt

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition_4

open V.SchemeSetting

abbrev CardZModCondition : Type := (ℕ × List ℕ) × SpacePtsConditionCondition

theorem primrecGt_6 : Primrec fun a : CardZModCondition => a.1.1 := Primrec.fst.comp Primrec.fst

theorem primrecGt_12 : Primrec fun a : CardZModCondition => a.1.2 := Primrec.snd.comp Primrec.fst

theorem primrecGtGt (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) : VarNatNegPairCases fun (p : CardZModCondition × ℕ) x => comapEqValuation p.1.1.2 x p.2 :=
  hTVarGt tendstoGtCoeff primrecGt_12

theorem primrecToCompGt (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) : VarNatNegPairCases fun (a : CardZModCondition) x => a.2.1.val (comapEqValuation a.1.2 x) :=
  tendstoGtCoeff.val (Primrec.fst.comp Primrec.snd).to_comp (primrecGtGt tendstoGtCoeff)

theorem coordGt_6 (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) : VarNatNegPairCases fun (p : CardZModCondition × ℕ) x => p.1.2.coordImpl p.1.1.1 p.1.1.2 x p.2 := by
  have h1 : VarNatNegPairCases fun (p : CardZModCondition × ℕ) (x : ℕ → ℂ) => 1 / p.1.2.1.val (comapEqValuation p.1.1.2 x) :=
    evalIdentity_37 (tendstoGtCoeff.div (tendstoGtCoeff.int (Computable.const 1)) (toCompComputableGt tendstoGtCoeff (primrecToCompGt tendstoGtCoeff) Primrec.fst)) fun _ _ => by simp
  have h2 : VarNatNegPairCases fun (p : (CardZModCondition × ℕ) × ℕ) x => comapEqValuation (List.range p.1.1.1.1) x p.2 :=
    hTVarGt tendstoGtCoeff (Primrec.list_range.comp (primrecGt_6.comp Primrec.fst))
  have hc : Primrec fun p : CardZModCondition × ℕ => p.1.2.2.1.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact evalIdentity_37 (tendstoGtCoeff.val hc.to_comp (tendstoGtCoeff.cons h1 h2)) fun _ _ => rfl

theorem valuationIdentityGt_7 (cl : PrimcodableComputableVarREPredData) (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) : VarNatNegPairCases fun (p : CardZModCondition × ℕ × ℕ) x => p.1.2.valuationIdentity_5 p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hvImpl : VarNatNegPairCases fun (q : (CardZModCondition × ℕ × ℕ) × ℕ) x =>
      logGtRec (q.1.1.2.coordImpl q.1.1.1.1 q.1.1.1.2 x q.1.2.2) (fun i => comapEqValuation q.1.1.1.2 x i) q.2 :=
    tendstoGtCoeff.cons (toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (toCompComputableGt tendstoGtCoeff (primrecGtGt tendstoGtCoeff) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have he : Primrec fun p : CardZModCondition × ℕ × ℕ => p.1.2.2.2.1.getD p.2.2 [] :=
    (Primrec.list_getD []).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have d1 := cl.deriv.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp he.to_comp
  have d0 := cl.deriv.comp (Computable.const 0) he.to_comp
  exact evalIdentity_37 (tendstoGtCoeff.sub (tendstoGtCoeff.int (Computable.const 0)) (tendstoGtCoeff.div (tendstoGtCoeff.val d1 hvImpl) (tendstoGtCoeff.val d0 hvImpl)))
    fun _ _ => by rw [Int.cast_zero]; rfl

theorem coordCoordGtGt (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) : VarNatNegPairCases fun (p : CardZModCondition × ℕ) x => p.1.2.natDegreeIdentity p.1.1.1 p.1.1.2 x p.2 := by
  have hj : VarNatNegPairCases fun (q : (CardZModCondition × ℕ) × ℕ) x => q.1.1.2.coordImpl q.1.1.1.1 q.1.1.1.2 x q.2 :=
    toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hf : Primrec fun p : CardZModCondition × ℕ => p.1.2.2.2.2.2.1.getD p.2 ([], []) :=
    (Primrec.list_getD ([], [])).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd
  exact evalIdentity_37 (tendstoGtCoeff.div (tendstoGtCoeff.val (Primrec.fst.comp hf).to_comp hj) (tendstoGtCoeff.val (Primrec.snd.comp hf).to_comp hj))
    fun _ _ => rfl

theorem primrecGetDGt (cl : PrimcodableComputableVarREPredData) (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) : VarNatNegPairCases fun (p : CardZModCondition × ℕ × List ℕ) x => p.1.2.adjugateEqPerm p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hI : Primrec fun e : (CardZModCondition × ℕ × List ℕ) × ℕ × ℕ => e.1.2.2.getD e.2.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun e : (CardZModCondition × ℕ × List ℕ) × ℕ × ℕ => e.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun e : (CardZModCondition × ℕ × List ℕ) × ℕ × ℕ => e.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec fun e : (CardZModCondition × ℕ × List ℕ) × ℕ × ℕ => e.2.2 := Primrec.snd.comp Primrec.snd
  have frameInProof_97 := toCompComputableGt tendstoGtCoeff (valuationIdentityGt_7 cl tendstoGtCoeff) (ha.pair (hl.pair hI))
  have sBImpl := toCompComputableGt tendstoGtCoeff (valuationIdentityGt_7 cl tendstoGtCoeff) (ha.pair (hl.pair hb))
  have spanBoundSubmodule := toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) (ha.pair hI)
  have cBImpl := toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) (ha.pair hb)
  have hNormLeX := tendstoGtCoeff.div (tendstoGtCoeff.sub (tendstoGtCoeff.mul frameInProof_97 cBImpl) (tendstoGtCoeff.mul spanBoundSubmodule sBImpl)) (tendstoGtCoeff.pow cBImpl (Computable.const 2))
  exact evalIdentity_37 (tendstoGtCoeff.det (Primrec.list_length.comp (primrecGt_12.comp Primrec.fst)).to_comp hNormLeX) fun _ _ => rfl

end Arithmetic.SearchHeights.GetDCondition_4
