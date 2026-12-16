import P.BombieriLangHeights.SearchProcedures.CardZModCondition

noncomputable section

namespace Arithmetic.SearchHeights

open V.SchemeSetting

namespace GetDCondition_4

theorem searchProcedureGt_3 (cl : PrimcodableComputableVarREPredData) (dl : PrimcodableComputablePureREPredData) (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) :
    MvPolynomialIdealCondition_2 fun (a : (ℕ × List ℕ) × List SearchProcedure) η => LamCountableCondition a.1.1 a.1.2 a.2 η := by
  have hPowEqPolynomial : Primrec fun p : ((ℕ × List ℕ) × List SearchProcedure) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List SearchProcedure) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd hPowEqPolynomial) (Primrec.list_length.comp hPowEqPolynomial)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List SearchProcedure) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := consToCompGt cl tendstoGtCoeff hQ (tendstoGtCoeff.var Computable.snd) (hTVarGt tendstoGtCoeff hPowEqPolynomial)
  exact notCongr (tendstoGtCoeff.below (tendstoGtCoeff.or (pureComputablePredGt dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem isAdmissibleGt (cl : PrimcodableComputableVarREPredData) (dl : PrimcodableComputablePureREPredData) (tendstoGtCoeff : PrimcodableComputableVarREPredData_2) :
    MvPolynomialIdealCondition_2 fun (a : CardZModCondition) η => a.2.IsAdmissibleImpl a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : CardZModCondition => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : MvPolynomialIdealCondition_2 fun (a : CardZModCondition) x => a.2.1.val (comapEqValuation a.1.2 x) ≠ 0 :=
    notCongr (tendstoGtCoeff.not (tendstoGtCoeff.eq (primrecToCompGt tendstoGtCoeff) (tendstoGtCoeff.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : MvPolynomialIdealCondition_2 fun (a : CardZModCondition) x => a.2.coordImpl a.1.1 a.1.2 x 0 = 1 :=
    notCongr (tendstoGtCoeff.eq (toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) (Primrec.id.pair (Primrec.const 0)))
      (tendstoGtCoeff.int (Computable.const 1))) fun _ _ => by simp
  have c3Impl : MvPolynomialIdealCondition_2 fun (a : CardZModCondition) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    pureComputablePredGt dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have ofNatCond : MvPolynomialIdealCondition_2 fun (a : CardZModCondition) x => ∀ j < a.2.2.1.length, a.2.coordImpl a.1.1 a.1.2 x j ≠ 0 ∧
      CharZeroValuationSubringCondition_2 (a.2.2.2.1.getD j []) (a.2.coordImpl a.1.1 a.1.2 x j) (comapEqValuation a.1.2 x) := by
    have r1 : MvPolynomialIdealCondition_2 fun (p : CardZModCondition × ℕ) x => p.1.2.coordImpl p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      notCongr (tendstoGtCoeff.not (tendstoGtCoeff.eq (coordGt_6 tendstoGtCoeff) (tendstoGtCoeff.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : CardZModCondition × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : MvPolynomialIdealCondition_2 fun (p : CardZModCondition × ℕ) x =>
        CharZeroValuationSubringCondition_2 (p.1.2.2.2.1.getD p.2 []) (p.1.2.coordImpl p.1.1.1 p.1.1.2 x p.2) (comapEqValuation p.1.1.2 x) :=
      consToCompGt cl tendstoGtCoeff hQ (coordGt_6 tendstoGtCoeff)
        (toCompComputableGt tendstoGtCoeff (primrecGtGt tendstoGtCoeff) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (tendstoGtCoeff.below (tendstoGtCoeff.and r1 r2) hlen.to_comp).1
  have ofNatCond_2 : MvPolynomialIdealCondition_2 fun (a : CardZModCondition) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.coordImpl a.1.1 a.1.2 x j := by
    have s : MvPolynomialIdealCondition_2 fun (q : (CardZModCondition × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.coordImpl q.1.1.1.1 q.1.1.1.2 x q.2 :=
      tendstoGtCoeff.eq (tendstoGtCoeff.var (Primrec.snd.comp Primrec.fst).to_comp)
        (toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : MvPolynomialIdealCondition_2 fun (p : CardZModCondition × ℕ) x => x p.2 = 0 :=
      notCongr (tendstoGtCoeff.eq (tendstoGtCoeff.var Computable.snd) (tendstoGtCoeff.int (Computable.const 0))) fun _ _ => by simp
    exact (tendstoGtCoeff.below (tendstoGtCoeff.or z (tendstoGtCoeff.below s (hlen.comp Primrec.fst).to_comp).2) primrecGt_6.to_comp).1
  have dvdRflAlg : MvPolynomialIdealCondition_2 fun (a : CardZModCondition) x => ∀ l < a.1.2.length, CharZeroValuationSubringCondition_2 (a.2.2.2.2.2.2.1.getD l [])
      (comapEqValuation a.1.2 x l) (comapEqValuation (List.range a.1.2.length) fun i =>
        a.2.natDegreeIdentity a.1.1 a.1.2 x (i + 1) / a.2.natDegreeIdentity a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : CardZModCondition × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : VarNatNegPairCases fun (q : (CardZModCondition × ℕ) × ℕ) x =>
        q.1.1.2.natDegreeIdentity q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.natDegreeIdentity q.1.1.1.1 q.1.1.1.2 x 0 :=
      tendstoGtCoeff.div (toCompComputableGt tendstoGtCoeff (coordCoordGtGt tendstoGtCoeff) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (toCompComputableGt tendstoGtCoeff (coordCoordGtGt tendstoGtCoeff) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := tendstoGtCoeff.pick (T := fun p : CardZModCondition × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (primrecGt_12.comp Primrec.fst))).to_comp hψ
    exact (tendstoGtCoeff.below (consToCompGt cl tendstoGtCoeff hQ (primrecGtGt tendstoGtCoeff) hpk)
      (Primrec.list_length.comp primrecGt_12).to_comp).1
  have hexpImpl : Primrec fun ν : (CardZModCondition × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (CardZModCondition × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp hexpImpl (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : VarNatNegPairCases fun (ν : (CardZModCondition × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    evalIdentity_37 (evalIdentityTermGt_2 tendstoGtCoeff (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((CardZModCondition × ℕ) × ℕ) × (SearchProcedure × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((CardZModCondition × ℕ) × ℕ) × (SearchProcedure × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hvalImpl := tendstoGtCoeff.val (Primrec.fst.comp (Primrec.snd (α := (CardZModCondition × ℕ) × ℕ) (β := SearchProcedure × List (List ℕ)))).to_comp
    (tendstoGtCoeff.div (toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) (ha.pair Primrec.snd)) (toCompComputableGt tendstoGtCoeff (coordGt_6 tendstoGtCoeff) (ha.pair hb)))
  have hrange : Primrec fun w : ((CardZModCondition × ℕ) × ℕ) × (SearchProcedure × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have hprodImpl := tendstoGtCoeff.prod (toCompComputableGt tendstoGtCoeff (primrecGetDGt cl tendstoGtCoeff) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := tendstoGtCoeff.sum (tendstoGtCoeff.mul hvalImpl hprodImpl) (Primrec.snd.comp he).to_comp
  have dvdRflMk := (tendstoGtCoeff.below (tendstoGtCoeff.below (tendstoGtCoeff.eq (tendstoGtCoeff.mul hL (toCompComputableGt tendstoGtCoeff (coordCoordGtGt tendstoGtCoeff) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp primrecGt_12)).to_comp).1
  exact notCongr (tendstoGtCoeff.and c1 (tendstoGtCoeff.and c2 (tendstoGtCoeff.and c3Impl (tendstoGtCoeff.and ofNatCond (tendstoGtCoeff.and ofNatCond_2 (tendstoGtCoeff.and dvdRflAlg dvdRflMk))))))
    fun _ _ => Iff.rfl

end GetDCondition_4

theorem getDCondition_2 : GetDCondition_4 := fun cl dl tendstoGtCoeff =>
  ⟨GetDCondition_4.isAdmissibleGt cl dl tendstoGtCoeff, GetDCondition_4.searchProcedureGt_3 cl dl tendstoGtCoeff⟩

end Arithmetic.SearchHeights
