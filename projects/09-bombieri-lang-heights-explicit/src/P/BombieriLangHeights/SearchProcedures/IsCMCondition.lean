import P.BombieriLangHeights.SearchProcedures.IsAdmissibleCongr

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm Computable

namespace IntegralCondition_3

abbrev ArithmeticAbelianHeightsDualData : Type := ((ℕ × List SearchProcedure) × List ℕ × List SearchProcedure) × ℕ

abbrev SearchProcedureCarrier : Type := List SpacePtsConditionCondition × List (List SearchProcedure) × SearchProcedure

def IsAdmissibleCondition_2 (N : ℕ) (T : List ℕ) (Q : List SearchProcedure) (cs : List SpacePtsConditionCondition) (SubmoduleMemPtsCondition : List (List SearchProcedure)) (η : ℕ → ℂ) :
    Prop :=
  LamCountableCondition N T Q η ∧ (∀ L ∈ SubmoduleMemPtsCondition, ∃ U ∈ L, ¬ ev N U η = 0) ∧ ∀ c ∈ cs, ¬ c.IsAdmissibleImpl N T η

def IntegralConditionCondition_5 (N : ℕ) (E : List SearchProcedure) (T : List ℕ) (Q : List SearchProcedure) (SubmoduleMemPtsCondition : List (List SearchProcedure)) (x : ℕ → ℂ) : Prop :=
  ArithmeticSearchHeightsCondition E x ∧ LamCountableCondition N T Q x ∧ ∃ L ∈ SubmoduleMemPtsCondition, ∀ U ∈ L, ev N U x = 0

def IsCMCondition_2 (σ : List ℕ × SpacePtsConditionCondition → ℕ) (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) : Prop :=
  (∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2) ∧ size y.2.2.2 ≤ y.1.2 ∧
  ¬ y.2.2.2.val (comapEqValuation (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 ∧
  (∀ η, IsAdmissibleCondition_2 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η → ¬ FilterCondition y.1.1.2.1 η) ∧
  ∀ x, ¬ (IntegralConditionCondition_5 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x ∧ ¬ y.2.2.2.val (comapEqValuation y.1.1.2.1 x) = 0)


instance instPrimcodable_5 : Primcodable SpacePtsConditionCondition := inferInstance

instance instPrimcodable_2 : Primcodable SearchProcedureCarrier := inferInstance

instance instPrimcodable : Primcodable (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) := inferInstance

variable {α : Type} [Primcodable α]

lemma rangePrimrecGt (hT : PrimcodableComputableVarREPredData_2) {n : α → ℕ} {U : α → SearchProcedure} (hn : Computable n) (hU : Computable U) :
    VarNatNegPairCases fun a x => ev (n a) (U a) x :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => comapEqValuation (List.range (n p.1)) (fun i => x i) p.2) hU
    (hT.pick (T := fun a => List.range (n a)) (ψ := fun (p : α × ℕ) x => x p.2)
      (Primrec.list_range.to_comp.comp hn) (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma hTVarGt (hT : PrimcodableComputableVarREPredData_2) {T : α → List ℕ} {U : α → SearchProcedure} (hT' : Computable T) (hU : Computable U) :
    VarNatNegPairCases fun a x => (U a).val (comapEqValuation (T a) x) :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => comapEqValuation (T p.1) (fun i => x i) p.2) hU
    (hT.pick (T := T) (ψ := fun (p : α × ℕ) x => x p.2) hT' (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma valueEqZero_1236 (hT : PrimcodableComputableVarREPredData_2) {φ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) :
    MvPolynomialIdealCondition_2 fun a x => φ a x = 0 := by
  simpa using hT.eq h (hT.int (f := fun _ : α => (0 : ℤ)) (const 0))

lemma pairGt_2 (hD : PrimcodableComputablePureREPredData) (hV : IsAdmissibleSearchProcedureCondition) :
    ComputableEncodeBoundCondition fun (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) η => LamCountableCondition y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 η :=
  hD.comp hV.2.1 (f := fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => ((y.1.1.1.1, y.1.1.2.1), y.1.1.2.2))
    (v := fun p : (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × ℕ => p.2)
    (((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp (fst.comp fst)))).pair
      (snd.comp (snd.comp (fst.comp fst)))) snd

lemma computableAllGt (hD : PrimcodableComputablePureREPredData) (hT : PrimcodableComputableVarREPredData_2) (hV : IsAdmissibleSearchProcedureCondition) :
    ComputableEncodeBoundCondition fun (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) η => IsAdmissibleCondition_2 y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η := by
  have hN : Computable fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hTT : Computable fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hU : ComputableEncodeBoundCondition fun (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) η => ∀ L ∈ y.2.2.1, ∃ U ∈ L, ¬ ev y.1.1.1.1 U η = 0 :=
    hD.all (l := fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.2.2.1) (hD.any (l := fun p : (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × List SearchProcedure => p.2)
      (valueEqZero_1236 hT (rangePrimrecGt hT (n := fun q : ((ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × List SearchProcedure) × SearchProcedure => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).2 snd) (fst.comp (snd.comp snd))
  have hc : ComputableEncodeBoundCondition fun (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) η => ∀ c ∈ y.2.1, ¬ c.IsAdmissibleImpl y.1.1.1.1 y.1.1.2.1 η :=
    hD.all (l := fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.2.1) (hD.comp hV.1.2
      (f := fun p : (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × SpacePtsConditionCondition => ((p.1.1.1.1.1, p.1.1.1.2.1), p.2))
      (v := fun p : ((ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × SpacePtsConditionCondition) × ℕ => p.2) (((hN.comp fst).pair (hTT.comp fst)).pair snd) snd)
      (fst.comp snd)
  exact hD.and (pairGt_2 hD hV) (hD.and hU hc)

lemma computableIffGt (hD : PrimcodableComputablePureREPredData) (hT : PrimcodableComputableVarREPredData_2) (hV : IsAdmissibleSearchProcedureCondition) :
    ComputableEncodeBoundCondition fun (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) x => IntegralConditionCondition_5 y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x := by
  have hN : Computable fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hS : ComputableEncodeBoundCondition fun (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) x => ArithmeticSearchHeightsCondition y.1.1.1.2 x :=
    ⟨fun y => y.1.1.1.2, snd.comp (fst.comp (fst.comp fst)), fun _ _ => Iff.rfl⟩
  have hU : ComputableEncodeBoundCondition fun (y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) x => ∃ L ∈ y.2.2.1, ∀ U ∈ L, ev y.1.1.1.1 U x = 0 :=
    hD.any (l := fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.2.2.1) (hD.all (l := fun p : (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × List SearchProcedure => p.2)
      (valueEqZero_1236 hT (rangePrimrecGt hT (n := fun q : ((ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × List SearchProcedure) × SearchProcedure => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).1 snd) (fst.comp (snd.comp snd))
  exact hD.and hS (hD.and (pairGt_2 hD hV) hU)

lemma rEPredGtIsCMCondition (hC : SearchProcedureMvPolynomialCondition) (carrierInProof_16 : PrimcodableComputableVarREPredData) (hD : PrimcodableComputablePureREPredData) (hT : PrimcodableComputableVarREPredData_2) (hE : PrimcodableREPredComputableData)
    (rEPred_3 : PrimcodableREPredCondition) (hV : IsAdmissibleSearchProcedureCondition) {σ : List ℕ × SpacePtsConditionCondition → ℕ} (hσ : Computable σ) :
    REPred fun z : ArithmeticAbelianHeightsDualData => ∃ w : SearchProcedureCarrier, IsCMCondition_2 σ (z, w) := by
  have hTT : Computable fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Computable fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.1.2 := snd.comp fst
  have hDrestrict : Computable fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.2.2.2 := snd.comp (snd.comp snd)
  obtain ⟨_, hle⟩ := Primrec.nat_le
  obtain ⟨_, hlt⟩ := Primrec.nat_lt
  have h1 : REPred fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => ∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2 :=
    hE.all (l := fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.2.1)
      (P := fun p : (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × SpacePtsConditionCondition => σ (p.1.1.1.2.1, p.2) ≤ p.1.1.2) (ComputablePred.to_re ⟨inferInstance,
      (hle.to_comp.comp ((hσ.comp ((hTT.comp fst).pair snd)).pair (hs.comp fst))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩) (fst.comp snd)
  have h2 : REPred fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => size y.2.2.2 ≤ y.1.2 :=
    ComputablePred.to_re (p := fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => size y.2.2.2 ≤ y.1.2) ⟨inferInstance, (hle.to_comp.comp ((carrierInProof_16.size.comp hDrestrict).pair hs)).of_eq
      fun _ => decide_eq_decide.2 Iff.rfl⟩
  have hREPred : SearchProcedureComputableCondition fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier =>
      y.2.2.2.val (comapEqValuation (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    have hlt' : ComputablePred fun p : (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × ℕ => p.2 < p.1.1.1.2.1.length :=
      ⟨inferInstance, (hlt.to_comp.comp (snd.pair (list_length.comp (hTT.comp fst)))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩
    obtain ⟨c, hc, hcvImpl⟩ := carrierInProof_16.subst (p := fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier => y.2.2.2.val X) ⟨fun y => y.2.2.2, hDrestrict, fun _ => rfl⟩
      (carrierInProof_16.ite hlt' (carrierInProof_16.var (f := fun p : (ArithmeticAbelianHeightsDualData × SearchProcedureCarrier) × ℕ => p.2) snd) (carrierInProof_16.int (f := fun _ => (0 : ℤ)) (const 0)))
    refine ⟨c, hc, fun y => (hcvImpl y).trans ?_⟩
    have key := (hC y.2.2.2 []).2.2.2.2.2.1 (MvPolynomial ℕ ℤ) (comapEqValuation (List.range y.1.1.2.1.length) X)
    dsimp only
    rw [key]
    congr 2
    funext i
    rw [rangeIdentity_15]
    simp
  have h3 : REPred fun y : ArithmeticAbelianHeightsDualData × SearchProcedureCarrier =>
      ¬ y.2.2.2.val (comapEqValuation (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
    ComputablePred.to_re (carrierInProof_16.isZero hREPred).not
  have h4 := (rEPred_3 _ _ (computableAllGt hD hT hV)).2 _ hTT
  have h5 := (rEPred_3 _ _ (hD.and (computableIffGt hD hT hV) (valueEqZero_1236 hT (hTVarGt hT hTT hDrestrict)).2)).1
  exact hE.ex (hE.and h1 (hE.and h2 (hE.and h3 (hE.and h4 h5))))

end IntegralCondition_3

end Arithmetic.SearchHeights
