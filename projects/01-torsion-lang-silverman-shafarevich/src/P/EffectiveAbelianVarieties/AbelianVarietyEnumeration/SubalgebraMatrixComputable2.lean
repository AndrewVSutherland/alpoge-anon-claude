import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.SubalgebraMatrixComputable
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicNumbersCondition

namespace ExplicitAbelianVarieties.ComputableConditionCondition

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField

variable {α : Type} [Primcodable α] {g k m r s c q : α → ℕ}

theorem computablePredIdentity_2 {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x)
    (hc : Computable c) : ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • t :=
  (computablePredEqLift hg hr hr hx hx hc (const 1)).of_eq fun a =>
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - lift (g a) (r a) (x a), by rwa [one_smul, add_sub_cancel]⟩⟩

variable [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] {β δ : α → AlgebraicNumbers} {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers}
  (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] PrimeAlgebraicNumbersCondition_4 PrimeAlgebraicNumbersCondition_3

theorem addIdentity_1126 (hν : Computable ν) (hr : Computable r) (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∀ x y : toLexInProof (Fin (g a)) (r a), (∃ t, SpanBoundArithmeticActionCondition.up x = c a • t) → (∃ t, SpanBoundArithmeticActionCondition.up y = c a • t) →
      PrimeAlgebraicNumbersCondition_3 (δ a) (subInProof_8 (finFunctionFinEquivProdCongr (g a) (r a)) (ν a) x)
        (subInProof_8 (finFunctionFinEquivProdCongr (g a) (r a)) (ν a) '' {b' | ∃ t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up y + q a • t}) := by
  classical
  have n := computableGtRange_3 hg hr
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computableGt .fst
  have p := computablePredEqLift (hg.comp π) (hr.comp π) (hr.comp π) .snd (snd .fst) (const 1) (hq.comp π)
  have L := computableGt_12 (computableGtFilter_2 (n.comp .fst) p) (computableGtGetD (hν.comp π) .snd (const 0))
  have d := computablePredGt computablePredGt_9 (evalEqZero (hδ.comp π) (evalEqZero (computableGtGetD (hν.comp π) .snd (const 0)) (L.comp .fst)))
  refine (computablePredGt_7 (computablePredGt_7 (computablePredInProof (computablePredIdentity_2 (hg.comp π) (hr.comp π) .snd (hc.comp π)) (computablePredInProof
    (computablePredIdentity_2 (hg.comp π) (hr.comp π) (snd .fst) (hc.comp π)) d)) (n.comp .fst)) n).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← rangeIff_9 (finFunctionFinEquivProdCongr _ _), ← liftIdentity_7, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem computablePredGtClassesTable_5 (hW : Computable W) (hk : Computable k) (hm : Computable m) (hβ : Computable β)
    (hC : Computable C) (hV : Computable V) : ComputablePred fun a =>
      (classesTable (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AlgebraicNumbersDistIdentityTable ℚ⟮β a⟯ (δ a) := by
  have N := mul (const 16) hk
  have T := mul N (computableGt_10 hg hk)
  refine (computablePredGt_2 (computablePredGt_7 (computablePredInProof (computablePredEqZero (hg.comp .fst) (T.comp .fst) .snd)
    (addIdentity_1126 (hg.comp .fst) (hδ.comp .fst) (computableGtGetD (hW.comp .fst) .snd (const [])) (N.comp .fst)
      ((evalLePow N (const 9)).comp .fst) ((evalLePow N (const 3)).comp .fst))) (computableGtRange_3 hg T))
        (getDIdentity_3 hg hδ hk hm (evalLePow (mul (const 16) (computableGt_10 hg hk)) (const 3)) T hβ hC
          hV)).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← liftIdentity_7]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.distIdentity_20, h.fixed⟩⟩

end ComputableConditionCondition

open ComputableConditionCondition GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField

theorem subalgebraMatrixComputable (h : ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition → PrimcodableAlgebraicNumbersTableData) : PrimcodableAlgebraicNumbersCondition_3 := by
  intro _ c
  classical
  have : PrimcodableAlgebraicNumbersClass := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff
  have π : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := computableGt (snd .fst)
  have T := pow (mul (mul (const 16) (computableGt .snd)) (computableGt_10 π (computableGt .snd))) π
  have H := computableGtRange (add (snd (Computable.snd (α := (AlgebraicNumbers × AlgebraicNumbers) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computableGtFlatMap_2 (computableGt_19 H (computableGt_19 H H)) (computableGtSearchProcedure_2 π
    (computableGt .snd) (computableGt (snd .snd)) (snd (snd .snd)) (mul T T) (computableGtMul_3 π (computableGt .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedureImpl => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedureImpl =>
      (classesTable_2 x.1.2.1 x.2).IsAdmissibleImpl ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    computablePredGtClassesTable (h c) (computableGt (snd .fst)) (computableGt (computableGt .snd)) (snd (computableGt .snd)) (snd (computableGt .fst)) (computableGt (computableGt x))
      (computableGt (snd (computableGt x))) (computableGt (snd x)) (snd (snd (snd x))) (snd (snd (computableGt x))) (computableGt (snd (snd x)))
        (computableGt (computableGt (computableGt .fst)))
  have w : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedureImpl =>
      (classesTable_2 x.1.2.1 x.2).AlgebraicNumbersFixedClassesPadic ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    computablePredGtClassesTable_2 (computableGt (snd .fst)) (computableGtMul_2 (const 2) (snd (computableGt (computableGt .fst)))) (computableGt (computableGt .snd)) (snd (computableGt .snd))
      (computableGt (computableGt (computableGt .fst))) (computableGt (computableGt x)) (computableGt (snd x)) (snd (snd (computableGt x)))
  have u : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedureImpl =>
      (classesTable_2 x.1.2.1 x.2).AlgebraicNumbersDistIdentityTable ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    computablePredGtClassesTable_5 (computableGt (snd .fst)) (computableGtMul_2 (const 3) (snd (computableGt (computableGt .fst)))) (computableGt (snd (computableGt x)))
      (computableGt (computableGt .snd)) (snd (computableGt .snd)) (computableGt (computableGt (computableGt .fst))) (computableGt (computableGt x)) (computableGt (snd x))
  refine ⟨_, computableGt_12 (computableGtFilter_2 L (computablePredGt_2 (computablePredGt_2 (powerSeriesIff (const 9) (computableGt (computableGt .snd))) (computablePredGt_2 v (computablePredGt_2 w u)))
    (computablePredIdentity (computableGt_3 (computableGt (snd (snd x)))) (snd (computableGt .snd)))))
    (evalEqZero (computableGt (snd (snd x))) (computableGt_33 (computableGtMul_3 (computableGt (snd .fst))
      (computableGt (computableGt .snd))) (snd (computableGt .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c d v w u o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨d, v, w, u⟩, l⟩, rfl⟩
    exact ⟨_, _, _, d, v, w, u, coneInProof_13 l v⟩
  · obtain ⟨y, p, rfl⟩ := encIdentity v fun z q => (s H z).2 (o.2 z q)
    have l := (ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.flatMapIff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
      ⟨d, v, w, u⟩, l⟩, coneInProof_13 l v⟩

end ExplicitAbelianVarieties
