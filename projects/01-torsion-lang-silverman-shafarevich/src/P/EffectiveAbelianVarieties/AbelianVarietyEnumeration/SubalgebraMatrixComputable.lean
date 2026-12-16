import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.ComputablePredGt2
import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.SearchProcedure

namespace ExplicitAbelianVarieties.ComputableConditionCondition

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField

variable {α : Type} [Primcodable α] [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] {g k m r s : α → ℕ} {β δ : α → AlgebraicNumbers}
  {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers} (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] PrimeAlgebraicNumbersCondition_4 PrimeAlgebraicNumbersCondition_3

theorem computablePredGtAdd (hν : Computable ν) : ComputablePred fun a => ∀ x y : toLexInProof (Fin (g a)) 8,
    PrimeAlgebraicNumbersCondition_3 (δ a) (subInProof_8 (finFunctionFinEquivProdCongr (g a) 8) (ν a) x)
      (subInProof_8 (finFunctionFinEquivProdCongr (g a) 8) (ν a) '' {b' | ∃ t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up y + 2 • t}) := by
  classical
  have c := computableGtRange_3 hg (const 8)
  have p := computablePredEqLift (hg.comp (computableGt (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computableGt_12 (computableGtFilter_2 (c.comp .fst) p) (computableGtGetD (hν.comp (computableGt .fst)) .snd (const 0))
  have q := computablePredGt computablePredGt_9
    (evalEqZero (hδ.comp (computableGt .fst)) (evalEqZero (computableGtGetD (hν.comp (computableGt .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computablePredGt_7 (computablePredGt_7 q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← rangeIff_9 (finFunctionFinEquivProdCongr _ _), ← liftIdentity_7, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem getDIdentity_3 (hk : Computable k) (hm : Computable m) (hr : Computable r) (hs : Computable s)
    (hβ : Computable β) (hC : Computable C) (hV : Computable V) :
    ComputablePred fun a => ∀ l z, (finFunctionFinEquivProdCongr (g a) (k a) z : ℕ) ∈ C a →
      ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), SpanBoundArithmeticActionCondition.up l = r a • (SpanBoundArithmeticActionCondition.up z + k a • t) →
        ∀ i j : Fin (m a), PrimeAlgebraicNumbersCondition_4 ℚ⟮β a⟯ (δ a)
          (subInProof_8 (finFunctionFinEquivProdCongr (g a) (s a)) ((V a).getD i []) l / subInProof_8 (finFunctionFinEquivProdCongr (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computableGt .fst
  have e : Computable fun x : ((α × ℕ) × ℕ) × ℕ =>
      ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0 :=
    computableGt_102 (computableGtGetD (computableGtGetD (hV.comp (computableGt (computableGt .fst))) (snd .fst) (const [])) (snd (computableGt .fst)) (const 0))
      (computableGtGetD (computableGtGetD (hV.comp (computableGt (computableGt .fst))) .snd (const [])) (snd (computableGt .fst)) (const 0))
  have u := computablePredGt (computablePredGt_13 ⟨PrimcodableAlgebraicNumbersClass.add, PrimcodableAlgebraicNumbersClass.mul⟩)
    (evalEqZero (hβ.comp (computableGt (computableGt .fst))) (evalEqZero (hδ.comp (computableGt (computableGt .fst))) e))
  have q := computablePredGt_7 (computablePredGt_7 u (computableGtRange (hm.comp π))) (computableGtRange (hm.comp .fst))
  refine (computablePredGt_7 (computablePredGt_7 (computablePredInProof (evalMembership .snd (hC.comp π)) (computablePredInProof
    (computablePredEqLift (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (computablePredGt q .fst))) ((computableGtRange_3 hg hk).comp .fst)) (computableGtRange_3 hg hs)).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← rangeIff_5 (Equiv.refl (Fin (m a))), ← liftIdentity_7,
    subInProof_8, Equiv.refl_apply, forall_exists_index]

theorem computablePredGtClassesTable_2 (hk : Computable k) (hm : Computable m) (hβ : Computable β) (hC : Computable C)
    (hV : Computable V) (hν : Computable ν) : ComputablePred fun a =>
      (classesTable (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AlgebraicNumbersFixedClassesPadic ℚ⟮β a⟯ (δ a) :=
  (computablePredGt_2 (computablePredGtAdd hg hδ hν) (getDIdentity_3 hg hδ hk hm
    (mul (const 4) (computableGt_10 hg hk)) (mul (mul (const 16) hk) (computableGt_10 hg hk)) hβ hC hV)).of_eq
      fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.distIdentity_20, h.fixed⟩⟩

end ComputableConditionCondition

open ComputableConditionCondition GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField

theorem subalgebraMatrixComputable_4 (h : ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition → PrimcodableAlgebraicNumbersTableData) : PrimcodableAlgebraicNumbersCondition_4 := by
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
      (classesTable_2 x.1.2.1 x.2).AlgebraicNumbersFixedClassesPadic ℚ⟮x.1.1.1.1⟯ x.1.1.1.2 :=
    computablePredGtClassesTable_2 (computableGt (snd .fst)) (snd (computableGt (computableGt .fst))) (computableGt (computableGt .snd)) (snd (computableGt .snd))
      (computableGt (computableGt (computableGt .fst))) (computableGt (computableGt x)) (computableGt (snd x)) (snd (snd (computableGt x)))
  refine ⟨_, computableGt_12 (computableGtFilter_2 L (computablePredGt_2 (computablePredGt_2 v w) (computablePredIdentity (computableGt_3 (computableGt (snd (snd x)))) (snd (computableGt .snd)))))
    (evalEqZero (computableGt (snd (snd x))) (computableGt_33 (computableGtMul_3 (computableGt (snd .fst))
      (computableGt (computableGt .snd))) (snd (computableGt .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v w o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨v, w⟩, l⟩, rfl⟩
    exact ⟨_, _, _, v, w, coneInProof_13 l v⟩
  · obtain ⟨y, p, rfl⟩ := encIdentity v fun z q => (s H z).2 (o.2 z q)
    have l := (ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.flatMapIff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, ⟨v, w⟩, l⟩,
      coneInProof_13 l v⟩

end ExplicitAbelianVarieties
