import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.MvPolynomialLeCard

namespace ExplicitAbelianVarieties

open ComputableConditionCondition GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField

variable [Primcodable AlgebraicNumbers]

attribute [local irreducible] SpacePtsConditionCondition.SmoothHypersurfacesSubmoduleChart in
theorem computablePredGtClassesTable_3 [PrimcodableAlgebraicNumbersClass] : ComputablePred fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ) × SearchProcedureImpl × SearchProcedureImpl =>
    (classesTable_2 x.1.2 x.2.1).SmoothHypersurfacesSubmoduleChart (classesTable_2 x.1.2 ((x.2.1.1.1, x.2.2.1.2), x.2.2.2)) ℚ⟮x.1.1.1⟯ x.1.1.2.1 x.1.1.2.2 :=
  have x : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ) × SearchProcedureImpl × SearchProcedureImpl => x.2.1 := computableGt .snd
  have y : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ) × SearchProcedureImpl × SearchProcedureImpl => x.2.2 := snd .snd
  (computablePredGtClassesTable_4 (C := fun x => x.2.1.2.1.1) (C' := fun x => x.2.2.2.1.1) (W := fun x => x.2.1.2.1.2.1)
    (W' := fun x => x.2.2.2.1.2.1) (F := fun x => x.2.1.2.2.2.2) (F' := fun x => x.2.2.2.2.2.2)
    (ν := fun x => x.2.1.2.1.2.2) (ν' := fun x => x.2.2.2.1.2.2) (snd .fst) (computableGt (computableGt x)) (snd (computableGt x)) (snd (computableGt y))
    (computableGt (snd (computableGt .fst))) (snd (snd (computableGt .fst))) (computableGt (computableGt .fst)) (computableGt (snd (snd x))) (computableGt (snd (snd y)))
    (computableGt (snd (snd (snd x)))) (computableGt (snd (snd (snd y))))).of_eq fun _ => Iff.rfl

structure AlgebraicNumbersSearchProcedureData (α δ ζ : AlgebraicNumbers) (n g k q R : ℕ) (x : SearchProcedureImpl) : Prop where
  exponent : x.1.1 = k
  length : x.2.2.2.1.length = x.1.2
  valid : (classesTable_2 g x).IsAdmissibleImpl ℚ⟮α⟯ n
  two : (classesTable_2 g x).AlgebraicNumbersFixedClassesPadic ℚ⟮α⟯ (2 * δ)
  three : (classesTable_2 g x).AlgebraicNumbersDistIdentityTable ℚ⟮α⟯ (3 * δ)
  valuationBound_2 : (classesTable_2 g x).AtTopMeasureCondition ζ q R

theorem injectiveNeZero_3 (c : ComputableAlgebraicNumbersCondition) (D : PrimcodableAlgebraicNumbersTableData) :
    ∃ L : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgebraicNumbers × ℕ × ℕ → List SearchProcedureImpl, Computable L ∧ ∀ α δ n g H k ζ q R,
      (∀ x ∈ L ((((α, δ), n), g, H), k, ζ, q, R), AlgebraicNumbersSearchProcedureData α δ ζ n g k q R x) ∧
      ∀ m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl ℚ⟮α⟯ n → c.AlgebraicNumbersFixedClassesPadic ℚ⟮α⟯ (2 * δ) → c.AlgebraicNumbersDistIdentityTable ℚ⟮α⟯ (3 * δ) → c.AtTopMeasureCondition ζ q R →
        c.MatrixDerivationCondition H → ∃ y, ((k, m), y) ∈ L ((((α, δ), n), g, H), k, ζ, q, R) ∧ classesTable_2 g ((k, m), y) = c := by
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
    computablePredGtClassesTable D (computableGt (snd .fst)) (computableGt (computableGt .snd)) (snd (computableGt .snd)) (snd (computableGt .fst)) (computableGt (computableGt x))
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
  have L' := computableGtFilter_2 L (computablePredGt_2 (computablePredGt_2 v (computablePredGt_2 w u)) (computablePredIdentity (computableGt_3 (computableGt (snd (snd x)))) (snd (computableGt .snd))))
  have y : Computable fun x : ((((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgebraicNumbers × ℕ × ℕ) × SearchProcedureImpl => x.1.2.2 := snd (snd .fst)
  have f : ComputablePred fun x : ((((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgebraicNumbers × ℕ × ℕ) × SearchProcedureImpl => x.2.1.1 ≠ 0 ∧
      (classesTable_2 x.1.1.2.1 x.2).AtTopMeasureCondition x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 :=
    computablePredNeClassesTable (computableGt (snd (computableGt .fst))) (computableGt (computableGt .snd)) (computableGt (snd y)) (snd (snd y)) (computableGt y)
      (computableGt (computableGt (snd .snd))) (computableGt (snd (computableGt (snd .snd))))
  refine ⟨_, computableGtFilter_2 (L'.comp .fst) (computablePredGt_2 f (computablePredIdentity (computableGt (computableGt .snd)) (computableGt (snd .fst)))),
    fun α δ n g H k ζ q R => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun y ⟨⟨_, ⟨v, w, u⟩, l⟩, f, e⟩ => ⟨e, l, v, w, u, f.2⟩, fun m c v w u f o => ?_⟩
  obtain ⟨y, p, rfl⟩ := encIdentity v fun z q => (s H z).2 (o.2 z q)
  have l := (ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.flatMapIff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
    (List.mem_product.1 p).2).2).2).1).1
  have := o.1
  exact ⟨_, ⟨⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
    ⟨v, w, u⟩, l⟩, ⟨v.ne_zero, f⟩, trivial⟩, rfl⟩

theorem existsAlgebraicNumbersComputable_2 (c : ComputableAlgebraicNumbersCondition) :
    ∃ Z : ℕ → AlgebraicNumbers, Computable Z ∧ ∀ N, N ≠ 0 → IsPrimitiveRoot (Z N) N := by
  have : PrimcodableAlgebraicNumbersClass := ⟨c.1, c.2⟩
  obtain ⟨Z, hZImpl, z⟩ := matrixIdentity_54 (r := fun (N : ℕ) (ζ : AlgebraicNumbers) => ζ ^ N = 1 ∧ ∀ l ∈ List.range N, 0 < l → ¬ ζ ^ l = 1)
    (computablePredGt_2 (computablePredIdentity (computableGtPow_6 .snd .fst) (const 1)) (computablePredGt_3 (r := fun (x : ℕ × AlgebraicNumbers) l => 0 < l → ¬ x.2 ^ l = 1)
      (computablePredInProof (prodIff (const 0) .snd) (computablePredIdentity (computableGtPow_6 (snd .fst) .snd) (const 1)).not) (computableGtRange .fst))) fun N => by
    rcases eq_or_ne N 0 with rfl | o
    · exact ⟨1, pow_zero _, by simp⟩
    have := NeZero.mk o
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers N
    exact ⟨ζ, h.pow_eq_one, fun l m p => h.pow_ne_one_of_pos_of_lt p.ne' (List.mem_range.1 m)⟩
  exact ⟨Z, hZImpl, fun N o => .mk_of_lt _ o.bot_lt (z N).1 fun l p m => (z N).2 l (List.mem_range.2 m) p⟩

end ExplicitAbelianVarieties
