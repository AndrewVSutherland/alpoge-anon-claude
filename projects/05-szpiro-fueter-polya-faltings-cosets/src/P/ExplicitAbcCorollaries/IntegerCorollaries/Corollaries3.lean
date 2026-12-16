module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement

theorem oneLeNaturalInequalityAt (primesCondition_5 : NaturalInequalityAtCondition_14) (habc : QualitativeNaturalAbc) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ NaturalInequalityAt ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right K 1, primesCondition_5 ε K (max K 1) (le_max_left K 1) hK⟩

theorem existsImp_6 (hunitInProof_6 : NaturalRadicalCondition) (impInProof_48 : NaturalInequalityAtCondition_23)
    (habc : QualitativeNaturalAbc) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, MaxGcdCondition ε K :=
  (habc ε hε).imp fun K hK => impInProof_48 hunitInProof_6 ε K hε hK

theorem existsMaxCondition_2 (hunitInProof_6 : NaturalRadicalCondition) (impInProof_48 : NaturalInequalityAtCondition_23)
    (impInProof_39 : MaxConditionCondition_5) (habc : QualitativeNaturalAbc) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, MaxCondition_33 ε K :=
  (existsImp_6 hunitInProof_6 impInProof_48 habc ε hε).imp fun K hK => impInProof_39 hunitInProof_6 ε K hε hK

theorem existsExistsImpImp (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (impInProof_48 : NaturalInequalityAtCondition_23) (hTriple : CorollariesCondition_161) (habc : QualitativeNaturalAbc) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, GcdNatAbsCondition ε K :=
  (existsImp_6 hunitInProof_6 impInProof_48 habc ε hε).imp fun K hK => hTriple hunitInProof_6 fullCondition_67 ε K hε hK

theorem corollariesInProof_335 (hunitInProof_6 : NaturalRadicalCondition) (impInProof_48 : NaturalInequalityAtCondition_23)
    (impInProof_39 : MaxConditionCondition_5) (rpowNonneg_3 : MaxConditionCondition_4) : QualitativeNaturalAbcCondition_12 := fun habc =>
  rpowNonneg_3 (existsMaxCondition_2 hunitInProof_6 impInProof_48 impInProof_39 habc)

theorem corollariesInProof_206 (hunitInProof_6 : NaturalRadicalCondition) (impInProof_48 : NaturalInequalityAtCondition_23)
    (impInProof_39 : MaxConditionCondition_5) (impInProof_40 : MaxConditionCondition_6) : QualitativeNaturalAbcCondition_26 := fun habc =>
  impInProof_40 (existsMaxCondition_2 hunitInProof_6 impInProof_48 impInProof_39 habc (1 / 11) (by norm_num))

theorem corollariesInProof_293 (hunitInProof_6 : NaturalRadicalCondition)
    (impInProof_48 : NaturalInequalityAtCondition_23) (impInProof_39 : MaxConditionCondition_5)
    (impInProof_36 : MaxConditionCondition_8) : QualitativeNaturalAbcCondition_23 := fun habc =>
  impInProof_36 (existsMaxCondition_2 hunitInProof_6 impInProof_48 impInProof_39 habc)

theorem hTriple_3 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (argumentInProof_4 : CorollariesCondition_74) (impInProof_48 : NaturalInequalityAtCondition_23) (hTriple : CorollariesCondition_161)
    (impInProof_33 : GcdConditionCondition_2) : QualitativeNaturalAbcGcdCondition_2 := fun habc =>
  impInProof_33 argumentInProof_4
    (existsExistsImpImp hunitInProof_6 fullCondition_67 impInProof_48 hTriple habc (1 / 83) (by norm_num))

theorem hTriple_4 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (argumentInProof_4 : CorollariesCondition_74) (impInProof_48 : NaturalInequalityAtCondition_23) (hTriple : CorollariesCondition_161)
    (impInProof_33 : GcdConditionCondition_2) (impInProof_52 : GcdConditionCondition_3) :
    QualitativeNaturalAbcGcdCondition_3 := fun habc =>
  impInProof_52 (hTriple_3 hunitInProof_6 fullCondition_67 argumentInProof_4 impInProof_48 hTriple impInProof_33 habc)

theorem hTriple_2 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (impInProof_48 : NaturalInequalityAtCondition_23) (hTriple : CorollariesCondition_161)
    (impInProof_41 : GcdConditionCondition_4) : QualitativeNaturalAbcGcdCondition := fun habc =>
  impInProof_41 (existsExistsImpImp hunitInProof_6 fullCondition_67 impInProof_48 hTriple habc (1 / 6) (by norm_num))

theorem impInProof_14 (hunitInProof_6 : NaturalRadicalCondition) (frameInProof_98 : NaturalInequalityAtCondition_15)
    (impInProof_34 : CorollariesCondition_131) : QualitativeNaturalAbcCondition_19 := fun habc =>
  impInProof_34 ((habc (1 / 2) (by norm_num)).imp fun K hK => frameInProof_98 hunitInProof_6 K hK)

theorem existsImpImp_2 (hunitInProof_6 : NaturalRadicalCondition) (impInProof_30 : PrimeNaturalRadicalCondition)
    (impInProof_38 : PolynomialNatDegreeCondition_15) (impInProof_47 : FactorialNatAbsCondition)
    (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : FactorialConditionCondition_6)
    (impInProof_35 : FactorialConditionCondition_11) : QualitativeNaturalAbcCondition_15 := fun habc =>
  impInProof_35 impInProof_38 impInProof_47 fun ε hε =>
    (existsImp_6 hunitInProof_6 impInProof_48 habc ε hε).imp fun K hK =>
      frameInProof_98 hunitInProof_6 impInProof_30 ε K hε hK

theorem onePosImp_2 (hunitInProof_6 : NaturalRadicalCondition) (impInProof_30 : PrimeNaturalRadicalCondition)
    (frameInProof_98 : NaturalInequalityAtFactorial) (impInProof_51 : FactorialConditionCondition_4) : QualitativeNaturalAbcFactorial :=
  fun habc => impInProof_51 ⟨1, (habc 1 one_pos).imp fun K hK => frameInProof_98 hunitInProof_6 impInProof_30 1 K one_pos hK⟩

theorem impInProof_19 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (primesCondition_5 : NaturalInequalityAtCondition_14) (fibInProof : PrimeCondition_20) (frameInProof_98 : NaturalInequalityAtCondition_24)
    (boundsInProof : CorollariesCondition_192) (impInProof_43 : PrimeConditionCondition_19) : QualitativeNaturalAbcCondition_10 :=
  fun habc => impInProof_43 fibInProof <| boundsInProof fun ε hε =>
    (oneLeNaturalInequalityAt primesCondition_5 habc ε hε).imp fun K hK => frameInProof_98 hunitInProof_6 fullCondition_67 ε K hε hK.1 hK.2

theorem impInProof_17 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (frameInProof_98 : NaturalInequalityAtCondition_22) (impInProof_50 : CorollariesCondition_186) : QualitativeNaturalAbcCondition_11 :=
  fun habc => impInProof_50 ((habc (1 / 6) (by norm_num)).imp fun K hK => frameInProof_98 hunitInProof_6 fullCondition_67 K hK)

theorem existsImpImp (hunitInProof_6 : NaturalRadicalCondition) (impInProof_48 : NaturalInequalityAtCondition_23)
    (frameInProof_98 : CorollariesCondition_139) (impInProof_45 : CorollariesCondition_266) : QualitativeNaturalAbcCondition_28 :=
  fun habc => impInProof_45 fun ε hε =>
    (existsImp_6 hunitInProof_6 impInProof_48 habc ε hε).imp fun K hK => frameInProof_98 hunitInProof_6 ε K hε hK

theorem corollariesInProof_198 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : CorollariesCondition_139)
    (impInProof_45 : CorollariesCondition_266) (impInProof_50 : CorollariesCondition_206) :
    QualitativeNaturalAbcCondition_8 := fun habc =>
  impInProof_50 fullCondition_67 (existsImpImp hunitInProof_6 impInProof_48 frameInProof_98 impInProof_45 habc)

theorem existsImpImp_4 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (impInProof_30 : PrimeNaturalRadicalCondition) (impInProof_48 : NaturalInequalityAtCondition_23)
    (frameInProof_98 : FactorialConditionCondition_7) (impInProof_50 : FactorialConditionCondition_5) :
    QualitativeNaturalAbcCondition_5 := fun habc =>
  impInProof_50 fullCondition_67 <| (existsImp_6 hunitInProof_6 impInProof_48 habc (1 / 4) (by norm_num)).imp
    fun K hK => frameInProof_98 hunitInProof_6 impInProof_30 (1 / 4) K (by norm_num) hK

theorem existsImpImp_3 (hunitInProof_6 : NaturalRadicalCondition) (fibCondition_8 : FibCondition)
    (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : FibConditionCondition)
    (impInProof_42 : CorollariesCondition_212) : QualitativeNaturalAbcCondition_30 := fun habc =>
  impInProof_42 fun ε hε =>
    (existsImp_6 hunitInProof_6 impInProof_48 habc ε hε).imp fun K hK => frameInProof_98 hunitInProof_6 fibCondition_8 ε K hε hK

theorem corollariesInProof_203 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (fibCondition_8 : FibCondition) (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : FibConditionCondition)
    (impInProof_42 : CorollariesCondition_212) (impInProof_50 : CorollariesCondition_271) :
    QualitativeNaturalAbcCondition_25 := fun habc =>
  impInProof_50 fullCondition_67 (existsImpImp_3 hunitInProof_6 fibCondition_8 impInProof_48 frameInProof_98 impInProof_42 habc)

theorem corollariesInProof_340 (hunitInProof_6 : NaturalRadicalCondition) (fullCondition_67 : NaturalRadicalCondition_2)
    (fibCondition_8 : FibCondition) (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : FibConditionCondition)
    (impInProof_42 : CorollariesCondition_212) (fibInProof : CorollariesCondition_204) :
    QualitativeNaturalAbcCondition_22 := fun habc =>
  fibInProof fullCondition_67 (existsImpImp_3 hunitInProof_6 fibCondition_8 impInProof_48 frameInProof_98 impInProof_42 habc)

theorem impInProof_12 (hunitInProof_6 : NaturalRadicalCondition) (frameInProof_98 : NaturalInequalityAtRangeCondition)
    (impInProof_37 : RangeConditionCondition_2) : QualitativeNaturalAbcRangeCondition := fun habc =>
  impInProof_37 ((habc (1 / 17) (by norm_num)).imp fun K hK => frameInProof_98 hunitInProof_6 K hK)

theorem corollariesInProof_294 (hunitInProof_6 : NaturalRadicalCondition) (primesCondition_5 : NaturalInequalityAtCondition_14)
    (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : CoprimeConditionCondition)
    (impInProof_31 : CoprimeConditionCondition_3) : QualitativeNaturalAbcCondition_32 := fun habc => by
  obtain ⟨K, hK1, hK⟩ := oneLeNaturalInequalityAt primesCondition_5 habc (1 / 4) (by norm_num)
  exact impInProof_31 ⟨K, by linarith,
    frameInProof_98 hunitInProof_6 (1 / 4) K (by norm_num) hK1 (impInProof_48 hunitInProof_6 (1 / 4) K (by norm_num) hK)⟩

theorem corollariesInProof_245 (hunitInProof_6 : NaturalRadicalCondition) (primesCondition_5 : NaturalInequalityAtCondition_14)
    (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : CoprimeConditionCondition)
    (impInProof_31 : CoprimeConditionCondition_3) (impInProof_29 : CorollariesCondition_114) :
    QualitativeNaturalAbcCondition_29 := fun habc =>
  impInProof_29 (corollariesInProof_294 hunitInProof_6 primesCondition_5 impInProof_48 frameInProof_98 impInProof_31 habc)

theorem impInProof_20 (hunitInProof_6 : NaturalRadicalCondition) (frameInProof_98 : NaturalInequalityAtCondition_21)
    (impInProof_32 : CorollariesCondition_239) : QualitativeNaturalAbcCondition_27 := fun habc =>
  impInProof_32 fun ε hε => (habc ε hε).imp fun K hK => frameInProof_98 hunitInProof_6 ε K hε hK

theorem onePosElim (impInProof_30 : PrimeNaturalRadicalCondition)
    (frameInProof_98 : NaturalInequalityAtCondition_18) (smoothModel : ArithmeticConditionCondition_41) : QualitativeNaturalAbcCondition_20 :=
  fun habc => smoothModel <| (habc 1 one_pos).elim fun K hK =>
    ⟨1, K, one_pos, frameInProof_98 impInProof_30 1 K one_pos hK⟩

theorem corollariesInProof_311 (hunitInProof_6 : NaturalRadicalCondition) (impInProof_46 : DivisorsCardCondition_4)
    (impInProof_48 : NaturalInequalityAtCondition_23) (frameInProof_98 : CorollariesCondition_139)
    (impInProof_45 : CorollariesCondition_266) (impInProof_44 : PrimeConditionCondition_14) : QualitativeNaturalAbcPrimeCondition :=
  fun habc =>
    impInProof_44 impInProof_46 (existsImpImp hunitInProof_6 impInProof_48 frameInProof_98 impInProof_45 habc)

theorem corollariesInProof_263 (impInProof_49 : NaturalRadicalUniqueFactorization) (impInProof_28 : CorollariesCondition_138) :
    QualitativeNaturalAbcCondition_2 :=
  impInProof_28 impInProof_49

end Corollaries
