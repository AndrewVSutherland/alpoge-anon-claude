import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def ArithmeticConditionCondition_85 (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → Prop) : Prop :=
  ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [IrreducibleSubmoduleCondition Ω F], p L Ω K F t

def SubfieldWittVectorCondition : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t x B => B (ringHomBound K t) (ringHomBound K t) = 0 ∧
  (∀ D, ∃ q : ℚ, B (ringHomBound K t) D = q) ∧ B (ringHomBound K t) (isAlgClosedIsLocalRing K ({1, x} : Finset K)) = 1 ∧ EffectiveFormImpl L Ω (ringHomBound K t) ∧
  ∀ D, EffectiveFormImpl L Ω D → 0 ≤ B (ringHomBound K t) D

def PlaceValuationSubringCondition : Prop := ArithmeticConditionCondition_85 fun L Ω K F _ _ _ _ _ _ _ _ t => ∀ (P : PlaceImpl Ω F) (b : FieldPointAbsoluteValueStrictData L t),
  ∃ V : ValuationSubring K, AlgebraMapCondition_2 b.1 V ∧ ∀ a : F, algebraMap F K a ∈ V ↔ P.oneLeFinrank 0 a ∧ b.1 (P.val a) ≤ 1

def LocalImpl : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B =>
  ∃ (E : IsPrimeTrdegCondition K → EqnLocallyOpensToBaseData Ω F) (l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0), Loc y B E l

def subringInProof_10 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (E : EqnLocallyOpensToBaseData Ω F)
  (Z : Finset (PlaceImpl Ω F)), ∃ ev : F →ₗ[Ω] Z → Ω, (∀ a ∈ pImpl Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.aevalIff_4 ^ E P)) ∧
    pImpl Ω E ⊓ LinearMap.ker ev = pImpl Ω (E - ∑ P ∈ Z, Finsupp.single P 1) ∧
    (2 * (genusImpl Ω F : ℤ) + Z.card ≤ E.asIdealEqP → (pImpl Ω E).map ev = ⊤) ∧
    (E - ∑ P ∈ Z, Finsupp.single P 1 : EqnLocallyOpensToBaseData Ω F).asIdealEqP = E.asIdealEqP - Z.card

def ProjectiveVarietiesCondition_8 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F],
  (∀ S : Finset F, rootsInProof S → (∀ s ∈ S, s ∈ pImpl Ω (natDegreeBound Ω S)) ∧ 0 ≤ (natDegreeBound Ω S).asIdealEqP ∧ ∀ P : PlaceImpl Ω F,
    natDegreeBound Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.valuationIdentity s = -natDegreeBound Ω S P) ∧
  (∀ (a : F) (E : EqnLocallyOpensToBaseData Ω F), a ≠ 0 → ∀ φ, a * φ ∈ pImpl Ω (E - evalLePow Ω a) ↔ φ ∈ pImpl Ω E) ∧
  ∀ u : F, AlgebraMapCondition_6 Ω [u] → {c : Ω | ∃ P : PlaceImpl Ω F, 2 ≤ P.valuationIdentity (u - algebraMap Ω F c)}.Finite ∧
    0 < (natDegreeBound Ω {1, u}).asIdealEqP

def ValuationCondition : Prop := ArithmeticConditionCondition_85 fun L Ω _ F _ _ _ _ _ _ _ _ t => ∀ S : Finset F, rootsInProof S → 0 < (natDegreeBound Ω S).asIdealEqP →
  ∀ Q : Finset (S → L), 0 ∉ Q → ∃ (l : S → L) (a : F) (Z : Finset (PlaceImpl Ω F)), (∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
    a = ∑ s : S, coeffEqSupport Ω (l s) * (s : F) ∧ CutOutInWeightImpl L S a Z ∧ ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ P : PlaceImpl Ω F,
      b.1 (P.val (a * P.aevalIff_4 ^ natDegreeBound Ω S P)) = detLog (fun s : S => (s : F)) P b.1

def ToLinearMapSmulEqZModAddRightData : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0),
  Loc y B E l → ∀ S : Finset F, rootsInProof S → 0 < (natDegreeBound Ω S).asIdealEqP → ∀ (J : Type) [Fintype J] (R : J → Finset F),
    (∀ j, rootsInProof (R j)) → ∃ a Z, CutOutInWeightImpl L S a Z ∧ ∀ α : J →₀ ℕ, inlIdentity_2 Ω y B (mono (fun j => isAlgClosedIsLocalRing K (R j)) α) (isAlgClosedIsLocalRing K S) =
      -∑ P ∈ Z, eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K (∏ j, R j ^ α j)) P b)

def PlaceSumIdentityCondition : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0),
  Loc y B E l → ∀ N (u : F), ElimInrCondition_2 L t y B N → AlgebraMapCondition_6 Ω [u] → {c : L | ¬∃ Z : Finset (PlaceImpl Ω F),
    CutOutInWeightImpl L {1, u} (u - coeffEqSupport Ω c) Z ∧ (∀ P ∈ Z, P.valuationIdentity (u - coeffEqSupport Ω c) = 1 ∧ natDegreeBound Ω {1, u} P = 0 ∧
      ∀ b, l (isAlgClosedIsLocalRing K {1, u}) P b = 1) ∧ -∑ P ∈ Z, eNNRealLeBall (fun b => logLeNatAbs (l N P b)) ≤ inlIdentity_2 Ω y B N (isAlgClosedIsLocalRing K {1, u})}.Finite

def IdealIsPrimeCondition : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0),
  Loc y B E l → ∀ N, ElimInrCondition_2 L t y B N → (finrank Ω (pImpl Ω (E N)) : ℝ) = rangeInclusion t y B N ∧
    ∀ (ν : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0) U, ValuationBoundUltrafilterCarrier (aevalNeIdeal F N) ν U → U ≤ pImpl Ω (E N) ∧
      ∀ b, ∀ a ∈ U, ∀ P : PlaceImpl Ω F, b.1 (P.val (a * P.aevalIff_4 ^ E N P)) ≤ l N P b * ν b a

def SubgroupEquivBoxPminData : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ N (u : F), ElimInrCondition_2 L t y B N → AlgebraMapCondition_6 Ω [u] → ∃ C : ℝ,
  ∀ (j : ℕ) (ν : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0) U, ValuationBoundUltrafilterCarrier (aevalNeIdeal F (N + (j : ℚ) • isAlgClosedIsLocalRing K {1, u})) ν U →
    (finrank Ω U : ℝ) = rangeInclusion t y B (N + (j : ℚ) • isAlgClosedIsLocalRing K {1, u}) → integralIdentity_2 ν U ≤ j * inlIdentity_2 Ω y B N (isAlgClosedIsLocalRing K {1, u}) + C

def PlaceLocCondition : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0),
  Loc y B E l → ∀ (S₀ S : Finset F) a Z, SubringOrderExponentTestData Ω S₀ S → CutOutInWeightImpl L S a Z → ∃ C : ℝ, ∀ (R : Finset F) N N', rootsInProof R →
    ElimInrCondition_2 L t y B N → ReadCondition L Ω N' (N + isAlgClosedIsLocalRing K S) → ReadCondition L Ω N' (isAlgClosedIsLocalRing K S₀ + isAlgClosedIsLocalRing K R) →
    ∀ (ν ν' : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0) U U', ValuationBoundUltrafilterCarrier (aevalNeIdeal F N) ν U → (finrank Ω U : ℝ) = rangeInclusion t y B N →
      ValuationBoundUltrafilterCarrier (aevalNeIdeal F N') ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      ValuationConditionConjCondition ν' U' (S₀ * R : Finset F) → (finrank Ω U' : ℝ) = rangeInclusion t y B N' ∧
        integralIdentity_2 ν U - ∑ P ∈ Z, eNNRealLeBall (fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K R) P b)) - C ≤ integralIdentity_2 ν' U'

def FixedDegreeImpl : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] (S₀ : Finset F) (S : J → Finset F),
  (∀ j, SubringOrderExponentTestData Ω S₀ (S j)) → ∃ C : ℝ, ∀ j, ∃ (l : S j → L) (a : F), a = ∑ s : S j, coeffEqSupport Ω (l s) * (s : F) ∧
    ∀ α β : J →₀ ℕ, β = α + Finsupp.single j 1 → ∀ (ν ν' : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0) U U',
      ValuationBoundUltrafilterCarrier (aevalNeIdeal F (subMembership K S₀ S α)) ν U → (finrank Ω U : ℝ) = rangeInclusion t y B (subMembership K S₀ S α) →
      ValuationBoundUltrafilterCarrier (aevalNeIdeal F (subMembership K S₀ S β)) ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      ValuationConditionConjCondition ν' U' (prodsImpl S₀ S β) → (finrank Ω U' : ℝ) = rangeInclusion t y B (subMembership K S₀ S β) ∧
        integralIdentity_2 ν U - inlIdentity_2 Ω y B (subMembership K S₀ S α) (subMembership K S₀ S α) / 2 - C ≤
          integralIdentity_2 ν' U' - inlIdentity_2 Ω y B (subMembership K S₀ S β) (subMembership K S₀ S β) / 2

def SubMembershipProdsCondition : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S : J → Finset F), (∀ j, SubringOrderExponentTestData Ω S₀ (S j)) → ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0) U,
    ValuationBoundUltrafilterCarrier (aevalNeIdeal F (subMembership K S₀ S α)) ν U → ValuationConditionConjCondition ν U (prodsImpl S₀ S α) → (finrank Ω U : ℝ) = rangeInclusion t y B (subMembership K S₀ S α) ∧
      inlIdentity_2 Ω y B (subMembership K S₀ S α) (subMembership K S₀ S α) / 2 - C * (∑ j, (α j : ℝ) + 1) ≤ integralIdentity_2 ν U

def ProjectiveVarietiesMeasurableSet : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y] [Module Ω Y] [Fintype ι]
  [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) N (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) U,
  IsLocalRingIdealCondition L Λ p N → ValuationBoundUltrafilterCarrier Λ ν U → ∃ (ν' : ι → FieldPointAbsoluteValueStrictData L t → F → ℝ≥0) (U' : ι → Submodule Ω F),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ integralIdentity_2 ν U = ∑ i, integralIdentity_2 (ν' i) (U' i) ∧
    (∀ i, ValuationBoundUltrafilterCarrier (aevalNeIdeal F (N i)) (ν' i) (U' i) ∧
      ∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ((∀ i, ElimInrCondition_2 L t y B (N i)) → (finrank Ω U : ℝ) ≤ ∑ i, rangeInclusion t y B (N i) ∧
      ((finrank Ω U : ℝ) = ∑ i, rangeInclusion t y B (N i) → ∀ i, (finrank Ω (U' i) : ℝ) = rangeInclusion t y B (N i)))

def ValuationSubringCondition_21 (q : ℕ → Prop) : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y]
  [Module Ω Y] [Module F Y] [IsScalarTower Ω F Y] [Fintype ι] (Λ : IsPrimeTrdegCondition K → ValuationSubring K → Set Y)
  (N : ι → IsPrimeTrdegCondition K), CharZeroInjectiveCondition L Ω F Λ N → ∀ (l : List F) D (a : ℝ), q l.length → AlgebraMapCondition_6 Ω l →
    (∀ i, ElimInrCondition_2 L t y B (N i + D)) → SrcCompatAevalIffTgtData L t y B (Λ (D + sumInProof_7 K l)) (fun i => N i + (D + sumInProof_7 K l)) a →
      SrcCompatAevalIffTgtData L t y B (Λ D) (fun i => N i + D) (a + l.length)

def SubalgebraValuationSubringCondition : Prop := ValuationSubringCondition_21 (· = 1)

def ArithmeticCondition_557 : Prop := ValuationSubringCondition_21 fun _ => True

def ReadConditionSumCondition : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S R : J → Finset F), (∀ j, SubringOrderExponentTestData Ω S₀ (S j) ∧ SubringOrderExponentTestData Ω S₀ (R j) ∧
    ∃ l : List F, AlgebraMapCondition_6 Ω l ∧ ReadCondition L Ω (sumInProof_7 K l) (isAlgClosedIsLocalRing K (S j) + isAlgClosedIsLocalRing K (R j))) →
  ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0) U, ValuationBoundUltrafilterCarrier (aevalNeIdeal F (subMembership K S₀ S α)) ν U →
    (finrank Ω U : ℝ) = rangeInclusion t y B (subMembership K S₀ S α) →
      integralIdentity_2 ν U ≤ inlIdentity_2 Ω y B (subMembership K S₀ S α) (subMembership K S₀ S α) / 2 + C * (∑ j, (α j : ℝ) + 1)

def RootsCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (J : Type) [Fintype J]
  (S : J → Finset F), (∀ j, rootsInProof (S j) ∧ 0 < (natDegreeBound Ω (S j)).asIdealEqP) → ∃ S₀, ∀ j, SubringOrderExponentTestData Ω S₀ (S j)

def MonoClosedCondition : Prop := ArithmeticConditionCondition_85 fun L Ω K F _ _ _ _ _ _ _ _ _ => MonomialOrderBasisCondition_2 L Ω K fun _ _ _ _ _ o G e M =>
  ∀ m I, CharZeroInjectiveCondition L Ω F (freeAlgebraLePow F G e m I) (fun α : I => mono M α) ∧ ∀ D, ClosedImpl Ω (freeAlgebraLePow F G e m I D) ∧ letI := idealMvPowerSeries_8 o I
    IsLocalRingIdealCondition L (freeAlgebraLePow F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω) fun α => mono M α + D

def SystemCharZeroCondition : Prop := ArithmeticConditionCondition_85 fun L Ω K F _ _ _ _ _ _ _ _ _ => MonomialOrderBasisCondition_2 L Ω K fun _ σ _ _ _ o G e M =>
  ∀ E (H : σ → Finset (σ →₀ F)), ValuationValuationSubringIsLocalData L Ω o G e M E H → ∀ S₀ : Finset F, rootsInProof S₀ → ∀ m I, NumberFieldAddSubmonoidCondition o m I → ∀ α ∈ I,
    ∀ s ∈ prodsImpl S₀ (fun i => (H i).image (· i)) α, ∃ φ : MvPolynomial σ F,
      (∀ V, Over L Ω V → φ ∈ freeAlgebraLePow F G e m I (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E) V) ∧ (∀ β, α ≺[o] β → φ.coeff β = 0) ∧ φ.coeff α = s

def Top : Prop := AlgebraMapCondition fun L Ω K F _ _ _ _ _ _ _ _ t y B => MonomialOrderBasisCondition_2 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ E (H : σ → Finset (σ →₀ F)), ValuationValuationSubringIsLocalData L Ω o G e M E H → ∀ S₀, (∀ i, SubringOrderExponentTestData Ω S₀ ((H i).image (· i))) → ∃ C : ℝ,
    ∀ m I, NumberFieldAddSubmonoidCondition o m I → SrcCompatAevalIffTgtData L t y B (freeAlgebraLePow F G e m I (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E))
      (fun α : I => mono M α + (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E)) (C * (m + 1) * I.card)

def Lift : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t _ B => MonomialOrderBasisCondition_2 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  MvPolynomialReflMoveIntegerCases L Ω o' G e M' → ∀ X, ∃ (l : List K) (H H' : σ → Finset (σ →₀ K)), AlgebraMapCondition_6 Ω l ∧
    ValuationValuationSubringIsLocalData L Ω o G e M (X + sumInProof_7 K l) H ∧ ValuationValuationSubringIsLocalData L Ω o' G e M' (X + sumInProof_7 K l) H' ∧
    ∀ i, 0 < B (ringHomBound K t) (M i + (X + sumInProof_7 K l)) ∧ 0 < B (ringHomBound K t) (M' i + (X + sumInProof_7 K l))

def AlgebraMapCondition_26 : Prop := IsFormCondition fun L Ω K _ _ _ _ _ _ x _ => MonomialOrderBasisCondition_2 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  MvPolynomialReflMoveIntegerCases L Ω o' G e M' → ∀ X, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
    (_ : IrreducibleSubmoduleCondition Ω F) (y : F) (l : List F) (H H' : σ → Finset (σ →₀ F)), algebraMap F K y = x ∧
    AlgebraMapCondition_6 Ω l ∧ ValuationValuationSubringIsLocalData L Ω o G e M (X + sumInProof_7 K l) H ∧ ValuationValuationSubringIsLocalData L Ω o' G e M' (X + sumInProof_7 K l) H' ∧
    ∀ i, 0 < (natDegreeBound Ω ((H i).image (· i))).asIdealEqP ∧ 0 < (natDegreeBound Ω ((H' i).image (· i))).asIdealEqP

def PrimeSubfieldCondition_3 : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t _ B => MonomialOrderBasisCondition_2 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ X, ∃ C : ℝ, ∀ m I, NumberFieldAddSubmonoidCondition o m I → (∀ α ∈ I, C ≤ B (ringHomBound K t) (mono (fun i => M i + X) α)) →
    C * (m + 1) * I.card < ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) →
      ∃ φ, φ ≠ 0 ∧ ∀ V, Over L Ω V → SubmoduleFinrankBoundCondition_2 G e m ((m : ℚ) • X) V φ

def DepMatrixCondition : Prop := IsFormCondition fun L Ω K _ _ _ _ _ _ _ B => MonomialOrderBasisCondition_2 L Ω K fun _ σ _ _ _ _ G e M => Nonempty σ →
  ∀ o' M', MvPolynomialReflMoveIntegerCases L Ω o' G e M' → ∃ (E D : IsPrimeTrdegCondition K) (C : ℝ), ∀ (m : ℕ) (I : Finset (σ →₀ ℕ)),
    (∀ α, α ∈ I ↔ ∑ i, α i = m) → ∑ α ∈ I, B (mono (fun i => M i + E) α + D) (mono (fun i => M i + E) α + D) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α + D) (mono (fun i => M' i + E) α + D) + C * (m + 1) * I.card

def AddSubgroupSubmoduleCondition : Prop := IsFormCondition fun L Ω K _ _ _ _ _ _ _ B => MonomialOrderBasisCondition_2 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  MvPolynomialReflMoveIntegerCases L Ω o' G e M' → ∑ i, B (M i) (M i) ≤ ∑ i, B (M' i) (M' i)

def ArithmeticAllDegreesFormCondition_29 : Prop := Base → UniformlyEncardCondition → ProjectiveVarietiesCondition_8 → SubfieldWittVectorCondition
def BaseLocalCondition_2 : Prop := Base → PlaceValuationSubringCondition
def AbcStatementRelativeInequalityAt : Prop := Base → ValuationSubringAlgebraMapCondition_14 → ProjectiveVarietiesCondition_8 → PlaceValuationSubringCondition → LocalImpl
def BaseSubringCondition : Prop := Base → subringInProof_10
def ArithmeticCondition_134 : Prop := Base → ProjectiveVarietiesCondition_8
def BaseValuationConditionCondition : Prop := Base → MvPolynomialTotalDegreeCondition_8 → ProjectiveVarietiesCondition_8 → ValuationCondition
def LiftEtaleCoordinatesCondition_2 : Prop := Base → ProjectiveVarietiesCondition_8 → PlaceValuationSubringCondition → ValuationCondition → ToLinearMapSmulEqZModAddRightData
def ValIsCMConditionCondition : Prop := Base → ProjectiveVarietiesCondition_8 → PlaceSumIdentityCondition
def GroundAvoidsCentersCondition : Prop := Base → ValuationSubringAlgebraMapCondition_14 → IdealIsPrimeCondition
def CardCarrierCondition : Prop := Base → NumberFieldFinitePlaceSetupData → subringInProof_10 → ProjectiveVarietiesCondition_8 → LocalImpl → PlaceSumIdentityCondition → IdealIsPrimeCondition → SubgroupEquivBoxPminData
def BaseSubringCondition_2 : Prop := Base → NumberFieldFinitePlaceSetupData → subringInProof_10 → ProjectiveVarietiesCondition_8 → IdealIsPrimeCondition → PlaceLocCondition
def ValuationConditionJumpCondition_2 : Prop := Base → ProjectiveVarietiesCondition_8 → LocalImpl → ToLinearMapSmulEqZModAddRightData → PlaceLocCondition → FixedDegreeImpl
def BaseLocalCondition_4 : Prop := Base → ProjectiveVarietiesCondition_2 → ProjectiveVarietiesCondition_8 → LocalImpl → IdealIsPrimeCondition → FixedDegreeImpl → SubMembershipProdsCondition
def BaseLocalCondition_5 : Prop := Base → ValuationSubringAlgebraMapCondition_14 → LinearOrderSubmoduleCondition → LocalImpl → IdealIsPrimeCondition → ProjectiveVarietiesMeasurableSet
def BoundedDegreeCondition_6 : Prop := SubfieldWittVectorCondition → SubmoduleFinrankCondition_7 → ProjectiveVarietiesMeasurableSet → SubgroupEquivBoxPminData → SubalgebraValuationSubringCondition
def BaseLocalCondition_3 : Prop := SubfieldWittVectorCondition → SubalgebraValuationSubringCondition → ArithmeticCondition_557
def BaseLocalCondition : Prop := Base → SubTranscendentalCondition → ProjectiveVarietiesCondition_8 → LocalImpl → FixedDegreeImpl → ArithmeticCondition_557 → SubgroupEquivBoxPminData → ReadConditionSumCondition
def BaseTopCondition_3 : Prop := Base → ProjectiveVarietiesCondition_8 → RootsCondition
def BaseTopCondition_2 : Prop := BelowFinsuppCondition → MonoClosedCondition
def BaseTopCondition : Prop := SystemCharZeroCondition
def ConeTangentCondition : Prop := Base → ProjectiveVarietiesCondition_2 → MonoClosedCondition → SystemCharZeroCondition → ProjectiveVarietiesMeasurableSet → SubMembershipProdsCondition → Top
def LiftConeConditionCondition : Prop := SubfieldWittVectorCondition → AddSubmonoidEvalCondition → ArithmeticCondition → Sub → Lift
def BaseLiftCondition_2 : Prop := Base → UniformlyEncardCondition → Lift → AlgebraMapCondition_26
def LiftConeConditionCondition_2 : Prop := Base → ValuationSubringSubmoduleCondition → AddSubmonoidEvalCondition → AlgebraMapCondition_26 → RootsCondition → MonoClosedCondition → Top → ArithmeticCondition_557 → PrimeSubfieldCondition_3
def FilterConditionCondition : Prop :=
  Base → AddSubmonoidEvalCondition → ProjectiveVarietiesCondition_8 → LocalImpl → AlgebraMapCondition_26 → RootsCondition → MonoClosedCondition → Top → ProjectiveVarietiesMeasurableSet → ReadConditionSumCondition → DepMatrixCondition
def CardConditionCondition_28 : Prop := ImpCongrRightData → CardCondition_30 → DepMatrixCondition → AddSubgroupSubmoduleCondition

end Arithmetic.Parshin.LatticeChernInequality
