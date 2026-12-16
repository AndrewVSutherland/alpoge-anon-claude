import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldPropertiesImpl

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ]

def ElimCondition_2 (Φ : Finset F) (s : ι → F) : Prop := s ≠ 0 ∧ ∀ i j, s i / s j ∈ Φ

def epsilonRange {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (s : ι → F) (β : S.endInProof) : F :=
  Classical.epsilon fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.idealMvPowerSeries β

variable (Ω) in
def evalGt (s : ι → F) (σ : F) : EqnLocallyOpensToBaseData Ω F := evalLePow Ω σ + aMemB Ω s

variable (L) in
def ValuationCondition (t : Ω) (Φ : Finset F) (s : ι → F) (σ : F) : Prop := σ ≠ 0 ∧ σ ∈ pImpl Ω (aMemB Ω s) ∧ ∀ b : FieldPointAbsoluteValueStrictData L t,
  ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) (r : ℝ≥0), ValuationEtaleCoordinatesSlopePar b.1 M ∧ SignIdentityWittVectorCondition M Φ ∧
    ∀ i, M.v i σ = r * Finset.univ.sup fun e => M.v i (s e)

variable (L) in
def ackBound (t : Ω) (s' : κ → F) (s : ι → F) (σ : F) : ℝ := (evalGt Ω s σ).sum (fun P k => k * affineHeightImpl L s' t P) +
  arithmeticInProof_9 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s 1 b.1) σ * (aMemB Ω s').asIdealEqP

variable (Ω) in
def powMemSpan (s : ι → F) (l : ι → L) : F := ∑ i, coeffEqSupport Ω (l i) * s i

section
variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (b : Valuation Ω ℝ≥0)

def symbolEqPow (β : S.endInProof) (f f' : F) : ℝ := (∑ᶠ (x) (_ : M.Over x β), x.valuationIdentity f * logLeNatAbs (b (x.val f'))) -
  logLeNatAbs (M.v β.1 f') * M.idealInProof Ω β f - if β ∈ S.rangeBound then logLeNatAbs (M.v (S.topInProof β).1 f') * M.idealInProof Ω (S.topInProof β) f else 0

def mvPolynomialGtBit (G G' : S.endInProof → F) (σ σ' : F) : ℝ :=
  (evalLePow Ω σ + hdivImpl M G).sum (fun x k => k * logLeNatAbs (b (x.val (σ' / G' (M.sp x))))) +
    ∑ i, logLeNatAbs (M.v i σ / arithmeticInProof_21 M G i) * arithmeticInProof_19 M G' i

end

structure Sub (Ω : Type) {K : Type} [Field Ω] [Field K] [Algebra Ω K] (x : K) where
  F : Type
  [field : Field F]
  [alg : Algebra Ω F]
  [isAlgebraicInProof_8 : Algebra F K]
  [towerImpl : IsScalarTower Ω F K]
  [aevalEqAlgebraMap : IrreducibleSubmoduleCondition Ω F]
  y : F
  hy : algebraMap F K y = x

attribute [instance] Sub.field Sub.alg Sub.isAlgebraicInProof_8 Sub.towerImpl Sub.aevalEqAlgebraMap

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
def SubUnivCondition (t : Ω) (x : K) (T' T : Finset K) (r : ℝ) : Prop := ∀ (C : Sub Ω x) (ι κ : Type) [Fintype ι] [Fintype κ]
  (s : ι → C.F) (s' : κ → C.F) (Φ : Finset C.F) (σ : C.F), Finset.univ.image (algebraMap C.F K ∘ s) = T →
  Finset.univ.image (algebraMap C.F K ∘ s') = T' → ElimCondition_2 Φ s → ElimCondition_2 Φ s' → ValuationCondition L t Φ s σ →
    finrank Ω⟮C.y⟯ C.F * r = ackBound L t s' s σ

variable (L) in
def IsFormImpl (t : Ω) (x : K) (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) : Prop :=
  ∀ T' T : EvenAevalIdentityValuationData K, SubUnivCondition L t x T'.1 T.1 (B (Finsupp.single T' 1) (Finsupp.single T 1))

end CMFieldPropertiesImpl

def ArithmeticInterCondition_5 (p : ∀ (L Ω F ι : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι],
    Ω → (ι → F) → Prop) : Prop :=
  OffDiagCondition fun L Ω F _ _ _ _ _ t => ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → p L Ω F ι t s

def FamImpl : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => (∀ P : PlaceImpl Ω F, aMemB Ω s P = -low s P ∧
    (∀ i, P.oneLeFinrank (low s P) (s i)) ∧ (∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = low s P) ∧ (∀ b : FieldPointAbsoluteValueStrictData L t, detLog s P b.1 ≠ 0) ∧
    SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s P b.1)) ∧ 0 ≤ affineHeightImpl L s t P) ∧ 0 ≤ (aMemB Ω s).asIdealEqP ∧
  (∀ l : ι → L, powMemSpan Ω s l ∈ pImpl Ω (aMemB Ω s)) ∧
  (∀ σ, σ ≠ 0 → (evalGt Ω s σ).asIdealEqP = (aMemB Ω s).asIdealEqP ∧ (σ ∈ pImpl Ω (aMemB Ω s) ↔ 0 ≤ evalGt Ω s σ)) ∧
  ∀ (κ : Type) [Fintype κ] (s' : κ → F), Set.range s' = Set.range s → aMemB Ω s' = aMemB Ω s ∧
    affineHeightImpl L s' t = affineHeightImpl L s t ∧ (∀ n (b : Valuation Ω ℝ≥0), sInfValuationSubring s' n b = sInfValuationSubring s n b) ∧
    ∀ Φ, (ElimCondition_2 Φ s → ElimCondition_2 Φ s') ∧ ∀ σ, ValuationCondition L t Φ s σ → ValuationCondition L t Φ s' σ

def ElimConditionEpsilonRangeCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  ElimCondition_2 Φ s → SignIdentityWittVectorCondition M Φ → TopSizeFinModelData M (epsilonRange M s) ∧ hdivImpl M (epsilonRange M s) = aMemB Ω s ∧
    (∀ β, epsilonRange M s β ∈ Set.range s ∧ ∀ j, s j / epsilonRange M s β ∈ M.idealMvPowerSeries β) ∧
    (∀ i, 0 ≤ arithmeticInProof_19 M (epsilonRange M s) i ∧ arithmeticInProof_21 M (epsilonRange M s) i = Finset.univ.sup fun e => M.v i (s e)) ∧
    ∀ x, detLog s x b = b (x.val (epsilonRange M s (M.sp x) / x.aevalIff_4 ^ low s x))

def ElimConditionUnivSupCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  ElimCondition_2 Φ s → SignIdentityWittVectorCondition M Φ → ∀ n : ℕ, ∀ φ ∈ pImpl Ω (n • aMemB Ω s), sInfValuationSubring s n b φ = univSup_3 M (epsilonRange M s ^ (n : ℤ)) φ ∧
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b c = sInfValuationSubring s n b φ ∧ ∀ V, ValuationConditionConjCondition b V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n))

def ArithmeticInterCondition_3 : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ b : FieldPointAbsoluteValueStrictData L t,
  (∀ l : ι → L, sInfValuationSubring s 1 b.1 (powMemSpan Ω s l) ≤ 1) ∧ ∀ n : ℕ, PeriodPairMatrixPrimData b.1 (sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s)) ∧
    ∀ φ ∈ pImpl Ω (n • aMemB Ω s),
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b.1 c = sInfValuationSubring s n b.1 φ ∧ ∀ V, ValuationConditionConjCondition b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) ∧
    (∀ x : PlaceImpl Ω F, b.1 (x.val (φ / x.aevalIff_4 ^ (n * low s x))) ≤ sInfValuationSubring s n b.1 φ * detLog s x b.1 ^ n) ∧
    ∀ Φ σ, ElimCondition_2 Φ s → ValuationCondition L t Φ s σ → sInfValuationSubring s (n + 1) b.1 (σ * φ) = sInfValuationSubring s 1 b.1 σ * sInfValuationSubring s n b.1 φ

def NumberFieldAbelianVarietyCondition : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ n : ℕ,
  SubmoduleSpanCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s))

def PermEquivPermData : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ β f f', f ≠ 0 → f' ≠ 0 →
  (∀ x, M.Over x β → x.valuationIdentity f = 0 ∨ x.valuationIdentity f' = 0) → symbolEqPow M b β f f' = symbolEqPow M b β f' f

def ArithmeticInterCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G G' σ σ', TopSizeFinModelData M G → TopSizeFinModelData M G' → σ ≠ 0 → σ' ≠ 0 →
  (∀ x, (evalLePow Ω σ + hdivImpl M G) x = 0 ∨ (evalLePow Ω σ' + hdivImpl M G') x = 0) → mvPolynomialGtBit M b G G' σ σ' = mvPolynomialGtBit M b G' G σ' σ

def ElimConditionValuationCondition_2 (p : ∀ (L Ω F ι J : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype J]
    (κ : J → Type) [∀ j, Fintype (κ j)] (t : Ω) (s : ι → F) (σ : F) (s' : ∀ j, κ j → F) (m : J → ℤ) (φ : F)
    (E : EqnLocallyOpensToBaseData Ω F) (c : FieldPointAbsoluteValueStrictData L t → Ω), Prop) : Prop :=
  ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (J : Type) [Fintype J] (κ : J → Type) [∀ j, Fintype (κ j)]
    (s' : ∀ j, κ j → F) (m : J → ℤ) (φ σ : F) (Φ : Finset F) (E : EqnLocallyOpensToBaseData Ω F) (c : FieldPointAbsoluteValueStrictData L t → Ω),
    ElimCondition_2 Φ s → (∀ j, ElimCondition_2 Φ (s' j)) → ValuationCondition L t Φ s σ → φ ≠ 0 → E = evalLePow Ω φ + ∑ j, m j • aMemB Ω (s' j) →
    (∀ x, E x = 0 ∨ evalGt Ω s σ x = 0) → (∀ b, c b ≠ 0 ∧ ∀ V, ValuationConditionConjCondition b.1 V → ∀ a : ∀ j, κ j,
      (∀ j, s' j (a j) ≠ 0 ∧ ∀ e, s' j e / s' j (a j) ∈ V) → (c b)⁻¹ • φ / ∏ j, s' j (a j) ^ m j ∈ V) →
      p L Ω F ι J κ t s σ s' m φ E c

def SumAevalIffCondition : Prop := ElimConditionValuationCondition_2 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => 0 ≤ E ∧ ∀ b : FieldPointAbsoluteValueStrictData L t,
  E.sum (fun x k => k * (logLeNatAbs (b.1 (x.val (σ / x.aevalIff_4 ^ x.valuationIdentity σ))) - logLeNatAbs (detLog s x b.1))) +
      logLeNatAbs (b.1 (c b)) * (aMemB Ω s).asIdealEqP ≤
    (evalGt Ω s σ).sum (fun x k => k * (logLeNatAbs (b.1 (x.val (φ / x.aevalIff_4 ^ x.valuationIdentity φ))) - ∑ j, m j * logLeNatAbs (detLog (s' j) x b.1))) +
      logLeNatAbs (sInfValuationSubring s 1 b.1 σ) * ∑ j, m j * (aMemB Ω (s' j)).asIdealEqP

def QuantitativeImpl : Prop := ElimConditionValuationCondition_2 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => SubmoduleColIdentityCondition (fun b => logLeNatAbs (b.1 (c b))) →
  0 ≤ E ∧ E.sum (fun x k => k * affineHeightImpl L s t x) + eNNRealLeBall (fun b => logLeNatAbs (b.1 (c b))) * (aMemB Ω s).asIdealEqP ≤
    ∑ j, m j * ackBound L t (s' j) s σ

def IdealBirationalCondition : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (Z : Finset (ι → L)), 0 ∉ Z →
  ∃ l : ι → L, ∀ z ∈ Z, l ⬝ᵥ z ≠ 0

def CharZeroIntermediateFieldCondition : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (Φ : Finset F) (Y : Finset (PlaceImpl Ω F)), ElimCondition_2 Φ s →
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ValuationCondition L t Φ s (powMemSpan Ω s l) ∧
    ∀ y ∈ Y, evalGt Ω s (powMemSpan Ω s l) y = 0

def MatrixIsSymmHermiteHermiteData : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Z : Finset (ι → L), 0 ∉ Z →
  ∃ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) ∧ powMemSpan Ω s l ≠ 0 ∧ ∀ y, evalGt Ω s (powMemSpan Ω s l) y ≤ 1

def Indep : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (κ : Type) [Fintype κ] (s' : κ → F) Φ Φ' σ σ',
  ElimCondition_2 Φ s → ElimCondition_2 Φ s' → ElimCondition_2 Φ' s → ElimCondition_2 Φ' s' → ValuationCondition L t Φ s σ →
    (ValuationCondition L t Φ' s' σ' → ackBound L t s' s σ = ackBound L t s s' σ') ∧ (ValuationCondition L t Φ' s σ' → ackBound L t s' s σ = ackBound L t s' s σ')

def PlaceIntegralIdentityCondition : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (n : ℕ) (Y : Finset (PlaceImpl Ω F)),
  integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s)) ≤ n * ∑ y ∈ Y, affineHeightImpl L s t y +
    integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s - ∑ y ∈ Y, Finsupp.single y 1))

def ElimConditionValuationCondition : Prop := ArithmeticInterCondition_5 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Φ σ, ElimCondition_2 Φ s → ValuationCondition L t Φ s σ → 0 < (aMemB Ω s).asIdealEqP →
  ∃ c : ℝ, ∀ n : ℕ, integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s)) ≤
    n ^ 2 / 2 * ackBound L t s s σ + c * (n + 1)

def ValuationSubringCondition_13 : Prop := ∀ (F K : Type) [Field F] [Field K] (j : F →+* K) (V : ValuationSubring F),
  ∃ V' : ValuationSubring K, ∀ a, j a ∈ V' ↔ a ∈ V

def SpaceAnalyticAtCondition : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [IrreducibleSubmoduleCondition Ω F']
  (j : F →ₐ[Ω] F') (y : F), Transcendental Ω y → ∃ d : ℕ, 0 < d ∧ finrank Ω⟮j y⟯ F' = d * finrank Ω⟮y⟯ F ∧
    ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → (∀ Q, ∃ P, affineHeightImpl L (j ∘ s) t Q = affineHeightImpl L s t P) ∧
      ∀ (κ : Type) [Fintype κ] (s' : κ → F) σ, s' ≠ 0 → σ ≠ 0 →
        ackBound L t (j ∘ s') (j ∘ s) (j σ) = d * ackBound L t s' s σ

def SubTranscendentalCondition : Prop := ∀ (Ω K : Type) [Field Ω] [Field K] [Algebra Ω K] (x : K), ElimInrCondition Ω x → Nonempty (Sub Ω x) ∧
  (∀ C : Sub Ω x, Transcendental Ω C.y ∧ 0 < finrank Ω⟮C.y⟯ C.F) ∧ ∀ (C₁ C₂ : Sub Ω x) (T : Finset K),
    ∃ (C : Sub Ω x) (j₁ : C₁.F →ₐ[Ω] C.F) (j₂ : C₂.F →ₐ[Ω] C.F), (∀ a ∈ T, ∃ a', algebraMap C.F K a' = a) ∧
      (∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) ∧ ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a

def ArithmeticInterCondition_2 : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ T' T : EvenAevalIdentityValuationData K, ∃ r, SubUnivCondition L t x T'.1 T.1 r

def EffectiveFormOverCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ D : IsPrimeTrdegCondition K, EffectiveFormImpl L Ω D → ∃ (n : ℕ) (m : EvenAevalIdentityValuationData K → ℤ) (φ : K),
  0 < n ∧ (∀ T, (m T : ℚ) = n * D T) ∧ φ ≠ 0 ∧ ∀ V, Over L Ω V → ∀ a : D.support → K,
    (∀ T, a T ∈ T.1.1 ∧ a T ≠ 0 ∧ ∀ e ∈ T.1.1, e / a T ∈ V) → φ / ∏ T, a T ^ m T ∈ V

def IsFormCondition (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
    (IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ B, IsFormImpl L t x B → p L Ω K t x B

def ArithmeticInterCondition_4 : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t x B => ∀ D D', B D D' = B D' D

def SubFinrankCondition_2 : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → finrank Ω⟮C.y⟯ C.F * B (ringHomBound K t) (idealInclusion (algebraMap C.F K ∘ s)) = (aMemB Ω s).asIdealEqP

def SubAffineHeightCondition : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → ∀ a : ℝ, (∀ P, a ≤ affineHeightImpl L s t P) → ∀ D, EffectiveFormImpl L Ω D → a * B (ringHomBound K t) D ≤ B (idealInclusion (algebraMap C.F K ∘ s)) D

def PrimeAlgebraicNumbersPadicAlgClMul : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t x B => FinEffectiveFormFinsuppBundleData L t x B

def IsOpenAnalyticOnNhdCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl
def FamCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → FamImpl → ElimConditionEpsilonRangeCondition
def FamCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ElimConditionEpsilonRangeCondition → ElimConditionUnivSupCondition
def FamCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → FamImpl → ElimConditionEpsilonRangeCondition → ElimConditionUnivSupCondition → ArithmeticInterCondition_3
def ValuationConditionCondition_7 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ElimConditionEpsilonRangeCondition → ElimConditionUnivSupCondition → ArithmeticInterCondition_3 → NumberFieldAbelianVarietyCondition
def FamQuantitativeCondition_8 : Prop := SchemeBranchSmoothCurveIntegralData → PermEquivPermData
def FamQuantitativeCondition_6 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → PermEquivPermData → ArithmeticInterCondition
def FamQuantitativeCondition_7 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → FamImpl → ElimConditionEpsilonRangeCondition → ElimConditionUnivSupCondition → ArithmeticInterCondition → SumAevalIffCondition
def FamQuantitativeCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl → NumberFieldAbelianVarietyCondition → SumAevalIffCondition → QuantitativeImpl
def FamQuantitativeCondition : Prop := IdealBirationalCondition
def CharZeroIdealCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → FamImpl → ElimConditionEpsilonRangeCondition → CharZeroIntermediateFieldCondition
def FamQuantitativeCondition_9 : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl → IdealBirationalCondition → CharZeroIntermediateFieldCondition → MatrixIsSymmHermiteHermiteData
def FamQuantitativeCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl → ArithmeticInterCondition_3 → NumberFieldAbelianVarietyCondition → QuantitativeImpl → IdealBirationalCondition → CharZeroIntermediateFieldCondition → Indep
def FamIndepCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl → ArithmeticInterCondition_3 → NumberFieldAbelianVarietyCondition → PlaceIntegralIdentityCondition
def FamIndepCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl → ArithmeticInterCondition_3 → NumberFieldAbelianVarietyCondition → CharZeroIntermediateFieldCondition → MatrixIsSymmHermiteHermiteData → Indep → PlaceIntegralIdentityCondition → ElimConditionValuationCondition
def FamIndepCondition_5 : Prop := ValuationSubringCondition_13
def FamIndepCondition : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl → ValuationSubringCondition_13 → SpaceAnalyticAtCondition
def FamIndepCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → SubTranscendentalCondition
def FamIndepCondition_6 : Prop := FamImpl → IdealBirationalCondition → CharZeroIntermediateFieldCondition → Indep → SpaceAnalyticAtCondition → SubTranscendentalCondition → ArithmeticInterCondition_2
def IndepFamCondition_2 : Prop := EffectiveFormOverCondition
def IndepFamCondition : Prop := IdealBirationalCondition → CharZeroIntermediateFieldCondition → Indep → SubTranscendentalCondition → ArithmeticInterCondition_4
def FamQuantitativeCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → FamImpl → IdealBirationalCondition → CharZeroIntermediateFieldCondition → SubFinrankCondition_2
def FamQuantitativeCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → FamImpl → QuantitativeImpl → IdealBirationalCondition → CharZeroIntermediateFieldCondition → ValuationSubringCondition_13 → SpaceAnalyticAtCondition → SubTranscendentalCondition → EffectiveFormOverCondition → ArithmeticInterCondition_4 →
  SubFinrankCondition_2 → SubAffineHeightCondition
def FamCondition : Prop := SchemeBranchSmoothCurveIntegralData → FamImpl → NumberFieldAbelianVarietyCondition → IdealBirationalCondition → CharZeroIntermediateFieldCondition → ElimConditionValuationCondition → SubTranscendentalCondition → ArithmeticInterCondition_4 → SubFinrankCondition_2 → SubAffineHeightCondition → PrimeAlgebraicNumbersPadicAlgClMul

end Arithmetic.Parshin.Inter
