import P.CanonicalClassInequality.NodeLengthInequality.Loc

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

structure CramerGeneratesSolutionsGlobalData : Prop where
  k : SchemeBranchSmoothCurveIntegralData
  prodEqZero : UnderRingsCentreRedData
  gen : CharZeroIsHomogeneousCondition_2
  parInProof_16 : SubmoduleSpanCondition_30
  parInProof_17 : PrimesENNRealCondition
  logInProof : SubmoduleConditionMatrixCondition_2
  flags : SubmoduleConditionMatrixCondition
  triImpl : SubmoduleConditionMatrixCondition_3
  projectiveVarieties_2 : SubmoduleDetCondition
  parInProof_14 : GeneralPositionAlgebraMapCondition
  thin : SubmoduleConditionCondition_22
  flag : SubmoduleConditionSubmoduleCondition_2
  parInProof_10 : SubmoduleConditionBoundCondition
  twist : CharZeroInjectiveCondition
  parInProof_5 : GenusFrameCondition_2
  mean : CastMatrixCondition
  adapted : SubmoduleSpanCondition_12
  frames : LamFramesCondition_2
  parInProof_11 : LamFramesCondition_4
  span : Span
  ideal : CanonicalClassInequality.RangeBoundTopCondition
  parInProof_2 : LamFramesCondition
  arithmeticCondition_134 : ArithmeticCondition_114
  zeros : RangeBoundTopCondition_3
  parInProof_15 : MatrixDetCondition_16
  isDedekindDomainNeIsIntegral : IndepCondition
  closure : ValuationSubringIdealCondition_2
  repIdentity_3 : SubmoduleConditionCondition_25
  parInProof_9 : DistConditionCountCondition
  bounded : CanonicalClassInequality.BoundedDegreeImpl
  parInProof_6 : TailGtCountCondition
  glue : MaxCandidateOrderCondition
  elimExtend : TopIdentityGenusCondition
  idealIdentity_8 : CharZeroTrdegCondition
  aMemB : ValuationSubringIntermediateField
  parInProof_12 : AlgebraMapFinrankCondition_2
  parInProof_13 : FinrankAlgebraMapCondition
  vert : PrimeCondition_16

def LocLocalTensorTensorData : Prop := ArithmeticCondition_475 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ ω, (∀ β ∈ P, M.SubmoduleSubmoduleConditionCondition b β ω) →
  ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → ∃ k, SubgroupEquivBoxPminData b M P ω N k

def ArithmeticCondition_536 : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ ω N k, SubgroupEquivBoxPminData b M P ω N k →
  ∃ la, OrderTacticData b M P ω io la

def ContainsSpecialLinearTopCondition : Prop := ArithmeticCondition_475 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ N G (k : S.endInProof → ℕ), 0 < N → ContainsSpecialLinearImpl X M N G →
  (∀ β, k (S.topInProof β) = k β) → (∀ β, k β ≤ N) → ContainsSpecialLinearImpl X M (N * N) (G ^ N) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 → ∀ q : S.endInProof → F,
    (∀ β, q β = if β ∈ P ∨ S.topInProof β ∈ P then M.par β + ε * M.par (S.topInProof β) else 1) →
      TopSizeFinModelData M (fun β => G β ^ N * q β ^ k β) ∧ ∀ i, S.d i + 2 < arithmeticInProof_19 M (fun β => G β ^ N * q β ^ k β) i

def ParWidthFactorialBoundTestData {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)
    (P : Finset S.endInProof) (G : S.endInProof → F) (k : S.endInProof → ℕ) : Prop := TopSizeFinModelData M G ∧ (∀ β, 1 ≤ k β) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 →
  ∀ q : S.endInProof → F, (∀ β, q β = if β ∈ P ∨ S.topInProof β ∈ P then M.par β + ε * M.par (S.topInProof β) else 1) →
    TopSizeFinModelData M (fun β => G β * q β ^ k β) ∧ ∀ i, S.d i + 2 < arithmeticInProof_19 M (fun β => G β * q β ^ k β) i

def SubmoduleLiftCondition : Prop := ArithmeticCondition_475 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ G k, ParWidthFactorialBoundTestData M P G k →
  (∃ J : Finset F, ∀ β V, ContainsNodeRingAndRatio M P β V → J.sup V.valuation = V.valuation (G β * matrixLog M P β ^ k β)) ∧
  ∀ β₀, ∃ s : F, ∀ β V, ContainsNodeRingAndRatio M P β V →
    (s - if β = β₀ ∨ S.topInProof β = β₀ then G β₀ else 0) / (G β * matrixLog M P β ^ k β) ∈ V

def Lift : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G k, FramesImpl E M P io f lam →
  ParWidthFactorialBoundTestData M P G k → ∃ Γ : Finset (submoduleAddSubmonoid F ρ), ∀ β V, ContainsNodeRingAndRatio M P β V →
    (Γ.sup fun g => V.valuation g.2) = V.valuation (G β * matrixLog M P β ^ k β / M.gen E.X β) ∧
    ∀ g ∈ Γ, g - g.2 • (lam β, 1) ∈ aevalIdentity_2 V (G β * matrixLog M P β ^ k β)
      (insert ((matrixLog M P β ^ 2)⁻¹ • up F (natDegreeNeEval_2 P io (1 : Fin ρ → Ω) β)) (analyticAtIdentity F (1 : Fin ρ → Ω)))

def LamFramesCondition_5 : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G k ω la τ,
  FramesImpl E M P io f lam → ContainsSpecialLinearImpl E.X M n G → ParWidthFactorialBoundTestData M P G k → OrderTacticData b M P ω io la →
    ∃ d d', LamInsertRangeFillData E.X M P τ lam G k io la d d'

def LamFramesCondition_7 : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G (c : L) d,
  FramesImpl E M P io f lam → MatrixCondition_18 E b M (t - algebraMap L Ω c) lam → LamInsertRangeParData E.X M P (t - algebraMap L Ω c) lam G d →
    (∀ β ∈ P, b ((t - algebraMap L Ω c) * E.κ (io β)) ≤ M.v (S.topInProof β).1 (M.par β)) ∧
    ∀ β (V : ValuationSubring F), (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) →
      ((algebraMap Ω F (t - algebraMap L Ω c))⁻¹, 0) ∈ matrixIdentity_217 E d ∧
      matrixZMod E.κ (lam β, 1) ∈ aevalIdentity_2 V (M.gen E.X β) (matrixIdentity_217 E d)

def LamFramesCondition_6 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S →
      Finset S.endInProof → Ω → ℕ → ℕ → Finset (ExplicitConstantsFormCarrier Ω F ρ) → Finset (ExplicitConstantsFormCarrier Ω F ρ) → Prop) : Prop :=
  EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n N G k ω la (c : L) d d', FramesImpl E M P io f lam →
    ContainsSpecialLinearImpl E.X M n G → MatrixCondition_18 E b M (t - algebraMap L Ω c) lam → 0 < N → SubgroupEquivBoxPminData b M P ω N k → OrderTacticData b M P ω io la →
      LamInsertRangeFillData E.X M P (t - algebraMap L Ω c) lam G k io la d d' → p L Ω F t ρ r E ξ b S M P ω n N d d'

def ArithmeticCondition_489 : Prop := LamFramesCondition_6 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' => IntegralIdentityLogCondition E n d ∧ ExpBoundCondition d d ∧ ExpBoundCondition d d'

def TailGtAlgebraMapCondition_2 : Prop := LamFramesCondition_6 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  (∀ V, ValuationConditionConjCondition b V → AtTopMeasureCondition t E N b d d' V) ∧ ∃ c : L, ∀ v ∈ tailGt b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def DimCondition_5 : Prop := LamFramesCondition_6 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∀ y, dimInProof E.X b M P ω ξ ≤ y → MatrixTailGtCondition E b d (∑ β ∈ P, logLeNatAbs (b ω) ^ 2 / M.lengthInProof β) y

def CountCondition_3 : Prop := LamFramesCondition_6 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∃ μ 𝒱, CountImpl t E n b d μ 𝒱 (N ^ 2 * ∑ β ∈ P, logLeNatAbs (b ω) ^ 2 / M.lengthInProof β)

def SymMapSymSymMapData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n N (b : FieldPointAbsoluteValueStrictData L t) d d' y, ValuationCondition L t (E.subMemSubmodule m) n N b.1 d d' y →
    ValuationCondition L t E n N b.1 (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) (d'.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) y

def RulesCondition : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) P ω
  N G k y, ModelRangeBoundGenParData E.X b.1 M P → 0 < N → ContainsSpecialLinearImpl E.X M N G → SubgroupEquivBoxPminData b.1 M P ω N k → dimInProof E.X b.1 M P ω ξ ≤ y →
    ∃ d d', ValuationCondition L t E (N * N) N b.1 d d' y

def PhaseMapZeroEvenPhaseData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.DistCondition L t j → ∀ (b b' : FieldPointAbsoluteValueStrictData L t) n N d d' y,
  b.MatrixAlgCondition j.τ b' → ValuationCondition L t E n N b'.1 d d' y → ValuationCondition L t E n N b.1 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) (d'.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) y

def MonoFamIsClosedIInterData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : FieldPointAbsoluteValueStrictData L t) n N d d' e e' y,
  ValuationCondition L t E n N b.1 d d' y → d ⊆ e → d' ⊆ e' → (∀ i ∈ e, i ∈ d ∨ SubmoduleMvPolynomialCondition b.1 d i) → (∀ i ∈ e', ValuationSubringCondition_14 b.1 d' i) →
    ValuationCondition L t E n N b.1 e e' y

def UltrafilterTendstoAtTopRepData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : FieldPointAbsoluteValueStrictData L t) n N d d' y (c : Ω), c ≠ 0 →
  ValuationCondition L t E n N b.1 d d' y → ValuationCondition L t E n N b.1 (d.image (ExplicitConstantsFormCarrier.smImpl c)) (d'.image (ExplicitConstantsFormCarrier.smImpl c)) y

def MvPolynomialLenData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : FieldPointAbsoluteValueStrictData L t) n N d d', 0 < N →
  SubfieldWittVectorCondition L t E n N b₀.1 d d' → CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => SubfieldWittVectorCondition L t E n N b.1 d d' ∧ CanonicalClassInequality.SubfieldWittVectorCondition L t E n b.1 d

def BoundedDegreeImpl : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ b₁ : FieldPointAbsoluteValueStrictData L t) n N d d' e e',
  SubfieldWittVectorCondition L t E n N b₀.1 d d' → SubfieldWittVectorCondition L t E n N b₁.1 e e' → ∃ A : Finset Ω, ∀ (b : FieldPointAbsoluteValueStrictData L t) (c c' : Ω), c ≠ 0 →
    b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ e', ValuationSubringCondition_14 b.1 (d'.image (ExplicitConstantsFormCarrier.smImpl c)) (i.smImpl c')

def UniformImpl : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : FieldPointAbsoluteValueStrictData L t → ℝ) (ε : ℝ), SubmoduleColIdentityCondition φ →
  (∀ b, EtaleCoordinatesGenusCondition_2 L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : FieldPointAbsoluteValueStrictData L t → ℝ) (n N : ℕ), 0 < N ∧ SubmoduleColIdentityCondition y ∧
    eNNRealLeBall y ≤ eNNRealLeBall φ + ε ∧ ∀ b, ∃ d d', ValuationCondition L t E n N b.1 d d' (y b)

def NumberFieldFinrankCondition_13 : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : FieldPointAbsoluteValueStrictData L t → ℝ) n N, 0 < N → SubmoduleColIdentityCondition y →
  (∀ b, ∃ d d', ValuationCondition L t E n N b.1 d d' (y b)) → ∃ d d', ∀ b, ValuationCondition L t E n N b.1 d d' (y b)

def IntermediateFieldAlgebraicClosure : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (z : FieldPointAbsoluteValueStrictData L t → ℝ) (n : ℕ) d, SubmoduleColIdentityCondition z →
  IntegralIdentityLogCondition E n d → (∀ b, ∃ z' μ 𝒱, z' ≤ z b ∧ CountImpl t E n b.1 d μ 𝒱 z') →
    EvalGtNcardCondition L Ω (fun i : d => i.1.g.2) (FormsNcardCondition L t E d (n + 1) z) ∧ EvalGtNcardCondition L Ω (fun i : d => i.1.s) (FormsNcardCondition L t E d n 0) ∧
      EvalGtNcardCondition L Ω (fun q : E.l => q.1) (FormsNcardCondition L t E d 3 0)

def SpaceAnalyticAtCondition : Prop := AlgebraMapCondition_21 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n N d d', 0 < N →
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : FieldPointAbsoluteValueStrictData L t, SubfieldWittVectorCondition L t E n N b.1 d d') → ∀ (s : ℕ) (π : Matrix (Fin s) (Fin ρ) Ω) κ'
    (ν' : FieldPointAbsoluteValueStrictData L t → (Fin s → Ω) → ℝ≥0), SubmoduleSpanCondition_2 ν' (⊤ : Submodule Ω (Fin s → Ω)) →
    (∀ b, ∀ v ∈ tailGt b.1 d, ν' b (π *ᵥ v) ≤ 1) → κ' ᵥ* π = E.κ → AlgebraMapCondition_13 ν' κ' → EffectiveFormImpl L Ω (polynomialInProof_5 t K E d) ∧
      ∃ P G G' Ψ, submoduleInProof_22 A A' κ' ν' P G G' Ψ N (continuousGtFderiv K d) (algebraMapInProof t K E) ((1 / N : ℚ) • polynomialInProof_5 t K E d)

def LamCountableCondition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K],
  (∀ (ι : Type) [Fintype ι] (s : ι → K), MatrixCondition_6 (idealInclusion s)) ∧ (∀ D D' : IsPrimeTrdegCondition K, MatrixCondition_6 D → MatrixCondition_6 D' → MatrixCondition_6 (D + D')) ∧
  (∀ (q : ℚ) (D : IsPrimeTrdegCondition K), 0 ≤ q → MatrixCondition_6 D → MatrixCondition_6 (q • D)) ∧ ∀ D : IsPrimeTrdegCondition K, ∃ D', MatrixCondition_6 D' ∧ MatrixCondition_6 (D' - D)

def IsAlgClosedMatrixConditionCondition_2 : Prop := ∀ (K W : Type) [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W] (G₁ G₂ : Finset W)
  (D D₁ D₂ : IsPrimeTrdegCondition K), MatrixCondition_6 (D - D₁) → MatrixCondition_6 (D - D₂) → ∃ G : Finset W, ∀ V u u₁ lamSubmodule, GeneralPositionImpl D V u → GeneralPositionImpl D₁ V u₁ →
    GeneralPositionImpl D₂ V lamSubmodule → weierstrassPIdentity G V = aevalIdentity_2 V (u / u₁) G₁ ⊔ aevalIdentity_2 V (u / lamSubmodule) G₂

def SubTranscendentalCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationConstFilterParData L t x A A' → ∀ (r : ℕ) κ
  (ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0) P G G' Ψ N D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases Q, submoduleInProof_22 A A' κ ν P G G' Ψ N D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases → MatrixCondition_6 Q →
    MatrixCondition_6 (D - MatrixPderivGtNotAndCases + Q) → ∃ (H H' : _) (D' : _) (k : ℕ), submoduleInProof_7 A A' κ ν P H D' IsOpenIsConnectedCondition MatrixPderivGtNotAndCases ∧
      Sub L Ω H H' D' (D - MatrixPderivGtNotAndCases + Q + (k : ℚ) • ringHomBound K t)

def MatrixConditionMatrixCondition_5 : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ B, FinEffectiveFormFinsuppBundleData L t x B → (∀ D, MatrixCondition_6 D → EffectiveFormCondition L Ω B D) ∧
  ∀ (r : ℕ) (G G' : Finset (submoduleAddSubmonoid K (r + 1))) D D' (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) e M, Sub L Ω G G' D D' →
    CastSuccLastCondition ε e → BoundCondition L Ω G e M → EffectiveFormCondition L Ω B (M (Fin.last r).castSucc - D + D')

def PrimeCharPCondition_11 : Prop := SubmoduleCondition_62 fun L Ω K _ _ _ _ _ t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases => ∀ B z G' D', FinEffectiveFormFinsuppBundleData L t x B →
  LamLowDepData L t B (D' + MatrixPderivGtNotAndCases) IsOpenIsConnectedCondition MatrixPderivGtNotAndCases z → EffectiveFormCondition L Ω B D' → Sub L Ω G G' D D' →
  (∀ i, 0 ≤ polynomialIdentity_2 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B IsOpenIsConnectedCondition IsOpenIsConnectedCondition ≤ integralIdentity_2 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (ringHomBound K t) IsOpenIsConnectedCondition + 3 * z

def ValuationConditionCondition_6 : Prop := CramerGeneratesSolutionsGlobalData → LocLocalTensorTensorData
def LiftCondition_150 : Prop := CramerGeneratesSolutionsGlobalData → ArithmeticCondition_536
def NumberFieldBasisCondition : Prop := CramerGeneratesSolutionsGlobalData → ContainsSpecialLinearTopCondition
def LiftDimConditionCondition : Prop := CramerGeneratesSolutionsGlobalData → SubmoduleLiftCondition
def LiftConeConditionCondition : Prop := CramerGeneratesSolutionsGlobalData → Lift
def LiftDimConditionCondition_2 : Prop := CramerGeneratesSolutionsGlobalData → SubmoduleLiftCondition → Lift → LamFramesCondition_5
def DimConditionCountConditionCondition_4 : Prop := CramerGeneratesSolutionsGlobalData → LamFramesCondition_7
def DimConditionCountConditionCondition_2 : Prop := CramerGeneratesSolutionsGlobalData → ArithmeticCondition_489
def DimConditionCountConditionCondition_3 : Prop := CramerGeneratesSolutionsGlobalData → LamFramesCondition_7 → TailGtAlgebraMapCondition_2
def DimConditionCountConditionCondition : Prop := CramerGeneratesSolutionsGlobalData → DimCondition_5
def CountConditionBoundedDegreeCondition : Prop := CramerGeneratesSolutionsGlobalData → CountCondition_3
def ArithmeticCondition_104 : Prop := CramerGeneratesSolutionsGlobalData → SymMapSymSymMapData
def LocalCondition : Prop := CramerGeneratesSolutionsGlobalData → PhaseMapZeroEvenPhaseData
def BoundedDegreeRulesConditionCondition : Prop := CramerGeneratesSolutionsGlobalData → MonoFamIsClosedIInterData
def SubmoduleCoreCondition : Prop := CramerGeneratesSolutionsGlobalData → UltrafilterTendstoAtTopRepData
def ArithmeticCondition_43 : Prop := CramerGeneratesSolutionsGlobalData → MvPolynomialLenData
def BoundedDegreeCondition_4 : Prop := CramerGeneratesSolutionsGlobalData → BoundedDegreeImpl
def RulesConditionUniformCondition : Prop := CramerGeneratesSolutionsGlobalData → LocLocalTensorTensorData → RulesCondition → PhaseMapZeroEvenPhaseData → UniformImpl
def InterPositivityCondition : Prop := CramerGeneratesSolutionsGlobalData → PhaseMapZeroEvenPhaseData → MonoFamIsClosedIInterData → UltrafilterTendstoAtTopRepData → MvPolynomialLenData → BoundedDegreeImpl → NumberFieldFinrankCondition_13
def ArithmeticAbelianHeightsCondition_28 : Prop := CramerGeneratesSolutionsGlobalData → IntermediateFieldAlgebraicClosure
def FamIndepCondition : Prop := CramerGeneratesSolutionsGlobalData → SpaceAnalyticAtCondition
def LamConditionCondition_2 : Prop := LamCountableCondition
def AddCommMonoidCondition : Prop := IsAlgClosedMatrixConditionCondition_2
def FamIndepCondition_2 : Prop := CramerGeneratesSolutionsGlobalData → LamCountableCondition → IsAlgClosedMatrixConditionCondition_2 → SubTranscendentalCondition
def ArithmeticCondition_278 : Prop := CramerGeneratesSolutionsGlobalData → MatrixConditionMatrixCondition_5
def ArithmeticFixedDegreeCondition : Prop := CramerGeneratesSolutionsGlobalData → BasisSubmoduleCondition → BasisBoundConditionCondition → MatrixConditionMatrixCondition_5 → PrimeCharPCondition_11

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
