import P.CurvesOverFunctionFields.PluriformReduction.CutOutInWeight

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

def ModelDominatesCondition : Prop := FrameConditionEtaleCoordinates fun _ _ F _ _ _ _ _ _ _ _ S M => ∀ (β γ : S.endInProof) (Z : Finset S.endInProof), γ ≠ β →
  γ ≠ S.topInProof β → ∃ a : F, (∀ i, M.v i a ≤ 1) ∧ (∀ δ, δ ∈ S.rangeBound ∨ δ ∈ Z ∨ δ = β ∨ δ = γ → a ∈ M.idealMvPowerSeries δ) ∧
    β.2.val (M.red β.1 a) = 0 ∧ γ.2.val (M.red γ.1 a) = 1

def EtaleCoordinatesSubsemiringDep : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b M' →
  ∀ π : S.ι ≃ S'.ι, (∀ i, M'.v (π i) = M.v i) → ∃ I : S.subsemiringDep S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) f = I.φ i (M.red i f)) ∧ ∃ e : S.endInProof ≃ S'.endInProof, ⇑e = I.colIdentity ∧ M.ValuationSubringIntComputablePred M' e

def ModelValuationSubringCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b M' →
  ∀ e, M.ValuationSubringIntComputablePred M' e → ∀ x, ∃ γ, M.Over x γ ∧ M'.Over x (e γ)

def CoeffFrameCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b M' →
  ∀ e, M.ValuationSubringIntComputablePred M' e → ∀ β, (∀ x, M'.Over x (e β) ↔ M.Over x β) ∧ e (S.topInProof β) = S'.topInProof (e β) ∧ M'.lengthInProof (e β) = M.lengthInProof β

def IsAlgClosedCharZeroCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (T : K),
  IntermediateField.adjoin L {T} = ⊤ → ∃ pt : Option L → PlaceImpl L K, DerivationPosLastInclusionData T pt

def AlgebraMapRedCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β c m, c ≠ 0 → M.SubmoduleSubmoduleConditionCondition b β c → M.ParAlgebraMapCondition b β c m →
  (∀ a ∈ M.idealMvPowerSeries β, m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1) ∧ (∀ i, m ≠ M.v i) ∧
  (∀ γ c', c' ≠ 0 → M.SubmoduleSubmoduleConditionCondition b γ c' → M.ParAlgebraMapCondition b γ c' m → γ = β ∨ γ = S.topInProof β) ∧
  (β ∈ S.rangeBound → logLeNatAbs (m (M.par (S.topInProof β))) = M.lengthInProof β - logLeNatAbs (b c))

def RangeBoundCutOutInWeightCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound, ∀ c, M.SubmoduleSubmoduleConditionCondition b β c →
  ∃ C : CutOutInWeightImpl L Ω F, SubalgebraEndTopIntIdemData b M β c C

def RangeBoundCutOutInWeightCondition_3 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound, ∀ c (C : CutOutInWeightImpl L Ω F),
  SubalgebraEndTopIntIdemData b M β c C → ∀ l a (e e₁ e₂ : Ω), C.m (e • a) = 1 → M.v β.1 (e₁ • a) = 1 → M.v (S.topInProof β).1 (e₂ • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β ∧ C.τ x = l), x.valuationIdentity a = (C.pt l).valuationIdentity (C.red (e • a)) +
      (if l = none then β.2.valuationIdentity (M.red β.1 (e₁ • a)) else 0) +
      if l = some 0 then (S.topInProof β).2.valuationIdentity (M.red (S.topInProof β).1 (e₂ • a)) else 0

def RangeBoundCutOutInWeightCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound, ∀ c (C : CutOutInWeightImpl L Ω F),
  SubalgebraEndTopIntIdemData b M β c C → ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.idealMvPowerSeries β, w a ≤ 1) →
    ∃ l, ∀ a, (∀ x, M.Over x β → C.τ x = l → x.oneLeFinrank 0 a) → C.m a ≤ 1 → (l = none → M.v β.1 a ≤ 1) →
      (l = some 0 → M.v (S.topInProof β).1 a ≤ 1) → w a ≤ 1

def RangeBoundValuationCondition : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound, ∀ c m, M.SubmoduleSubmoduleConditionCondition b β c → M.ParAlgebraMapCondition b β c m →
  ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.idealMvPowerSeries β, w a ≤ 1) → b c < w (M.par β) →
    ∀ a, (∀ x, M.Over x β → b c < b (x.val (M.par β)) → x.oneLeFinrank 0 a) → m a ≤ 1 → M.v β.1 a ≤ 1 → w a ≤ 1

def CutOutInWeightCondition_2 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : FintFieldAlgRedData L)
  (E : Finset S.endInProof) (C : E → CutOutInWeightImpl L Ω F), S.RangeBoundTopCondition_5 E → Nonempty (S.RingExpCharProveClosedDistance C)

def CutOutInWeightEtaleCoordinates : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (S : FintFieldAlgRedData L)
  (E : Finset S.endInProof) (C : E → CutOutInWeightImpl L Ω F), S.RangeBoundTopCondition_5 E → ∀ (I : S.RingExpCharProveClosedDistance C) (M : EtaleCoordinates Ω F S), ∃ sp p, EtaleCoordinatesCutOutInWeightData M I sp p

def CutOutInWeightTopPosCondition (r : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S → Prop) : Prop :=
  FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.endInProof) (c : S.endInProof → Ω) (C : E → CutOutInWeightImpl L Ω F) (I : S.RingExpCharProveClosedDistance C) sp p,
    S.RangeBoundTopCondition_5 E → (∀ e : E, SubalgebraEndTopIntIdemData b M e.1 (c e.1) (C e)) → EtaleCoordinatesCutOutInWeightData M I sp p → r L Ω F b I.topPos (M.isIntegralAdjoin I sp p)

def ArithmeticCondition_294 : Prop := CutOutInWeightTopPosCondition fun _ _ _ _ _ _ _ _ b _ M => ValuationAlgebraMapInjRedData b M.toValuationRedRedData ∧ M.AlgebraMapCondition_3 b
def ArithmeticCondition_211 : Prop := CutOutInWeightTopPosCondition fun _ _ _ _ _ _ _ _ _ _ M => M.SubgroupEquivBoxPminData
def ArithmeticCondition_270 : Prop := CutOutInWeightTopPosCondition fun _ _ _ _ _ _ _ _ b _ M => M.IdealIndRenameBindData b

def EtaleCoordinatesNewCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.endInProof) (c : S.endInProof → Ω), S.RangeBoundTopCondition_5 E →
  (∀ β ∈ E, M.SubmoduleSubmoduleConditionCondition b β (c β)) → ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S') (e : M.RankMatrixCondition M') (new : S.endInProof → S'.ι),
    ValuationEtaleCoordinatesSlopePar b M' ∧ EtaleCoordinatesNewAllNewData e E new ∧ ∀ β ∈ E, M.ParAlgebraMapCondition b β (c β) (M'.v (new β))

def EtaleCoordinatesNewCondition_2 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : FintFieldAlgRedData L)
  (M : EtaleCoordinates Ω F S) (M' : EtaleCoordinates Ω F S') (e : M.RankMatrixCondition M') E new, S.RangeBoundTopCondition_5 E → EtaleCoordinatesNewAllNewData e E new →
    (∀ i, S'.d (e.ι i) = S.d i) ∧ S'.n = S.n + E.card ∧ ∀ β ∈ E, S'.d (new β) = 0 ∧
      ∀ γ ∈ S'.rangeBound, γ.1 = new β ↔ γ = S'.topInProof (e.up β) ∨ γ = S'.topInProof (e.up (S.topInProof β))

def RangeBoundTopCondition_8 : Prop := FrameConditionEtaleCoordinates fun _ Ω _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.rangeBound, S.val (S.topInProof β).1 ≤ 2 →
  ∀ a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.signIdentity β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.DualNumberInProof (S.topInProof β).1 x), x.valuationIdentity a = β.2.valuationIdentity (M.red β.1 (c • a)) +
      if S.signIdentity β ≠ β then (S.signIdentity β).2.valuationIdentity (M.red (S.signIdentity β).1 (c' • a)) else 0

def RangeBoundTopCondition_11 : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.rangeBound, S.val (S.topInProof β).1 ≤ 2 → ∀ a,
  (∀ x, M.DualNumberInProof (S.topInProof β).1 x → x.oneLeFinrank 0 a) → M.v β.1 a ≤ 1 → M.v (S.signIdentity β).1 a ≤ 1 →
    ∀ γ : S.endInProof, γ.1 = (S.topInProof β).1 → a ∈ M.idealMvPowerSeries γ

def RangeBoundGenusCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound,
  (genusImpl L (S.K (S.topInProof β).1) = 0 → ∃ p, M.IndexMatrixCondition β p) ∧
    ∀ s s' : Ω, s ≠ 0 → s' ≠ 0 → ∃ G : F, M.v β.1 G = b s ∧ M.v (S.topInProof β).1 G = b s'

def RangeBoundTopCondition_7 : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound, S.val (S.topInProof β).1 = 2 →
  (S.signIdentity β).1 ≠ β.1 → ∃ (s : S.ι → Ω) (G : S.endInProof → F), (∀ i, s i ≠ 0) ∧ s β.1 = 1 ∧
    logLeNatAbs (b (s (S.signIdentity β).1)) = -M.differentialEqAevalAeval β ∧ (∀ γ ∈ S.rangeBound, G (S.topInProof γ) = G γ ∧ M.v γ.1 (G γ) = b (s γ.1)) ∧
    (∀ x, (M.Over x β → x.valuationIdentity (G β) = 0) ∧ (M.Over x (S.signIdentity β) → x.valuationIdentity (G (S.signIdentity β)) = 0)) ∧
    β.2.valuationIdentity (M.grpOver s G β) = -1 ∧ (S.topInProof β).2.valuationIdentity (M.grpOver s G (S.topInProof β)) = 1 ∧
    (S.topInProof (S.signIdentity β)).2.valuationIdentity (M.grpOver s G (S.topInProof (S.signIdentity β))) = -1 ∧ (S.signIdentity β).2.valuationIdentity (M.grpOver s G (S.signIdentity β)) = 1

def RangeBoundTopCondition_10 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound, S.val (S.topInProof β).1 = 2 →
  genusImpl L (S.K (S.topInProof β).1) = 0 → (S.signIdentity β).1 ≠ β.1 → ∃ (p p' : F) (c : Ω), M.IndexMatrixCondition β p ∧ M.IndexMatrixCondition (S.signIdentity β) p' ∧
    c ≠ 0 ∧ logLeNatAbs (b c) = M.differentialEqAevalAeval β ∧ p * p' = algebraMap Ω F c

def RangeBoundTopCondition_9 : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.SmallGenusMatrixNewData T → ∃ p : S.endInProof → F,
  ∀ β ∈ S.rangeBound, (S.topInProof β).1 ∈ T → M.IndexMatrixCondition β (p β) ∧ (S.signIdentity β ≠ β → ∃ c, c ≠ 0 ∧ b c < 1 ∧ logLeNatAbs (b c) = M.differentialEqAevalAeval β ∧
    p β * p (S.signIdentity β) = algebraMap Ω F c)

def TopToExtCondition_2 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : FintFieldAlgRedData L) (T : Set S.ι),
  S.SmallGenusMatrixNewData T → ∃ D : S.logSubIff T, (∀ i ∈ T, ∃ β, (S.topInProof (S.toExtInProof_4 T β)).1 = i) ∧ ∀ M : EtaleCoordinates Ω F S, ∃ sp, ∀ p β x,
    (M.endInProof_2 D sp p).Over x β ↔
      if (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T then M.DualNumberInProof (S.topInProof (S.toExtInProof_4 T β)).1 x else M.Over x (S.toExtInProof_4 T β)

def TopToExtCondition : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ T (D : S.logSubIff T) sp p, S.SmallGenusMatrixNewData T →
  (∀ i ∈ T, ∃ β, (S.topInProof (S.toExtInProof_4 T β)).1 = i) → (∀ β x, (M.endInProof_2 D sp p).Over x β ↔
    if (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T then M.DualNumberInProof (S.topInProof (S.toExtInProof_4 T β)).1 x else M.Over x (S.toExtInProof_4 T β)) →
      (M.endInProof_2 D sp p).SubgroupEquivBoxPminData ∧ (M.endInProof_2 D sp p).AlgebraMapCondition_3 b

def IsAlgebraicCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.SmallGenusMatrixNewData T →
  ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S') (e : M'.RankMatrixCondition M), ValuationEtaleCoordinatesSlopePar b M' ∧ (∀ i, i ∉ T ↔ ∃ i', e.ι i' = i) ∧
    S'.n + T.ncard = S.n ∧ (∀ β, e.up (S'.topInProof β) = S.next T (e.up β)) ∧
    ∀ β ∈ S'.rangeBound, M'.lengthInProof β = if (S.topInProof (e.up β)).1 ∈ T then M.differentialEqAevalAeval (e.up β) else M.lengthInProof (e.up β)

def SubDegLowFlagData : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound,
  (∃ c, c ≠ 0 ∧ 2 * logLeNatAbs (b c) = M.lengthInProof β) ∧ (∀ c, c ≠ 0 → 2 * logLeNatAbs (b c) = M.lengthInProof β → M.SubmoduleSubmoduleConditionCondition b β c) ∧
  (∀ m m', M.EtaleCoordinatesCondition_8 b β m → M.EtaleCoordinatesCondition_8 b β m' → m = m') ∧ ∀ m, M.EtaleCoordinatesCondition_8 b β m → M.EtaleCoordinatesCondition_8 b (S.topInProof β) m

def SubmoduleFinrankBoundCondition_2 : Prop := FrameConditionEtaleCoordinates fun L _ _ _ _ _ _ _ _ _ b S M => ∀ j, IntegralIdentityLogCondition L b j → M.IsAlgebraicInlIdentityCondition j →
  ∃ (π : Equiv.Perm S.ι) (ρ : Equiv.Perm S.endInProof), (∀ i, S.d (π i) = S.d i ∧ ∀ f, M.v (π i) (j.σ f) = M.v i f) ∧
    ∀ β, (ρ β).1 = π β.1 ∧ ρ (S.topInProof β) = S.topInProof (ρ β) ∧
      (β ∈ S.rangeBound → ∀ m m', M.EtaleCoordinatesCondition_8 b β m → M.EtaleCoordinatesCondition_8 b (ρ β) m' → ∀ f, m' (j.σ f) = m f)

def EtaleCoordinatesNewCondition_3 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ q : ℤ → Prop,
  ∃ (E : Finset S.endInProof) (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S') (e : M.RankMatrixCondition M') (new : S.endInProof → S'.ι), S.RangeBoundTopCondition_5 E ∧
    (∀ β ∈ S.rangeBound, β ∈ E ∨ S.topInProof β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.topInProof β).1)) ∧ ValuationEtaleCoordinatesSlopePar b M' ∧ EtaleCoordinatesNewAllNewData e E new ∧
      ∀ j, IntegralIdentityLogCondition L b j → M.IsAlgebraicInlIdentityCondition j → M'.IsAlgebraicInlIdentityCondition j

def CountImpl : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (E : Finset S.endInProof), S.submonoidMatrix → S.GenusCondition_4 → 0 < ∑ i, S.d i →
  S.RangeBoundTopCondition_5 E → E.Nonempty → (∀ β ∈ E, S.d β.1 = 0 ∧ S.d (S.topInProof β).1 = 0) →
    E.card < {i | ∃ β : S.endInProof, β.1 = i ∧ (β ∈ E ∨ S.topInProof β ∈ E)}.ncard

def AddSubgroupRealCondition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : FintFieldAlgRedData L)
  (M : EtaleCoordinates Ω F S) (M' : EtaleCoordinates Ω F S') (e : M.RankMatrixCondition M') E new, S.RangeBoundTopCondition_5 E → EtaleCoordinatesNewAllNewData e E new → S.GenusCondition_4 →
    (∀ β ∈ S.rangeBound, β ∈ E ∨ S.topInProof β ∈ E ↔ S.d β.1 = 0 ∧ S.d (S.topInProof β).1 = 0) →
      S'.SmallGenusMatrixNewData (e.ι '' {i | ∃ β : S.endInProof, β.1 = i ∧ (β ∈ E ∨ S.topInProof β ∈ E)})

def GenusConditionEtaleCoordinates_4 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ _ b S M => ¬S.GenusCondition_4 →
  ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b M' ∧ S'.n < S.n ∧ ∀ j, IntegralIdentityLogCondition L b j → M.IsAlgebraicInlIdentityCondition j → M'.IsAlgebraicInlIdentityCondition j

def GenusConditionRangeBoundCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ _ b S M => S.GenusCondition_4 →
  (∃ β ∈ S.rangeBound, S.d β.1 = 0 ∧ S.d (S.topInProof β).1 = 0) →
  ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b M' ∧ S'.n < S.n ∧ ∀ j, IntegralIdentityLogCondition L b j → M.IsAlgebraicInlIdentityCondition j → M'.IsAlgebraicInlIdentityCondition j

def PrimePullCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, ∀ η > 0,
  ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b M' ∧ ∃ β' ∈ S'.rangeBound, M'.v β'.1 = M.v β.1 ∧
    (∀ a, β'.2.valuationIdentity (M'.red β'.1 a) = β.2.valuationIdentity (M.red β.1 a)) ∧ M.differentialEqAevalAeval β - η ≤ M'.lengthInProof β' ∧ M'.lengthInProof β' ≤ M.differentialEqAevalAeval β

def BirationalLiftConditionCondition : Prop := GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition → ModelDominatesCondition
def GroundCoreConditionCondition_2 : Prop := GroundImpl → ValuationSubringOverCondition_2 → EtaleCoordinatesSubsemiringDep
def GroundCoreConditionCondition : Prop := GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition → ModelValuationSubringCondition
def FilterConditionFreeRingCondition : Prop := GroundImpl → ValuationSubringOverCondition_2 → ModelDominatesCondition → ModelValuationSubringCondition → CoeffFrameCondition
def CoreCondition_4 : Prop := GroundImpl → ValuationSubringOverCondition_2 → EtaleCoordinatesSubsemiringDep → CoeffFrameCondition → ArithmeticSubringConditionCondition_2
def UniformCondition : Prop := CardInjectiveSupportMonomialPrimes → IsAlgClosedCharZeroCondition
def GroundCondition_24 : Prop := GroundImpl → ValuationSubringOverCondition_2 → ModelDominatesCondition → AlgebraMapRedCondition_2
def GroundCondition_25 : Prop := GroundImpl → ValuationSubringOverCondition_2 → IsAlgClosedCharZeroCondition → AlgebraMapRedCondition_2 → RangeBoundCutOutInWeightCondition
def GroundCondition_20 : Prop := GroundImpl → ValuationSubringOverCondition_2 → AlgebraMapRedCondition_2 → RangeBoundCutOutInWeightCondition_3
def GroundCondition_18 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundValuationCondition
def GroundCondition_14 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundValuationCondition → RangeBoundCutOutInWeightCondition_2
def GroundCondition_19 : Prop := CutOutInWeightCondition_2
def GroundCondition_10 : Prop := CutOutInWeightEtaleCoordinates
def GroundCondition_27 : Prop := GroundImpl → ValuationSubringOverCondition_2 → AlgebraMapRedCondition_2 → RangeBoundCutOutInWeightCondition_2 → ArithmeticCondition_294
def GroundCondition_32 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundCutOutInWeightCondition_3 → ArithmeticCondition_211
def GroundCondition_5 : Prop := GroundImpl → ValuationSubringOverCondition_2 → ArithmeticCondition_270
def GroundCondition_21 : Prop := RangeBoundCutOutInWeightCondition → CutOutInWeightCondition_2 → CutOutInWeightEtaleCoordinates → ArithmeticCondition_294 → ArithmeticCondition_211 → ArithmeticCondition_270 → EtaleCoordinatesNewCondition
def GroundCondition_23 : Prop := GenusRangeBoundCondition_2 → EtaleCoordinatesNewCondition_2
def GroundCondition_7 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundTopCondition_8
def GroundCondition_22 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundTopCondition_11
def GroundCondition_12 : Prop := GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition → RangeBoundGenusCondition_2
def GroundCondition_8 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundGenusCondition_2 → RangeBoundTopCondition_7
def GroundCondition_28 : Prop := GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition → RangeBoundTopCondition_8 → RangeBoundTopCondition_7 → RangeBoundTopCondition_10
def GroundCondition_26 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundGenusCondition_2 → RangeBoundTopCondition_10 → RangeBoundTopCondition_9
def GroundCondition_6 : Prop := GenusRangeBoundCondition_2 → TopToExtCondition_2
def GroundCondition_31 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundTopCondition_8 → RangeBoundTopCondition_11 → TopToExtCondition
def CanonConditionSpanConditionCondition : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundTopCondition_9 → TopToExtCondition_2 → TopToExtCondition → IsAlgebraicCondition
def GroundCountCondition : Prop := GroundImpl → ValuationSubringOverCondition_2 → SubDegLowFlagData
def GroundCountCondition_2 : Prop := GroundImpl → ValuationSubringOverCondition_2 → ArithmeticSubringConditionCondition_2 → AlgebraMapRedCondition_2 → SubDegLowFlagData → SubmoduleFinrankBoundCondition_2
def CountCondition_2 : Prop := EtaleCoordinatesNewCondition → SubDegLowFlagData → SubmoduleFinrankBoundCondition_2 → EtaleCoordinatesNewCondition_3
def LiftCountCondition : Prop := GenusRangeBoundCondition_2 → CountImpl
def CountGroundCondition : Prop := GenusRangeBoundCondition_2 → AddSubgroupRealCondition
def CountGroundCondition_3 : Prop := ValuationSubringOverCondition_2 → MvPolynomialIsPreconnectedCondition → IsAlgebraicCondition → SubmoduleFinrankBoundCondition_2 → GenusConditionEtaleCoordinates_4
def CountGroundCondition_2 : Prop := ValuationSubringOverCondition_2 → MvPolynomialIsPreconnectedCondition → EtaleCoordinatesNewCondition_2 → IsAlgebraicCondition → SubmoduleFinrankBoundCondition_2 → EtaleCoordinatesNewCondition_3 → CountImpl → AddSubgroupRealCondition → GenusConditionRangeBoundCondition
def ArithmeticAbelianHeightsCondition_19 : Prop := ValuationSubringOverCondition_2 → GenusConditionEtaleCoordinates_2 → EtaleCoordinatesNewCondition_2 → EtaleCoordinatesNewCondition_3 → GenusConditionEtaleCoordinates_4 → GenusConditionRangeBoundCondition → GenusConditionEtaleCoordinates
def GroundCondition_29 : Prop := GroundImpl → ValuationSubringOverCondition_2 → AlgebraMapRedCondition_2 → EtaleCoordinatesNewCondition → EtaleCoordinatesNewCondition_2 → IsAlgebraicCondition → PrimePullCondition
def GroundCondition_11 : Prop := GroundImpl → ValuationSubringOverCondition_2 → SpaceContinuousOnCondition → PrimePullCondition → TopIdentityCondition

end Arithmetic.FunctionFieldCurves.SkelParTheory
