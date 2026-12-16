import P.CurvesOverFunctionFields.PlacesAndReductionData.Count

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal Classical

def FrameCondition_4 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0), Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
    ElimInrCondition L t → ∀ (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t), p L Ω F X b.1

structure FintFieldAlgRedData.subsemiringDep {L : Type} [Field L] (S S' : FintFieldAlgRedData L) where
  π : S.ι ≃ S'.ι
  φ : ∀ i, S.K i ≃ₐ[L] S'.K (π i)

def FintFieldAlgRedData.subsemiringDep.colIdentity {L : Type} [Field L] {S S' : FintFieldAlgRedData L} (I : S.subsemiringDep S') (β : S.endInProof) : S'.endInProof :=
  ⟨I.π β.1, β.2.injectiveIdentity_2 ⟨(I.φ β.1).toRingEquiv, .refl L, (I.φ β.1).commutes⟩⟩

def FintFieldAlgRedData.val {L : Type} [Field L] (S : FintFieldAlgRedData L) (i : S.ι) : ℕ := (S.rangeBound.filter fun β => β.1 = i).card

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

namespace EtaleCoordinates
variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (b : Valuation Ω ℝ≥0)

def SubmoduleSubmoduleConditionCondition (β : S.endInProof) (ξ : Ω) : Prop := b ξ < 1 ∧ (β ∈ S.rangeBound → M.v (S.topInProof β).1 (M.par β) < b ξ)

def One (β : S.endInProof) (u : F) : Prop := (∀ x, M.Over x β → x.valuationIdentity u = 0 ∧ b (x.val u - 1) < 1) ∧
  ∀ β' ∈ ({β, S.topInProof β} : Set S.endInProof), M.v β'.1 u = 1 ∧ β'.2.oneLeFinrank 1 (M.red β'.1 u - 1)

def ParAlgebraMapCondition (β : S.endInProof) (c : Ω) (m : Valuation F ℝ≥0) : Prop :=
  ContinuousOnPtsCondition b m (M.par β / algebraMap Ω F c) ∧ ∀ a ∈ M.idealMvPowerSeries β, m a ≤ 1

def move {F' : Type} [Field F'] [Algebra Ω F'] (j : CommAlgebraMapNeTopData Ω F' F) : EtaleCoordinates Ω F' S where
  v i := (M.v i).comap j.σ.toRingHom
  red i f := M.red i (j.σ f)
  z i := j.σ.symm (M.z i)
  sp x := M.sp (x.injectiveIdentity_2 j)
  par β := j.σ.symm (M.par β)

end EtaleCoordinates

structure ValuationEtaleCoordinatesSlopePar (b : Valuation Ω ℝ≥0) {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) : Prop extends ValuationAlgebraMapInjRedData b M.toValuationRedRedData where
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.topInProof β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.valuationIdentity a = β.2.valuationIdentity (M.red β.1 (c • a)) +
      if β ∈ S.rangeBound then (S.topInProof β).2.valuationIdentity (M.red (S.topInProof β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.idealMvPowerSeries β ∧ β.2.valuationIdentity (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.rangeBound → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.topInProof β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.idealMvPowerSeries β, w a ≤ 1

theorem IdealMvPolynomialCutMoveData.pre {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (h : IdealMvPolynomialCutMoveData X b M) :
    ValuationEtaleCoordinatesSlopePar b M :=
  ⟨h.toValuationAlgebraMapInjRedData, h.slope, h.par, h.centre⟩

def FrameConditionEtaleCoordinates (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S → Prop) : Prop :=
  FrameCondition_4 fun L Ω F _ _ _ _ _ _ X b => ∀ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), ValuationEtaleCoordinatesSlopePar b M → p L Ω F X b S M

def GenusRangeBoundCondition_2 : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L),
  (∀ i, S.d i = 2 * genusImpl L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.wittVectorRangeBound i P = if ⟨i, P⟩ ∈ S.rangeBound then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.valuationIdentity (S.gen β) = (S.X β.1).K β.2 + S.wittVectorRangeBound β.1 β.2) ∧
  (∀ β ∈ S.rangeBound, S.val (S.topInProof β).1 = 2 → S.signIdentity β ∈ S.rangeBound ∧ S.signIdentity β ≠ β ∧ S.signIdentity (S.signIdentity β) = β ∧
    ∀ γ ∈ S.rangeBound, γ.1 = (S.topInProof β).1 ↔ γ = S.topInProof β ∨ γ = S.topInProof (S.signIdentity β)) ∧
  (S.GenusRangeBoundCondition → ∀ β ∈ S.rangeBound, (β ∈ S.topIdentity ↔ S.topInProof β ∉ S.topIdentity) ∧
    (β ∈ S.topIdentity → S.val (S.topInProof β).1 = 2 ∧ S.signIdentity β ∈ S.topIdentity)) ∧
  (∀ n E q, (∀ β ∈ S.rangeBound, E β.1 β.2 = 0) → (q ∈ S.mvPowerSeries_2 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.wittVectorRangeBound i + E i)) ∧ ∀ β ∈ S.rangeBound,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.topInProof β).2.val (q (S.topInProof β).1 * S.gen (S.topInProof β) ^ n))) ∧
  ∀ (S' : FintFieldAlgRedData L) (I : S.subsemiringDep S'), Function.Bijective I.colIdentity ∧ ((∀ β, I.colIdentity (S.topInProof β) = S'.topInProof (I.colIdentity β)) →
    (∀ β, I.colIdentity β ∈ S'.rangeBound ↔ β ∈ S.rangeBound) ∧ ∀ i, S'.d (I.π i) = S.d i ∧ S'.val (I.π i) = S.val i ∧
      genusImpl L (S'.K (I.π i)) = genusImpl L (S.K i))

def FrameConditionValuationCondition : Prop := FrameCondition_4 fun _ Ω F _ _ _ _ _ _ _ b => ∀ (w : Valuation F ℝ≥0) (z : F), ContinuousOnPtsCondition b w z →
  ∀ (s : Finset ℤ) (c : ℤ → Ω), w (∑ k ∈ s, c k • z ^ k) = s.sup fun k => b (c k)

def ArithmeticCarrier_5 : Prop := FrameConditionEtaleCoordinates fun L _ _ _ _ _ _ _ _ X b S M => ∀ i,
  (∀ f, M.v i f ≤ 1 → (∀ c, M.red i f ≠ algebraMap L (S.K i) c) →
    ContinuousOnPtsCondition b (M.v i) f ∧ M.v i (X.D f) = M.v i (X.D (M.z i))) ∧ ContinuousOnPtsCondition b (M.v i) (M.z i) ∧ X.D (M.z i) ≠ 0

def OverSpecOpensData : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ x, M.Over x β → M.SubmoduleSubmoduleConditionCondition b β (x.val (M.par β)) ∧ x.valuationIdentity (M.par β - algebraMap Ω F (x.val (M.par β))) = 1) ∧
  (∀ ξ, M.SubmoduleSubmoduleConditionCondition b β ξ → ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧ M.v β.1 (M.par β) = 1 ∧
  (β ∈ S.rangeBound → 0 < M.lengthInProof β ∧ M.lengthInProof (S.topInProof β) = M.lengthInProof β)

def MonomialOrderBasisCondition : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β a, a ≠ 0 →
  ∃ (e : Ω) (k : ℤ) (m : Ω →₀ ℤ) (u : F), e ≠ 0 ∧ (β ∉ S.rangeBound → k = 0) ∧ (∀ ξ ∈ m.support, M.SubmoduleSubmoduleConditionCondition b β ξ) ∧
    M.One b β u ∧ a = e • (M.par β ^ k * m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u) ∧
      ∀ x, M.Over x β → x.valuationIdentity a = m (x.val (M.par β))

def ArithmeticCondition : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β, (∃ A : Subring F, (A : Set F) = M.idealMvPowerSeries β) ∧
  ∀ a ∈ M.idealMvPowerSeries β, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ M.idealMvPowerSeries β, ∃ a'' ∈ M.idealMvPowerSeries β,
    a = algebraMap Ω F e + M.par β * a' + M.par (S.topInProof β) * a''

def RealRangeCondition : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β (w : Valuation F ℝ≥0),
  (∀ c, w (algebraMap Ω F c) = b c) → (∀ a ∈ M.idealMvPowerSeries β, w a ≤ 1) →
    w = M.v β.1 ∨ w = M.v (S.topInProof β).1 ∨ (w (M.par β) < 1 ∧ w (M.par (S.topInProof β)) < 1)

def NumberFieldSmoothCurveCondition_29 : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.SubmoduleSubmoduleConditionCondition b β c →
  ∃ m, M.ParAlgebraMapCondition b β c m ∧ ∀ c' m', b c' = b c → M.ParAlgebraMapCondition b β c' m' → m' = m

def RangeBoundOverCondition : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.rangeBound, ∀ a, (∀ x, M.Over x β → x.oneLeFinrank 0 a) →
  M.v β.1 a = 1 → logLeNatAbs (M.v (S.topInProof β).1 a) ≤ β.2.valuationIdentity (M.red β.1 a) * M.lengthInProof β ∧
    ∀ c m, M.SubmoduleSubmoduleConditionCondition b β c → M.ParAlgebraMapCondition b β c m → logLeNatAbs (m a) ≤ β.2.valuationIdentity (M.red β.1 a) * logLeNatAbs (b c)

def DegSubSummableDegData : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ _ S _ => ∑ i, S.d i = 2 * genusImpl Ω F - 2

def EtaleCoordinatesCondition_11 : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ X b _ M => IdealMvPolynomialCutMoveData X b M

def PhaseMapZeroEvenPhaseData : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [IrreducibleSubmoduleCondition Ω F']
  (j : CommAlgebraMapNeTopData Ω F' F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → ValuationEtaleCoordinatesSlopePar (b.comap j.τ.toRingHom) (M.move j)

def ArithmeticSubringConditionCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), ValuationEtaleCoordinatesSlopePar b M' →
  ∀ (j : CommAlgebraMapNeTopData Ω F F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → (∀ c, b (j.τ c) = b c) →
  ∀ π : S.ι ≃ S'.ι, (∀ i f, M'.v (π i) (j.σ f) = M.v i f) → ∃ I : S.subsemiringDep S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) (j.σ f) = I.φ i (M.red i f)) ∧ (∀ β, I.colIdentity (S.topInProof β) = S'.topInProof (I.colIdentity β)) ∧
    (∀ x β, M'.Over (x.injectiveIdentity_2 j) (I.colIdentity β) ↔ M.Over x β) ∧ (∀ β, M'.lengthInProof (I.colIdentity β) = M.lengthInProof β) ∧
    Function.Bijective I.colIdentity ∧
    ∀ β f, M.v β.1 f ≤ 1 → (I.colIdentity β).2.valuationIdentity (M'.red (I.colIdentity β).1 (j.σ f)) = β.2.valuationIdentity (M.red β.1 f)

def RangeBoundGenCondition_2 : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β ∈ S.rangeBound, M.gen X (S.topInProof β) = -M.gen X β ∧
  β.2.oneLeFinrank 1 (M.ratFuncEqTop X (-1) (M.gen X β) β.1 / S.gen β - 1)

def ValuationSubringFintyCondition : Prop := GenusFrameCondition fun _ _ _ _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ n ≥ (2 : ℤ), ∀ y ∈ S.mvPowerSeries_2 n 0,
  ∃ q ∈ X.R n 0, sSupInProof X n b q ≤ 1 ∧ M.ratFuncEqTop X n q = y

def MonotoneColIsModularLatticeData : Prop := GenusFrameCondition fun L _ _ _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, 0 < M.differentialEqAevalAeval β ∧
  ∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, M.mvPolynomialEqEval_2 X n β.1 q = 1 →
    (∀ P : PlaceImpl L (S.K β.1), ⟨β.1, P⟩ ∉ S.rangeBound → P.oneLeFinrank (-(n * (S.X β.1).K P)) (M.ratFuncEqTop X n q β.1)) ∧
    logLeNatAbs (M.mvPolynomialEqEval_2 X n (S.signIdentity β).1 q) ≤ β.2.valuationIdentity (M.ratFuncEqTop X n q β.1 * S.gen β ^ n) * M.differentialEqAevalAeval β ∧
    logLeNatAbs (sSupInProof X n b q) ≤ β.2.valuationIdentity (M.ratFuncEqTop X n q β.1 * S.gen β ^ n) * M.differentialEqAevalAeval β

structure SkelGaussSumVertexParData : Prop where
  skel : GenusRangeBoundCondition_2
  gaussSum : FrameConditionValuationCondition
  vertex : ArithmeticCarrier_5
  coord : OverSpecOpensData
  factor : MonomialOrderBasisCondition
  split : ArithmeticCondition
  inside : RealRangeCondition
  middle : NumberFieldSmoothCurveCondition_29
  parInProof_4 : RangeBoundOverCondition
  degree : DegSubSummableDegData
  fill : EtaleCoordinatesCondition_11
  move : PhaseMapZeroEvenPhaseData
  action : ArithmeticSubringConditionCondition_2
  parInProof : RangeBoundGenCondition_2
  gEqInl : ValuationSubringFintyCondition
  chains : MonotoneColIsModularLatticeData

end Arithmetic.FunctionFieldCurves
