import P.CanonicalClassInequality.NodeLengthInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def GenusExtCondition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (_ : Ω)
    (ρ r : ℕ), Ext Ω F ρ r → (Fin ρ → F) → (Fin r → F →ₗ[Ω] Ω) → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω), ElimInrCondition L t →
    2 ≤ genusImpl Ω F → ∀ (ρ r : ℕ) (E : Ext Ω F ρ r) η ξ, E.Is L t η ξ → p L Ω F t ρ r E η ξ

def ArithmeticCondition_475 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S → Finset S.endInProof → Prop) : Prop :=
  GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, ModelRangeBoundGenParData X b M P → p L Ω F X b S M P

def EtaleCoordinatesCondition_17 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S →
      Finset S.endInProof → (S.endInProof → Fin ρ) → Prop) : Prop :=
  GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) P w io,
    ModelRangeBoundGenParData E.X b.1 M P → SubgroupSubalgebraCondition E.X b.1 M P η w io → p L Ω F t ρ r E ξ b.1 S M P io

def CharZeroInjectiveCondition : Prop := ArithmeticCondition_475 fun L Ω F _ _ _ _ _ _ X b S M P => (∀ i, 0 ≤ S.d i) ∧
  (∃ n₀, ∀ n ≥ n₀, ∃ G, ContainsSpecialLinearImpl X M n G) ∧ (S.rangeBound = ∅ → ∀ n ≥ 3, ∃ G, ContainsSpecialLinearImpl X M n G)

def CoeffFrameCondition : Prop := ArithmeticCondition_475 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ f : F,
  (∀ β, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.topInProof β).1 (f' / M.gen X β) ≤ 1 ∧
    ∀ y, M.Over y β → y.oneLeFinrank 0 ((f - f') / M.gen X β)) → ∀ β : S.endInProof, M.v β.1 (f / M.gen X β) ≤ 1

def GenusFrameCondition_2 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
  ElimInrCondition L t → 2 ≤ genusImpl Ω F → ∀ (X : Frame Ω F) l k, ValuationSubringValuationIdentity L t X l k → ∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S)
    P, ModelRangeBoundGenParData X b.1 M P → ∀ β (V : ValuationSubring F), (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) →
      l.sup V.valuation * V.valuation (M.gen X β) ^ 3 = max 1 (V.valuation (algebraMap Ω F t)) ^ k

def CastMatrixCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.rangeBound, ∀ c : Ω,
  M.par β * M.par (S.topInProof β) = algebraMap Ω F c → ∃ y y' : PlaceImpl Ω F, y ≠ y' ∧ M.Over y β ∧ M.Over y' β ∧
    (∀ y'', M.Over y'' β → y''.valuationIdentity (M.par β - M.par (S.topInProof β)) = if y'' = y ∨ y'' = y' then 1 else 0) ∧
    (∀ a ∈ M.idealMvPowerSeries β, (∃ a' ∈ M.idealMvPowerSeries β, ∃ a'' ∈ M.idealMvPowerSeries β, a = M.par β * a' + M.par (S.topInProof β) * a'') ↔
      b (y.val a + y'.val a) ≤ b c) ∧
    ∀ y'' ∈ ({y, y'} : Set _), ∀ a, y''.oneLeFinrank 0 a →
      2 * c * X.finrankBound y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.topInProof β)))) = y''.val a

def SubmoduleSpanCondition_12 : Prop := ArithmeticCondition_475 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ (ρ : ℕ) (η : Fin ρ → F),
  Submodule.span Ω (Set.range η) = X.R 2 0 → LinearIndependent Ω η →
    ∃ (m : Matrix (Fin ρ) (Fin ρ) Ω) (w : _) (io : _), m.det ≠ 0 ∧ SubgroupSubalgebraCondition X b M P (fun i => ∑ j, m i j • η j) w io

def PointsImpl : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∃ D : Finset (PlaceImpl Ω F),
  (∀ y ∈ D, M.sp y ∉ S.rangeBound) ∧ Set.InjOn M.sp D ∧ ∀ ψ : X.R 2 0 →ₗ[Ω] Ω, (∀ q, b (ψ q) ≤ sSupInProof X 2 b q.1) →
    ∃ c : PlaceImpl Ω F → Ω, (∀ y, b (c y) ≤ 1) ∧ ∀ q, ψ q = ∑ y ∈ D, c y * y.val (q.1 * M.gen X (M.sp y) ^ 2)

def LamFramesCondition_2 : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∃ f lam, FramesImpl E M P io f lam

def DerivationParCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), RedAlgebraMapMapAlgebraMapOnFunData d a →
  (∀ c, b (d c) ≤ b c) → (∃ f, ∀ β, M.v β.1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1 ∧
    M.v (S.topInProof β).1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1) ∧ ∀ β,
    (∀ y, M.Over y β → y.oneLeFinrank 0 ((a y.aevalIff_4 / X.D y.aevalIff_4 - a (M.par β) / X.D (M.par β)) / M.gen X β)) ∧
    ∀ o ∈ M.idealMvPowerSeries β, a o - a (M.par β) / X.D (M.par β) * X.D o ∈ M.idealMvPowerSeries β ∧ M.gen X β * X.D o ∈ M.idealMvPowerSeries β

def LamFramesCondition_4 : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, FramesImpl E M P io f lam →
  ∃ c : L, MatrixCondition_18 E b M (t - algebraMap L Ω c) lam

def Span : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, TopSizeFinModelData M G → (∀ i, S.d i + 2 < arithmeticInProof_19 M G i) →
  ∃ s : Finset F, (∀ a ∈ s, a ∈ arithmeticInProof_51 M G) ∧ ∀ β, ∃ a ∈ s, a ≠ 0 ∧ G β / a ∈ M.idealMvPowerSeries β ∧ (β ∉ S.rangeBound → ∃ a' ∈ s,
    X.D (a' / a) ≠ 0 ∧ M.gen X β * X.D (a' / a) ∈ M.idealMvPowerSeries β ∧ (M.gen X β * X.D (a' / a))⁻¹ ∈ M.idealMvPowerSeries β)

def RangeBoundTopCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.rangeBound, ∀ ω : F, ω = 1 ∨ ω = -1 → ∀ q : S.endInProof → F,
  (∀ β, q β = if β ∈ P ∨ S.topInProof β ∈ P then M.par β + ω * M.par (S.topInProof β) else 1) →
    TopSizeFinModelData M q ∧ ∀ i, -(S.val i : ℤ) ≤ arithmeticInProof_19 M q i

def LamFramesCondition_3 : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, FramesImpl E M P io f lam →
  ∀ n G, ContainsSpecialLinearImpl E.X M n G → ∀ (σ : F) (a a' : S.endInProof → F), (∀ β, a β ∈ M.idealMvPowerSeries β ∧ a' β ∈ M.idealMvPowerSeries β ∧
    σ = G β * (a β * (matrixLog M P β / M.gen E.X β) + a' β * (matrixLog M P (S.topInProof β) / M.gen E.X (S.topInProof β)))) →
      ∃ w, ∀ β, CardSubmoduleCondition_3 E.X M P lam G β (w, σ) (a β) (a' β)

def LamFramesCondition : Prop := EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, FramesImpl E M P io f lam →
  ∀ n G, ContainsSpecialLinearImpl E.X M n G → ∀ τ, ∃ d, LamInsertRangeParData E.X M P τ lam G d

def LamFramesCondition_8 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S →
      Finset S.endInProof → ℕ → Finset (ExplicitConstantsFormCarrier Ω F ρ) → Prop) : Prop :=
  EtaleCoordinatesCondition_17 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G (c : L) d, FramesImpl E M P io f lam → ContainsSpecialLinearImpl E.X M n G →
    MatrixCondition_18 E b M (t - algebraMap L Ω c) lam → LamInsertRangeParData E.X M P (t - algebraMap L Ω c) lam G d →
      p L Ω F t ρ r E ξ b S M P n d

def ArithmeticCondition_114 : Prop := LamFramesCondition_8 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => IntegralIdentityLogCondition E n d

def ArithmeticCondition_223 : Prop := LamFramesCondition_8 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, ValuationConditionConjCondition b V → AtTopMeasureCondition t E b d V

def ArithmeticCondition_156 : Prop := LamFramesCondition_8 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, ValuationConditionConjCondition b V → MatrixZModSubmoduleCondition E d V

def TailGtAlgebraMapCondition : Prop := LamFramesCondition_8 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  (∃ c : L, ∀ v ∈ tailGt b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) ∧
    ∀ y, dimInProof E.X b M P ξ ≤ y → MatrixTailGtCondition E b d (∑ β ∈ P, M.lengthInProof β) y

def RangeBoundTopCondition_3 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.rangeBound, ∀ (n : ℤ) (k : ℕ) (q : F) (G : S.endInProof → F),
  q ∈ X.R n 0 → q ≠ 0 → (∀ β, β ∈ P ∨ S.topInProof β ∈ P → G β ≠ 0 ∧ G (S.topInProof β) / G β ∈ M.idealMvPowerSeries β ∧
    (∀ y, M.Over y β → y.valuationIdentity (G β) = -(n * X.K y)) ∧
    (valuationSubringInProof_17 M β).valuation q = (valuationSubringInProof_17 M β).valuation (G β * M.par β ^ k)) →
      sumInProof_4 X (fun y => ∑ β ∈ P with M.Over y β, M.lengthInProof β / 2) n q ≤ k * ∑ β ∈ P, M.lengthInProof β

def CountCondition : Prop := LamFramesCondition_8 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  ∃ μ 𝒱, CountImpl t E n b d μ 𝒱 (∑ β ∈ P, M.lengthInProof β)

def MatrixDetCondition_16 : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  (E.subMemSubmodule m).Is L t (fun i => ∑ j, m i j • η j) ξ

def SymMapSymSymMapData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n (b : FieldPointAbsoluteValueStrictData L t) d y, ValuationCondition L t (E.subMemSubmodule m) n b.1 d y → ValuationCondition L t E n b.1 (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) y

def RulesCondition : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) P n G
  y, ModelRangeBoundGenParData E.X b.1 M P → ContainsSpecialLinearImpl E.X M n G → dimInProof E.X b.1 M P ξ ≤ y → ∃ d, ValuationCondition L t E n b.1 d y

def FinrankConditionCutOutInWeight_2 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroInjectiveCondition
def FilterConditionFreeRingCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroInjectiveCondition → CoeffFrameCondition
def PointsCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → GenusFrameCondition_2
def PointsCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CastMatrixCondition
def PointsCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CastMatrixCondition → SubmoduleSpanCondition_12
def PointsSpanCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → PointsImpl
def PointsSpanCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CastMatrixCondition → PointsImpl → LamFramesCondition_2
def SpanCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → DerivationParCondition
def SpanCondition_8 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CoeffFrameCondition → DerivationParCondition → LamFramesCondition_4
def FactorialConditionMonicCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → DerivationParCondition → Span
def SpanCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → RangeBoundTopCondition
def SpanCondition_9 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → LamFramesCondition_3
def SpanCondition_7 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroInjectiveCondition → Span → RangeBoundTopCondition → LamFramesCondition_3 → LamFramesCondition
def CountConditionCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → GenusFrameCondition_2 → ArithmeticCondition_114
def CountConditionCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → GenusFrameCondition_2 → ArithmeticCondition_223
def CountConditionCondition_6 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ArithmeticCondition_156
def CountConditionCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → TailGtAlgebraMapCondition
def CountConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → RangeBoundTopCondition_3
def CountConditionCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → GenusFrameCondition_2 → RangeBoundTopCondition_3 → CountCondition
def ArithmeticCondition_317 : Prop := SchemeBranchSmoothCurveIntegralData → MatrixDetCondition_16
def ArithmeticCondition_104 : Prop := SchemeBranchSmoothCurveIntegralData → SymMapSymSymMapData

theorem rulesCondition (h1 : SubmoduleSpanCondition_12) (h2 : LamFramesCondition_2) (h3 : LamFramesCondition_4) (h4 : LamFramesCondition) (h5 : ArithmeticCondition_114)
    (h6Impl : ArithmeticCondition_223) (h7 : ArithmeticCondition_156) (h8Impl : TailGtAlgebraMapCondition) (h9Impl : CountCondition) (h10Impl : MatrixDetCondition_16) (h11Impl : SymMapSymSymMapData) :
    RulesCondition := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P n G y hP hG hy
  obtain ⟨m, w, io, hm, hA⟩ := h1 L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have hEImpl := h10Impl L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := h2 L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA
  obtain ⟨c, hc⟩ := h3 L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA f lam hF
  obtain ⟨d, hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA f lam hF n G hG (t - algebraMap L Ω c)
  have k : ∀ {p}, LamFramesCondition_8 p → p L Ω F t ρ r (E.subMemSubmodule m) ξ b.1 S M P n d :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA f lam n G c d hF hG hc hd
  obtain ⟨μ, 𝒱, hμ⟩ := k h9Impl
  exact ⟨_, h11Impl L Ω F t hB hg ρ r E η ξ hE m hm n b d y
    ⟨⟨k h5, k h6Impl, k h7, (k h8Impl).1⟩, _, μ, 𝒱, (k h8Impl).2 y hy, hμ⟩⟩

end Arithmetic.Parshin.CanonicalClassInequality
