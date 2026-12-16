import P.CurvesOverFunctionFields.ChernInequality.ModelEpsilon

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def ArithmeticCondition_49 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → p L Ω t

def BGtIsAdmissibleSubData : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (K : Type) [Field K] [Algebra Ω K] (V : ValuationSubring K),
  (Over L Ω V ↔ ∃ b : FieldPointAbsoluteValueStrictData L t, ValuationConditionConjCondition b.1 V) ∧ ∀ b : FieldPointAbsoluteValueStrictData L t, ValuationConditionConjCondition b.1 V →
    (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1

def ValuationSubringAlgebraMapCondition_15 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b => ∀ V : ValuationSubring F,
  (∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1) → (∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) →
    ∃ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, (w f < 1 → f ∈ V) ∧ (f ∈ V → w f ≤ 1)

def CharZeroDerivationCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ x : PlaceImpl Ω F, (∀ f, f ∈ valuationSubringInProof_38 x b ↔ x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1) ∧ ValuationConditionConjCondition b (valuationSubringInProof_38 x b) ∧ ValuationConditionConjCondition b x.R ∧
    ∀ β, M.Over x β → ∀ a ∈ M.idealMvPowerSeries β, a ∈ valuationSubringInProof_38 x b ∧ a ∈ x.R) ∧
  ∀ β, (∀ f, f ∈ valuationSubringInProof_17 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.oneLeFinrank 0 (M.red β.1 f)) ∧ ValuationConditionConjCondition b (valuationSubringInProof_17 M β) ∧
    (∀ a, a ∈ M.idealMvPowerSeries β ↔ ∀ V, ValuationConditionConjCondition b V → (∀ a' ∈ M.idealMvPowerSeries β, a' ∈ V) → a ∈ V) ∧
    ∀ a ∈ M.idealMvPowerSeries β, a ∈ valuationSubringInProof_17 M β ∧ M.ev (S.topInProof β) a = M.ev β a ∧ (a⁻¹ ∈ valuationSubringInProof_17 M β → a⁻¹ ∈ M.idealMvPowerSeries β) ∧
      (M.ev β a ≠ 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ M.idealMvPowerSeries β)

def AlgebraMapCondition_3 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ V, ValuationConditionConjCondition b V → ∃ β, ∀ a ∈ M.idealMvPowerSeries β, a ∈ V

def OverValuationIdentityCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, TopSizeFinModelData M G →
  (∀ x β, M.Over x β → hdivImpl M G x = -x.valuationIdentity (G β)) ∧ (∀ β : S.endInProof, wittVectorIdeal M G β.1 β.2 = -M.idealInProof Ω β (G β) ∧
    wittVectorIdeal M G (S.topInProof β).1 (S.topInProof β).2 = -M.idealInProof Ω (S.topInProof β) (G β) ∧
    arithmeticInProof_21 M G β.1 = M.v β.1 (G β) ∧ arithmeticInProof_21 M G (S.topInProof β).1 = M.v (S.topInProof β).1 (G β)) ∧ (∀ i, arithmeticInProof_21 M G i ≠ 0) ∧
  (∀ φ, φ ∈ arithmeticInProof_51 M G ↔ φ ∈ pImpl Ω (hdivImpl M G) ∧ univSup_3 M G φ ≤ 1) ∧
  (∀ (c : Ω) φ, univSup_3 M G (c • φ) = b c * univSup_3 M G φ) ∧
  ∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairMatrixPrimData b (univSup_3 M G) W

def IdealCondition_4 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, TopSizeFinModelData M G → (hdivImpl M G).asIdealEqP = ∑ i, arithmeticInProof_19 M G i ∧
  (∀ φ, φ ≠ 0 → ∀ i, {P | M.idealInProof Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧ ∑ᶠ P, M.idealInProof Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = arithmeticInProof_19 M G i) ∧
  ∀ φ ∈ arithmeticInProof_51 M G, ∀ i, M.v i φ = arithmeticInProof_21 M G i → 0 ≤ arithmeticInProof_19 M G i

def ArithmeticCondition_204 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ f, f ≠ 0 → TopSizeFinModelData M (fun _ => f) ∧ hdivImpl M (fun _ => f) = -evalLePow Ω f ∧ ∀ i, arithmeticInProof_19 M (fun _ => f) i = 0) ∧
  ∀ G, TopSizeFinModelData M G → (∀ n : ℤ, TopSizeFinModelData M (G ^ n) ∧ hdivImpl M (G ^ n) = n • hdivImpl M G ∧
      ∀ i, wittVectorIdeal M (G ^ n) i = n • wittVectorIdeal M G i ∧ arithmeticInProof_19 M (G ^ n) i = n * arithmeticInProof_19 M G i ∧ arithmeticInProof_21 M (G ^ n) i = arithmeticInProof_21 M G i ^ n) ∧
    (∀ G', TopSizeFinModelData M G' → TopSizeFinModelData M (G * G') ∧ hdivImpl M (G * G') = hdivImpl M G + hdivImpl M G' ∧
      ∀ i, wittVectorIdeal M (G * G') i = wittVectorIdeal M G i + wittVectorIdeal M G' i ∧ arithmeticInProof_19 M (G * G') i = arithmeticInProof_19 M G i + arithmeticInProof_19 M G' i ∧
        arithmeticInProof_21 M (G * G') i = arithmeticInProof_21 M G i * arithmeticInProof_21 M G' i) ∧
    ∀ G', (∀ β, G' β ≠ 0 ∧ G' β / G β ∈ M.idealMvPowerSeries β ∧ G β / G' β ∈ M.idealMvPowerSeries β) → TopSizeFinModelData M G' ∧ hdivImpl M G' = hdivImpl M G ∧
      wittVectorIdeal M G' = wittVectorIdeal M G ∧ arithmeticInProof_21 M G' = arithmeticInProof_21 M G ∧ arithmeticInProof_51 M G' = arithmeticInProof_51 M G

def GenRangeBoundCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M =>
  (TopSizeFinModelData M (M.gen X)⁻¹ ∧ hdivImpl M (M.gen X)⁻¹ = X.K ∧
    ∀ i, arithmeticInProof_19 M (M.gen X)⁻¹ i = S.d i ∧ arithmeticInProof_21 M (M.gen X)⁻¹ i = M.v i (X.D (M.z i))) ∧
  ∀ E : EqnLocallyOpensToBaseData Ω F, (∀ x, E x ≠ 0 → M.sp x ∉ S.rangeBound) → ∃ G, TopSizeFinModelData M G ∧ hdivImpl M G = E ∧ wittVectorIdeal M G = M.push E ∧
    (∀ i, arithmeticInProof_21 M G i = 1) ∧ ∀ β ∈ S.rangeBound, G β = 1

def EndCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ (s : S.ι → Ω) (k : S.endInProof → ℤ) (G : S.endInProof → F),
  (∀ i, s i ≠ 0) → (∀ β ∈ S.rangeBound, logLeNatAbs (b (s (S.topInProof β).1)) - logLeNatAbs (b (s β.1)) = k β * M.lengthInProof β) →
  (∀ β, G β = s β.1 • if β ∈ S.rangeBound then M.par β ^ k β else 1) → TopSizeFinModelData M G ∧ hdivImpl M G = 0 ∧
    ∀ i, arithmeticInProof_21 M G i = b (s i) ∧ arithmeticInProof_19 M G i = -∑ β ∈ S.rangeBound with β.1 = i, k β

def CardCondition_21 : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (w : S.endInProof → ℚ) (e : S.ι → ℚ), S.submonoidMatrix →
  (∀ β ∈ S.rangeBound, 0 < w β ∧ w (S.topInProof β) = w β) → ∑ i, e i = 0 →
    ∃ h : S.ι → ℚ, ∀ i, ∑ β ∈ S.rangeBound with β.1 = i, w β * (h β.1 - h (S.topInProof β).1) = e i

def ArithmeticCondition_451 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ TopSizeFinModelData M G ∧ hdivImpl M G = 0 ∧ ∀ i, arithmeticInProof_19 M G i = n * e i) ∧
  ∀ (e : S.ι → ℤ) (c : ℤ), 0 ≤ e → e ≠ 0 → ∃ (n₀ : ℕ) (G : _), TopSizeFinModelData M G ∧ hdivImpl M G = 0 ∧
    ∀ n ≥ n₀, ∀ i, c ≤ n * e i + arithmeticInProof_19 M G i

def ValuationSubringFintyCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, TopSizeFinModelData M G → toAffinePoint_2 M G T →
  pImpl Ω (X.K - hdivImpl M G) = ⊥ ∧ ∀ h : S.ι → F, (∀ β, h β.1 / G β ∈ valuationSubringInProof_17 M β) →
    (∀ β ∈ S.rangeBound, M.ev β (h β.1 / G β) = M.ev (S.topInProof β) (h (S.topInProof β).1 / G β)) →
      ∃ φ ∈ arithmeticInProof_51 M G, ∀ i, M.v i (φ - h i) < arithmeticInProof_21 M G i

def TopPlaceCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, TopSizeFinModelData M G → toAffinePoint_2 M G T →
  ∀ h : S.endInProof → F, (∀ β, (h (S.topInProof β) - h β) / G β ∈ M.idealMvPowerSeries β) →
    (∀ i P P', M.v i (h ⟨i, P⟩ - h ⟨i, P'⟩) ≤ arithmeticInProof_21 M G i) → {x : PlaceImpl Ω F | ¬x.oneLeFinrank 0 (h (M.sp x))}.Finite →
      ∃ φ, ∀ β, (φ - h β) / G β ∈ M.idealMvPowerSeries β

def ExpSymSubmoduleValuationSubringData : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G (n : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) (a : S.endInProof → F),
  TopSizeFinModelData M G → (∀ i, 0 ≤ n i ∧ S.d i + (n i).asIdealEqP < arithmeticInProof_19 M G i) →
  (∀ β, a β / G β ∈ M.idealMvPowerSeries β ∧ a (S.topInProof β) = a β) → ∃ φ ∈ arithmeticInProof_51 M G,
    ∀ β : S.endInProof, β.2.oneLeFinrank (n β.1 β.2 + S.wittVectorRangeBound β.1 β.2) (M.red β.1 ((φ - a β) / G β))

def ProjectiveVarietiesCondition_9 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, TopSizeFinModelData M G → ∀ β,
  ((∀ i, S.d i + 1 < arithmeticInProof_19 M G i) → ∃ φ ∈ arithmeticInProof_51 M G, M.ev β (φ / G β) = 1) ∧
  ((∀ i, S.d i + 2 < arithmeticInProof_19 M G i) → ∃ φ ∈ arithmeticInProof_51 M G, β.2.valuationIdentity (M.red β.1 (φ / G β)) = 1 ∧
    (β ∈ S.rangeBound → (S.topInProof β).2.oneLeFinrank 2 (M.red (S.topInProof β).1 (φ / G β))))

def ValuationSubringSubalgebraCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ ψ : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition ψ → 0 < eNNRealLeBall ψ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ ψ b + logLeNatAbs (b.1 a)

def MaxSupCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) ∧
  eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) = -1 ∧
  ∀ φ : FieldPointAbsoluteValueStrictData L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → SubmoduleColIdentityCondition (fun b => logLeNatAbs (φ b)) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k

def SubmoduleMaxCondition_2 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V), SubmoduleSpanCondition_2 ν W → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset V, ∀ b,
    (∀ q ∈ A, q ∈ W ∧ ν b q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ W, ν b v ≤ max 1 (b.1 t) ^ k →
      ∃ c : V → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ A, c q • q

def UnivFilterCondition : Prop := ∀ (Ω K W : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup W] [Module K W] (G : Finset W)
  (w : W), (∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ weierstrassPIdentity G V) → ∃ A : Finset Ω,
    ∀ (V : ValuationSubring K) (c : K), c ∈ V → (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c • w ∈ weierstrassPIdentity G V

def GenusTrdegCondition_2 : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t => ∀ (C : MvPolynomialDenCondition L F t) (Φ : Finset F),
  (∃ C' : MvPolynomialDenCondition L F t, C'.X = C.X ∧ C.N.1 ≤ C'.N.1 ∧ ∀ γ, ∀ u ∈ Φ, C'.ρ γ u = u) ∧
  ∀ (b : FieldPointAbsoluteValueStrictData L t) w z, ContinuousOnPtsCondition b.1 w z → ∃ N : GenElimCondition L t, ∀ γ : Ω ≃ₐ[C.N.1] Ω, (∀ a ∈ N.1, γ a = a) →
    b.MatrixAlgCondition γ b → ∀ f, w (C.ρ γ f) = w f

def AlgebraMapLinearIndependentCondition : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t => ∀ (x : F) (r : ℕ) (e : Fin r → F),
  (∀ c, x ≠ algebraMap Ω F c) → LinearIndependent Ω e →
    CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ w, ContinuousOnPtsCondition b.1 w x → UnivSupCondition b.1 w e

def LocGeneralPositionCondition : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t => ∀ (C : MvPolynomialDenCondition L F t) (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0)
  (W : Submodule Ω F), (∀ b, PeriodPairMatrixPrimData b.1 (ν b) W) → (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b b', (∀ a ∈ N.1, γ a = a) → b.MatrixAlgCondition γ b' →
    ∀ φ ∈ W, C.ρ γ φ ∈ W → ν b' φ = ν b (C.ρ γ φ)) →
  CharZeroIsHomogeneousCondition (fun b => ∃ w, ContinuousOnPtsCondition b.1 w C.X.x ∧ ∀ φ ∈ W, ν b φ = w φ) → SubmoduleSpanCondition_2 ν W

def ArithmeticCondition_543 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ u, (∀ w, ContinuousOnPtsCondition b w u → ∃ i, M.v i = w) →
  ∀ β, u ∈ M.idealMvPowerSeries β ∨ u⁻¹ ∈ M.idealMvPowerSeries β

def EtaleCoordinatesCondition_19 : Prop := FrameCondition_4 fun L Ω F _ _ _ _ _ _ X b => ∀ Φ : Finset F, ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S),
  IdealMvPolynomialCutMoveData X b M ∧ SignIdentityWittVectorCondition M Φ ∧ ∀ u ∈ Φ, ∀ w, ContinuousOnPtsCondition b w u → ∃ i, M.v i = w

def FrameEtaleCoordinatesCondition_2 : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData X b.1 M ∧ SignIdentityWittVectorCondition M Φ ∧ Subsingleton S.ι ∧
    ∀ w, ContinuousOnPtsCondition b.1 w X.x ↔ ∃ i, M.v i = w

def NumberFieldEqnConditionCondition : Prop := OffDiagCondition fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  ∃ 𝒜 : GenIndexLocRedData L F t, UnivRelativeInequalityAtCondition 𝒜 X Φ

def ReadCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ B, FinEffectiveFormFinsuppBundleData L t x B → ∀ D N : IsPrimeTrdegCondition K,
  (∀ (N' : IsPrimeTrdegCondition K) (s : K), s ≠ 0 → (∀ V, Over L Ω V → ∃ u, GeneralPositionImpl N V u ∧ GeneralPositionImpl N' V (s * u)) → B D N = B D N') ∧
  ∀ ψ : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition ψ → (∀ b, ∃ c : Ω, logLeNatAbs (b.1 c) = -ψ b ∧ ∀ V, ValuationConditionConjCondition b.1 V → GeneralPositionImpl N V (algebraMap Ω K c)) →
    B D N = eNNRealLeBall ψ * B D (ringHomBound K t)

def IdealConditionCondition_7 : Prop := SchemeBranchSmoothCurveIntegralData → BGtIsAdmissibleSubData
def IdealConditionCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → ValuationSubringAlgebraMapCondition_15
def IdealConditionCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition
def ArithmeticCondition_110 : Prop := SchemeBranchSmoothCurveIntegralData → BGtIsAdmissibleSubData → ValuationSubringAlgebraMapCondition_15 → CharZeroDerivationCondition → AlgebraMapCondition_3
def IdealConditionEndConditionCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2
def IdealConditionEndConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → IdealCondition_4
def EndConditionCardConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → ArithmeticCondition_204
def EndConditionCardConditionCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → GenRangeBoundCondition
def EndConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → EndCondition
def CardConditionEndConditionCondition : Prop := CardCondition_21
def EndConditionCardConditionCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → ArithmeticCondition_204 → EndCondition → CardCondition_21 → ArithmeticCondition_451
def RegularCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → IdealCondition_4 → ArithmeticCondition_204 → ValuationSubringFintyCondition
def IdealConditionCondition_6 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → ValuationSubringFintyCondition → TopPlaceCondition
def CardConditionSchemeSettingCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → IdealCondition_4 → ValuationSubringFintyCondition → ExpSymSubmoduleValuationSubringData
def ArithmeticCondition_289 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → OverValuationIdentityCondition_2 → ExpSymSubmoduleValuationSubringData → ProjectiveVarietiesCondition_9
def ArithmeticConditionCondition_20 : Prop := SchemeBranchSmoothCurveIntegralData → ValuationSubringSubalgebraCondition
def ArithmeticConditionCondition_52 : Prop := SchemeBranchSmoothCurveIntegralData → MaxSupCondition
def ArithmeticConditionCondition_64 : Prop := SchemeBranchSmoothCurveIntegralData → MaxSupCondition → SubmoduleMaxCondition_2
def CardConditionDistConditionCondition : Prop := UnivFilterCondition
def ArithmeticConditionCondition_42 : Prop := SchemeBranchSmoothCurveIntegralData → GenusTrdegCondition_2
def ArithmeticConditionCondition_29 : Prop := SchemeBranchSmoothCurveIntegralData → AlgebraMapLinearIndependentCondition
def ReadConditionCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → AlgebraMapLinearIndependentCondition → LocGeneralPositionCondition
def ReadConditionCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroDerivationCondition → ArithmeticCondition_543
def ReadConditionCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → ArithmeticCondition_543 → EtaleCoordinatesCondition_19
def ReadConditionCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → AlgebraMapLinearIndependentCondition → ArithmeticCondition_543 → FrameEtaleCoordinatesCondition_2
def ArithmeticCondition_15 : Prop := SchemeBranchSmoothCurveIntegralData → GenusTrdegCondition_2 → EtaleCoordinatesCondition_19 → FrameEtaleCoordinatesCondition_2 → NumberFieldEqnConditionCondition
def ReadConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → BGtIsAdmissibleSubData → ValuationSubringSubalgebraCondition → MaxSupCondition → ReadCondition

end NodalReduction

structure UnderRingsCentreRedData : Prop where
  under : NodalReduction.BGtIsAdmissibleSubData
  rings : NodalReduction.CharZeroDerivationCondition
  centre : NodalReduction.AlgebraMapCondition_3
  one : NodalReduction.OverValuationIdentityCondition_2
  deg : NodalReduction.IdealCondition_4
  mul : NodalReduction.ArithmeticCondition_204
  integerInProof_3 : NodalReduction.GenRangeBoundCondition
  vertical : NodalReduction.EndCondition
  ioiExp : NodalReduction.ArithmeticCondition_451
  gEqInl : NodalReduction.ValuationSubringFintyCondition
  matrixLogMemV : NodalReduction.TopPlaceCondition
  matrixNeZero : NodalReduction.ExpSymSubmoduleValuationSubringData
  reduceInProof : NodalReduction.ProjectiveVarietiesCondition_9
  bijectiveKer : NodalReduction.ValuationSubringSubalgebraCondition
  redInProof_3 : NodalReduction.MaxSupCondition
  redInProof_6 : NodalReduction.SubmoduleMaxCondition_2
  cardBound : NodalReduction.UnivFilterCondition
  mvPolynomialCard : NodalReduction.GenusTrdegCondition_2
  redInProof_13 : NodalReduction.AlgebraMapLinearIndependentCondition
  existsMonicNatDegree : NodalReduction.LocGeneralPositionCondition
  arithmeticCondition_164 : NodalReduction.ArithmeticCondition_543
  redInProof_9 : NodalReduction.EtaleCoordinatesCondition_19
  redInProof_11 : NodalReduction.FrameEtaleCoordinatesCondition_2
  atlas : NodalReduction.NumberFieldEqnConditionCondition
  statement_eq_proof_type : NodalReduction.ReadCondition

end Arithmetic.Parshin
