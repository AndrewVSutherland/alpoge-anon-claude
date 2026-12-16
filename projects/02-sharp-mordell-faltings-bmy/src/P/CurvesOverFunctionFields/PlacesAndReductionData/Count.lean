import P.CurvesOverFunctionFields.PlacesAndReductionData.DisjointUnion
import P.CurvesOverFunctionFields.PlacesAndReductionData.NormValuationMeanVData
import P.CurvesOverFunctionFields.PlacesAndReductionData.GenusLogBoundCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module IntermediateField
open scoped NNReal Classical

def GenusCondition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
    MvPolynomialDenCondition L F t → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
    ElimInrCondition L t → 2 ≤ genusImpl Ω F → ∀ C : MvPolynomialDenCondition L F t, p L Ω F t C

def GenusFrameCondition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
    ElimInrCondition L t → 2 ≤ genusImpl Ω F → ∀ (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S),
      IdealMvPolynomialCutMoveData X b.1 M → p L Ω F X b.1 S M

def GenusConditionEtaleCoordinates_2 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C =>
  (∀ b, ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M ∧ C.DifferentiableOnIccCondition b M) ∧ CharZeroIsHomogeneousCondition C.ValuationCondition ∧
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M ∧ ∀ i, ContinuousOnPtsCondition b.1 (M.v i) C.X.x

def MvPolynomialIsPreconnectedCondition : Prop := GenusFrameCondition fun _ _ _ _ _ _ _ _ _ _ _ S _ => S.submonoidMatrix

def ValuationDerivationCondition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
  ElimInrCondition L t → ∀ (b : FieldPointAbsoluteValueStrictData L t) (w : Valuation F ℝ≥0) (z : F), ContinuousOnPtsCondition b.1 w z → (∀ f, ∃ c, w f = b.1 c) ∧
    (∀ a : Derivation ℤ F F, (∀ c, w (a (algebraMap Ω F c)) ≤ b.1 c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f) ∧
    (∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairMatrixPrimData b.1 w W) ∧
    ∃ (S : FintFieldAlgRedData L) (V : ValuationRedRedData F S), ValuationAlgebraMapInjRedData b.1 V ∧ ∀ i, V.v i = w ∧ V.z i = z

def GenusConditionEtaleCoordinates : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ _ C =>
  ∀ b, ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M ∧ S.GenusRangeBoundCondition ∧ C.DifferentiableOnIccCondition b M

def TopIdentityCondition : Prop := GenusFrameCondition fun _ _ _ _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, ∀ η > 0,
  ∃ m x y c A, FrameValuationEtaleCoordinatesRed X b M β η m x y c A

def SubgroupCoreConditionCondition : Prop := GenusFrameCondition fun L Ω _ _ _ _ _ _ _ X b S M =>
  (∀ i f, M.v i f ≤ 1 → M.ratFuncEqTop X 1 (X.D f) i = (S.X i).D (M.red i f)) ∧
  (∀ β x, M.Over x β → x.valuationIdentity (M.gen X β) = X.K x) ∧
  (∀ β, M.mvPolynomialEqEval_2 X (-1) β.1 (M.gen X β) = 1 ∧ M.mvPolynomialEqEval_2 X (-1) (S.topInProof β).1 (M.gen X β) = 1 ∧
    β.2.valuationIdentity (M.ratFuncEqTop X (-1) (M.gen X β) β.1 / S.gen β) = 0) ∧
  (∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, sSupInProof X n b q = Finset.univ.sup fun i => M.mvPolynomialEqEval_2 X n i q) ∧
  (∀ (n : ℤ) (E : EqnLocallyOpensToBaseData Ω _), (∀ x, E x ≠ 0 → M.sp x ∉ S.rangeBound) →
    (∀ q ∈ X.R n E, (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) → M.ratFuncEqTop X n q ∈ S.mvPowerSeries_2 n (M.push E)) ∧
    (finrank L (S.mvPowerSeries_2 n (M.push E)) ≤ finrank Ω (X.R n E) →
      ∀ y ∈ S.mvPowerSeries_2 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) ∧ M.ratFuncEqTop X n q = y))

def RangeBoundGenusCondition : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (n : ℤ) (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) (T : Set S.ι),
  (∀ β ∈ S.rangeBound, E β.1 β.2 = 0) → (∀ i ∈ T, S.d i = 0 ∧ genusImpl L (S.K i) = 0 ∧ 0 ≤ (E i).asIdealEqP) →
  (∀ β ∈ S.rangeBound, β.1 ∈ T → (S.topInProof β).1 ∉ T) → (∀ i ∉ T, 0 < (n - 1) * S.d i + (E i).asIdealEqP) →
    Module.Finite L (S.mvPowerSeries_2 n E) ∧ 2 * (finrank L (S.mvPowerSeries_2 n E) : ℤ) = ∑ i, ((2 * n - 1) * S.d i + 2 * (E i).asIdealEqP)

def GenusConditionSubmoduleCondition : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (2 : ℤ),
  SubmoduleSpanCondition_2 (C.ν n) (C.X.R n 0) ∧ SubmoduleSpanCondition_2 (C.hat n) (C.X.R n 0) ∧
  (∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ LinearIndependent Ω e ∧
    (∀ γ i, C.ρ γ (e i) = e i) ∧ AlgOfSizeQuotOfSizeCondition C.N (C.ν n) e ∧ AlgOfSizeQuotOfSizeCondition C.N (C.hat n) e) ∧
  (∀ b, ∀ q ∈ C.X.R n 0, C.ν n b q ≤ C.hat n b q ∧
    ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c)) ∧
  ∀ n' ≥ (2 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0,
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q' ∧ C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def FrameDerivationCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F),
  (∀ (d : Derivation ℤ Ω Ω) (f : F), ∃! a : Derivation ℤ F F, RedAlgebraMapMapAlgebraMapOnFunData d a ∧ a X.x = f) ∧
  ∃ θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω, (∀ d a, RedAlgebraMapMapAlgebraMapOnFunData d a → ∀ q : X.R 2 0, flipCondition X a q = θ d q) ∧
    (∀ d, θ d = 0 ↔ ∃ a, RedAlgebraMapMapAlgebraMapOnFunData d a ∧ ∀ P : PlaceImpl Ω F, P.oneLeFinrank 0 (a P.aevalIff_4)) ∧
    (DerivationCondition_5 X → ∀ y : PlaceImpl Ω F, ∃ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), RedAlgebraMapMapAlgebraMapOnFunData d a ∧ y.valuationIdentity (a y.aevalIff_4) = -1 ∧
      ∀ P : PlaceImpl Ω F, P ≠ y → P.oneLeFinrank 0 (a P.aevalIff_4)) ∧
    ∀ (j : F ≃+* F) (σ : Ω ≃+* Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ d d' : Derivation ℤ Ω Ω,
      (∀ c, d' (σ c) = σ (d c)) → ∀ q q' : X.R 2 0, q'.1 = j q.1 * X.D (j X.x) ^ 2 → θ d' q' = σ (θ d q)

def GenusConditionDerivationCondition : Prop := GenusCondition fun L Ω _ _ _ _ _ _ _ _ C => ∀ b (d : Derivation ℤ Ω Ω) a, RedAlgebraMapMapAlgebraMapOnFunData d a →
  ((∀ c, b.1 (d c) ≤ b.1 c) ∨
    (C.ValuationCondition b ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (d c) ≤ 1)) →
    ∀ q ∈ C.X.R 2 0, b.1 (flipCondition C.X a q) ≤ C.ν 2 b q

def DerivativeCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (b : FieldPointAbsoluteValueStrictData L t) (d : Derivation ℤ Ω Ω) (u : Ω), (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
    u ≠ 0 → b.1 u < 1 → b.1 (d u) ≤ b.1 u → (∀ c, b.1 (d c) ≤ b.1 c) ∧
      ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → ∀ c, c ≠ 0 →
        ∃ ρ : ℚ, logLeNatAbs (b.1 c) = ρ * logLeNatAbs (b.1 u) ∧ b.1 (d c / c - ρ) < 1)

def GenusConditionDeltaCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C =>
  SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => delta L C.X b.1) ∧
  (∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M → S.GenusRangeBoundCondition → delta L C.X b.1 = M.disjointUnionImpl) ∧
  ∀ n ≥ (2 : ℤ), integralIdentity_2 (C.ν n) (C.X.R n 0) = C.la + n * (n - 1) / 2 * C.isNonarchimedeanFactorial

def PositivityImpl : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => 0 ≤ C.isNonarchimedeanFactorial ∧ 0 ≤ C.existsFderivContDiff ∧
  (∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), FinrankIntegralIdentityCondition (C.ν n) (C.X.R n 0) (ε * n + c)) ∧
  ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, q ≠ 0 → (2 * genusImpl Ω F - 2) * arithmeticInProof_9 (C.ν n) q ≤ n * C.isNonarchimedeanFactorial

def EtaleCoordinatesTopIdentityCondition (L : Type) {Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F)
    (b : Valuation Ω ℝ≥0) (p : ℝ) : Prop := ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData X b M ∧ S.GenusRangeBoundCondition ∧
  ((∃ τ : S.endInProof → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.topIdentity with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.topIdentity, (2 * τ β - τ β ^ 2) * M.differentialEqAevalAeval β / 2) ∨
  ∃ β ∈ S.topIdentity, genusImpl L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * M.differentialEqAevalAeval β)

def SubgroupEquivBoxPminData : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => 10 ^ 12 ≤ genusImpl Ω F → DerivationCondition_5 C.X →
  ∀ p : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition p → (∀ b, EtaleCoordinatesTopIdentityCondition L C.X b.1 (p b)) → eNNRealLeBall p ≤ (1 + 1 / 1000) * C.isNonarchimedeanFactorial + C.existsFderivContDiff / 1000

structure DerivationCardGenusDeltaData {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : MvPolynomialDenCondition L F t)
    {r : ℕ} (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω) (a₀ : Derivation ℤ F F)
    (a : Fin r → Derivation ℤ F F) : Prop where
  card : r + 4 = 3 * genusImpl Ω F
  filterInProof_3 : d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0
  existsFrameFlat : ∀ i, d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c'
  lift : RedAlgebraMapMapAlgebraMapOnFunData d₀ a₀ ∧ ∀ i, RedAlgebraMapMapAlgebraMapOnFunData (d i) (a i)
  inj : ∀ q ∈ C.X.R 2 0, flipCondition C.X a₀ q = 0 → (∀ i, flipCondition C.X (a i) q = 0) → q = 0

def GenElimCondition.overEqLift {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : GenElimCondition L t) : ℝ :=
  eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => 1 - b.mvPolynomialIdentity N) - 2

def CountImpl : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genusImpl Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationCardGenusDeltaData C d₀ d a₀ a → 0 ≤ C.N.overEqLift ∧ C.isNonarchimedeanFactorial ≤ 20 * C.N.overEqLift ∧
    -(10 ^ 18 * C.N.overEqLift) ≤ integralIdentity_2 (C.hat 2) (.span Ω {q | q ∈ C.X.R 2 0 ∧ flipCondition C.X a₀ q = 0}) ∧
    ∀ b i, ∀ q ∈ C.X.R 2 0, flipCondition C.X a₀ q = 0 → b.1 (flipCondition C.X (a i) q) ≤ C.ν 2 b q

def Core : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => 10 ^ 20 ≤ genusImpl Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationCardGenusDeltaData C d₀ d a₀ a →
  (∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ c ∈ C.N.1, σ c = c) →
    genusImpl Ω F ≤ 10 ^ 30 * finrank L⟮t⟯ C.N.1

def NumberFieldFinrankCondition_5 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], FilterCondition Ω F g →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    ElimInrCondition L t → ∀ (N : GenElimCondition L t) (φ : logBound_13 Ω F →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

end Arithmetic.FunctionFieldCurves
