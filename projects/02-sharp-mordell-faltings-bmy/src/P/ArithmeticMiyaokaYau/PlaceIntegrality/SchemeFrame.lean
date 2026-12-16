import P.ArithmeticMiyaokaYau.SlopeInequalities.NumberFieldFinrankCondition
import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition
import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

set_option linter.unusedVariables false

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s : ℕ} (b : Fin s → k)

def Pt (N w : ℕ) (φ : K) : Prop := ∀ Q, ArithmeticCondition_54 X b N Q → v (Q.val φ) * (⨅ l, v (Q.val X.x - b l)) ^ w ≤ 1

def LstSubgroupCondition (p : k[X]) (m : ℕ) (a A : ℝ) : Prop := ∀ i j, j ≠ i → a * algebraicIndependentIdentity v p (b i) (v (b i - b j)) ≤
  A * (∏ l ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l))) ^ m

def OrderDualCondition (r R : ℝ) : Prop := 0 < r ∧ ∀ i j, j ≠ i → r ≤ v (b i - b j) ∧ v (b i - b j) ≤ R

end

section

variable {E K : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] (A : Set K)
  (X : Frame AlgebraicClosureCarrier K) (m : ℕ)

structure InfinitePlaceMatrixFinitePlaceData {N : ℕ} (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E)
    (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E) : Prop where
  mem : ∀ j, f j ∈ A
  basis : LinearIndependent AlgebraicClosureCarrier f ∧ Submodule.span AlgebraicClosureCarrier (.range f) = X.R m 0
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : AlgebraicClosureCarrier →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    embeddingInProof σ m (∑ j, up (γ v i j) • f j) X.x ≤ 1
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue AlgebraicClosureCarrier ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    AlgebraMapIntermediateFieldCondition V v' → ∃ c ∈ V, ∃ u ∈ A, ∑ j, up (γ' v i j) • f j = c * (X.D u / u) ^ m
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

variable (E) in
def InfinitePlaceMatrixCondition (h : ℝ) : Prop := ∀ (N : ℕ) (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) γ',
  InfinitePlaceMatrixFinitePlaceData A X m f γ γ' → integralIdentity γ γ' ≤ h

def SrcSubMembershipConstSrcData (C : SmoothCurve E) (j : C.field →+* K) : Prop :=
  (∀ a : E, j (algebraMap E _ a) = algebraMap AlgebraicClosureCarrier K (up a)) ∧ adjoin AlgebraicClosureCarrier (Set.range j) = ⊤

end

def FrameConditionCondition_3 (N₀ N w : ℕ) (p : ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] (_ : Frame AlgebraicClosureCarrier K) (s : ℕ),
    (Fin s → AlgebraicClosureCarrier) → Prop) : Prop :=
  FrameCondition_8 fun K _ _ X s b => asIdealEqP X + s ≤ N₀ → w * N₀ ^ 2 + N₀ ≤ N → 0 < w → p K X s b

def NumberFieldSmoothCurveCondition_12 (p : ∀ (E K : Type) [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K]
    (C : SmoothCurve E), (C.field →+* K) → Prop) : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier]
  [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : SmoothCurve E) (j : C.field →+* K), SrcSubMembershipConstSrcData C j → p E K C j

def TendstoFinsetSumCondition : Prop := ∀ N₀ N w, FrameConditionCondition_3 N₀ N w fun K _ _ X _ b => {Q | ArithmeticCondition_54 X b N Q}.Finite ∧
  ∀ (r : ℕ) (f : Fin r → K), LinearIndependent AlgebraicClosureCarrier f → (∀ j, f j ∈ X.R w 0) → ∃ Q : Fin r → PlaceImpl AlgebraicClosureCarrier K,
    (∀ j, ArithmeticCondition_54 X b N (Q j) ∧ (Q j).val X.x ∉ Set.range b) ∧ (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0

def AbsoluteValueMatrixCondition_7 : Prop := ∀ (E P : Type) [Field E] [Finite P] (v : AbsoluteValue E ℝ) (r : ℕ) (a : Fin r → P → E),
  (∃ Q : Fin r → P, (Matrix.of fun i j => a i (Q j)).det ≠ 0) → ∃ γ : Matrix (Fin r) (Fin r) E,
    v γ.det * ⨆ Q : Fin r → P, v (Matrix.of fun i j => a i (Q j)).det = 1 ∧ ∀ i y, v (∑ j, γ i j * a j y) ≤ 1

def AbsoluteValueEvalCondition_2 : Prop := ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (p : AlgebraicClosureCarrier[X]) (c e : AlgebraicClosureCarrier) (N : ℕ) (Λ : Finset ℕ) (t : ℝ), e ≠ 0 →
  (∀ l ∈ Λ, l ≤ N ∧ v (p.eval (c + l * e)) ≤ t) → p.natDegree < Λ.card →
    (IsNonarchimedean v → v N.factorial ^ N * algebraicIndependentIdentity v p c (v e) ≤ t) ∧
      ((∀ j : ℕ, v j = j) → algebraicIndependentIdentity v p c (v e) ≤ (N + 1) ^ (N + 1) * t)

def AbsoluteValueIsNonarchimedean_6 : Prop := ∀ N₀ N w, ∃ A : ℝ, FrameConditionCondition_3 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ), ∀ φ ∈ X.R w 0,
  Pt v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → LstSubgroupCondition v b (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → LstSubgroupCondition v b (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)) (w * i) 1 A)

def AbsoluteValueIsNonarchimedean_3 : Prop := ∀ N₀ N w, FrameConditionCondition_3 N₀ N w fun K _ _ X _ b => ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ), IsNonarchimedean v →
  ∀ φ ∈ X.R w 0, Pt v X b N w φ → ∀ V, AlgebraMapIntermediateFieldCondition V v →
    ∃ i, (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap AlgebraicClosureCarrier K (b i)) ^ w ∈ V

def CardFilterCardCondition : Prop := FrameCondition_8 fun _ _ _ X _ b => ∀ w i : ℕ, 0 < w → 0 < i → ∀ φ ∈ X.R w 0, ∀ l,
  (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)).eval (b l) = 0

def TagCondition_2 : Prop := ∀ (s m : ℕ) (b : Fin s → ℂ) (p : ℂ[X]) (A r R : ℝ) (T : ℂ) (i : Fin s), 2 ≤ s → 0 < m →
  OrderDualCondition (fun z : ℂ => ‖z‖) b r R → p.natDegree ≤ (s - 2) * m → p.eval (b i) = 0 → LstSubgroupCondition (fun z : ℂ => ‖z‖) b p m 1 A →
  (∀ l, ‖T - b i‖ ≤ ‖T - b l‖) → ‖p.eval T‖ ≤ (s * m + 1) * 2 ^ (s * m) * A *
    (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m * min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))

def AlgebraMapMinCondition : Prop := ∀ N₀ N w, ∃ A : ℝ, FrameConditionCondition_3 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  Pt (fun a => ‖χ (algebraMap AlgebraicClosureCarrier K a)‖) X b N w φ → OrderDualCondition (fun a => ‖χ (algebraMap AlgebraicClosureCarrier K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap AlgebraicClosureCarrier K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def ENNRealOfRealCondition : Prop := ∀ δ > (0 : ℝ), ∃ A : ℝ, ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def EmbeddingCondition : Prop := ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, FrameConditionCondition_3 N₀ N w fun K _ _ X _ b => ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, Pt (fun a => ‖σ a‖) X b N w φ → OrderDualCondition (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → embeddingInProof σ w ((q : AlgebraicClosureCarrier) • φ) X.x ≤ 1

def TendstoHeightPushCondition : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ S : Finset K, ∃ Z : Finset AlgebraicClosureCarrier,
  NumberFieldCondition_2 fun E _ _ _ => (∀ a ∈ Z, subalgebraInProof E a) → ∀ φ ∈ S, C.RationalPointInProof E φ

def InjectiveInfinitePlaceCondition : Prop := ∀ N₀ : ℕ, ∃ A : ℝ, NumberFieldCondition_2 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ OrderDualCondition v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def LinearIndependentSubalgebraCondition : Prop := ∀ N₀ N w, FrameConditionCondition_3 N₀ N w fun K _ _ X _ b => ∀ (r : ℕ) (f : Fin r → K),
  LinearIndependent AlgebraicClosureCarrier f → (∀ j, f j ∈ X.R w 0) → ∃ Z : Finset AlgebraicClosureCarrier, NumberFieldCondition_2 fun E _ _ _ => (∀ a ∈ Z, subalgebraInProof E a) →
    (∀ T : Ext E, {v | placeInProof_2 (T.fin v) X b N w f ≠ 1}.Finite) ∧
    ∀ v : AbsoluteValue E ℝ, ∃ γ : Matrix (Fin r) (Fin r) E, ∀ v' : AbsoluteValue AlgebraicClosureCarrier ℝ, (∀ a, v' (up a) = v a) →
      v γ.det * placeInProof_2 v' X b N w f = 1 ∧ ∀ i, Pt v' X b N w (∑ j, up (γ i j) • f j)

def NumberFieldAddSubmonoidCondition : Prop := ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ,
  NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (f : Fin r → K),
  BranchPointsPointsDimData C X b N₀ → LinearIndependent AlgebraicClosureCarrier f → Submodule.span AlgebraicClosureCarrier (.range f) = X.R w 0 → ∃ Z : Finset AlgebraicClosureCarrier,
    NumberFieldCondition_2 fun E _ _ _ => subalgebraInProof F ≤ subalgebraInProof E → (∀ a ∈ Z, subalgebraInProof E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), InfinitePlaceMatrixFinitePlaceData {y | C.RationalPointInProof E y} X w f γ γ' ∧
        T.disjointUnionImpl (fun v => -Real.log (placeInProof_2 v X b N w f)) ≤ integralIdentity γ γ' + finrank ℚ E * (ε * ht b + A)

def FrameCondition_11 : Prop := NumberFieldCondition_6 fun _ K _ _ _ _ _ _ C =>
  ∃ (X : Frame AlgebraicClosureCarrier K) (s N₀ : ℕ) (b : Fin s → AlgebraicClosureCarrier), BranchPointsPointsDimData C X b N₀

def FieldAlgebraMapCondition : Prop := NumberFieldSmoothCurveCondition_12 fun E _ _ _ _ _ _ C j => ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (m : ℕ) (φ t : C.field),
  embeddingInProof σ m (j φ) (j t) = embeddingInProof (σ.comp (algebraMap E AlgebraicClosureCarrier)) m φ t

def FrameRationalPointCondition : Prop := NumberFieldSmoothCurveCondition_12 fun E K _ _ _ _ _ C j => ∀ (F : Type) [Field F] [Algebra F AlgebraicClosureCarrier] (n : ℕ)
  (P : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K) (σ : AlgebraicClosureCarrier →+* ℂ) (m : ℕ), (∀ y, P.RationalPointInProof F y → y ∈ Set.range j) → P.RationalPointInProof F X.x →
  ∀ φ ∈ Set.range j, embeddingInProof σ m φ X.x ≤ 1 → (2 ≤ m → FramePolynomialCondition P X σ m φ) ∧ (0 < m → FramePolynomialCondition P X σ (m * 2) (φ ^ 2))

def NumberFieldFinrankCondition_17 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ P => ∀ (X : Frame AlgebraicClosureCarrier K) (s N₀ m : ℕ) (b : Fin s → AlgebraicClosureCarrier),
  BranchPointsPointsDimData P X b N₀ → 0 < m → ∃ B : ℝ, NumberFieldCondition_2 fun E _ _ _ => ∀ (C : SmoothCurve E) (j : C.field →+* K), SrcSubMembershipConstSrcData C j →
    (∀ y, P.RationalPointInProof F y → y ∈ Set.range j) → InfinitePlaceMatrixCondition E (Set.range j) X m (finrank ℚ E * B)

def ArithmeticAbelianHeightsCondition_23 : Prop := NumberFieldSmoothCurveCondition_12 fun E K _ _ _ _ _ C j => ∀ (X : Frame AlgebraicClosureCarrier K) (m : ℕ) (h : ℝ), X.x ∈ Set.range j →
  0 < m → (EtaleCoordinatesPrimesCondition_2 C m h ↔ InfinitePlaceMatrixCondition E (Set.range j) X m h)

def NumberFieldSmoothCurveCondition_31 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F),
  ∃ (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), CoeffConditionCondition n z G

def Base : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (n : ℕ) (z : Fin 2 → C.field)
  (G : MvPolynomial (Fin 2) F), CoeffConditionCondition n z G → ∃ (K : Type) (_ : Field K) (_ : Algebra F AlgebraicClosureCarrier) (_ : Algebra AlgebraicClosureCarrier K)
    (_ : IrreducibleSubmoduleCondition AlgebraicClosureCarrier K) (j : C.field →+* K) (P : ComputableIrreducibleCondition F K n), SrcSubMembershipConstSrcData C j ∧ genusImpl AlgebraicClosureCarrier K = C.genus ∧
      finrank ℚ F * P.H ≤ supportLogHeight G ∧ 0 ≤ P.H ∧ ∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j

def FrameFinitePlaceCondition_5 : Prop := NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K)
  (l : FinitePlace F) (ν : ℕ), 2 ≤ genusImpl AlgebraicClosureCarrier K → (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → P.RationalPointInProof F X.x →
    SchemeIsIntegralCondition_2 C (l.maximalIdeal.valuation F).valuationSubring ν → DimSubmoduleCondition P X (genusImpl AlgebraicClosureCarrier K) l ν

def EtaleCoordinatesCoordConstPrimesData : Prop := NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n),
  (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → NumberFieldCondition_2 fun E _ _ _ => ∀ [Algebra F E] (C' : SmoothCurve E) (p : C'.X ⟶ C.X),
    (∀ a : F, up (algebraMap F E a) = up a) → IsPullbackSpecCondition p →
      ∃ j' : C'.field →+* K, SrcSubMembershipConstSrcData C' j' ∧ ∀ y, P.RationalPointInProof E y ↔ y ∈ Set.range j'

def DepMatrixCondition : Prop := ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n)
  (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V : ℝ), (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → BranchPointsPointsDimData P X b N₀ →
    Parshin.ConeFintypeDecEqLabelData X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ normLeEval C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

def ValCondition_9 : Prop := CardInjectiveSupportMonomialPrimes → Val.ModelCondition → TendstoFinsetSumCondition
def ValCondition_10 : Prop := AbsoluteValueMatrixCondition_7
def ValCondition_23 : Prop := AbsoluteValueEvalCondition_2
def ValCondition_28 : Prop := CardInjectiveSupportMonomialPrimes → Val.ModelCondition → FrameConditionPlaceCondition → AbsoluteValueEvalCondition_2 → AbsoluteValueIsNonarchimedean_6
def ValCondition_18 : Prop := Val.ModelCondition → Val.ValuationValuationSubringCondition_2 → AbsoluteValueIsNonarchimedean_6 → AbsoluteValueIsNonarchimedean_3
def ArithmeticCondition_48 : Prop := CardInjectiveSupportMonomialPrimes → Val.ModelCondition → CardFilterCardCondition
def ValuationConditionFilterCondition_2 : Prop := TagCondition_2
def ValCondition_15 : Prop := Val.ModelCondition → AbsoluteValueIsNonarchimedean_6 → CardFilterCardCondition → TagCondition_2 → AlgebraMapMinCondition
def ValCondition_4 : Prop := ENNRealOfRealCondition
def ValFrameConditionCondition : Prop := Val.ModelCondition → AlgebraMapMinCondition → ENNRealOfRealCondition → EmbeddingCondition
def FrameConditionSchemeCondition : Prop := TendstoHeightPushCondition
def FrameConditionSchemeCondition_3 : Prop := NumberFieldPlaceCondition → InjectiveInfinitePlaceCondition
def FrameConditionSchemeCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → FrameConditionPlaceCondition → TendstoFinsetSumCondition → AbsoluteValueMatrixCondition_7 → LinearIndependentSubalgebraCondition
def FrameConditionSchemeCondition_5 : Prop := NumberFieldPlaceCondition → AbsoluteValueIsNonarchimedean_3 → EmbeddingCondition → TendstoHeightPushCondition → InjectiveInfinitePlaceCondition → LinearIndependentSubalgebraCondition → NumberFieldAddSubmonoidCondition
def FrameConditionSchemeCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → FrameRationalPointCondition_2 → FrameCondition_11
def SchemeCondition_2 : Prop := Scheme.CMFieldPropertiesCentreSmoothCurve → FieldAlgebraMapCondition
def SchemeCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → Scheme.CMFieldPropertiesCentreSmoothCurve → Scheme.NumberFieldSmoothCurveCondition_11 → Scheme.AlgebraMapRationalPointCondition → FieldAlgebraMapCondition → FrameRationalPointCondition
def SchemeCondition : Prop := CardInjectiveSupportMonomialPrimes → NumberFieldPlaceCondition → FormInfFinDimData → FrameConditionAbsoluteValueCondition → TendstoFinsetSumCondition → FrameRationalPointCondition → NumberFieldFinrankCondition_17
def ArithmeticAbelianHeightsCondition_49 : Prop := CardInjectiveSupportMonomialPrimes → NumberFieldPlaceCondition → Scheme.CMFieldPropertiesCentreSmoothCurve → Scheme.NumberFieldSmoothCurveCondition_11 → Scheme.GroundNumberFieldCondition → Scheme.AlgebraMapCondition_15 →
  Scheme.SubmoduleSpanCondition_13 → Scheme.SubfieldValuationSubringCondition → Scheme.NumberFieldSmoothCurveCondition_15 → FieldAlgebraMapCondition → ArithmeticAbelianHeightsCondition_23
def SchemeTowerConstantsCondition : Prop := Scheme.CMFieldPropertiesCentreSmoothCurve → NumberFieldSmoothCurveCondition_31
def ValuationConditionBaseBoundCondition : Prop := Scheme.CMFieldPropertiesCentreSmoothCurve → Scheme.NumberFieldSmoothCurveCondition_11 → Scheme.GroundNumberFieldCondition → Scheme.SubmoduleSpanCondition_13 → Scheme.MvPolynomialFinrankCondition →
  Scheme.TowerConstantsImpl → Base
def SchemeSmoothCurveCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → Scheme.CMFieldPropertiesCentreSmoothCurve → Scheme.NumberFieldSmoothCurveCondition_11 → Scheme.MatrixLinearIndependentCondition → Scheme.FinitePlaceValuationSubringCondition → FrameFinitePlaceCondition_5
def SchemeSmoothCurveCondition : Prop := Scheme.CMFieldPropertiesCentreSmoothCurve → NumberFieldPlaceCondition → EtaleCoordinatesCoordConstPrimesData
def FilterConditionCondition : Prop := SmoothCurve.PerfectFieldIsAlgebraicCondition → NumberFieldPlaceCondition → NumberFieldAddSubmonoidCondition → ArithmeticAbelianHeightsCondition_23 → EtaleCoordinatesCoordConstPrimesData → DepMatrixCondition
def SmoothCurveFrameConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → SmoothCurve.PerfectFieldIsAlgebraicCondition → NumberFieldPlaceCondition → NumberFieldAddSubmonoidCondition → FrameCondition_11 → NumberFieldFinrankCondition_17 → ArithmeticAbelianHeightsCondition_23 →
  NumberFieldSmoothCurveCondition_31 → Base → EtaleCoordinatesCoordConstPrimesData → NumberFieldSmoothCurveCondition_4
def SchemeBaseCondition : Prop := NumberFieldPlaceCondition → Scheme.NumberFieldSmoothCurveCondition_5 → FrameRationalPointCondition → ArithmeticAbelianHeightsCondition_23 → Base → FrameFinitePlaceCondition_5 → EtaleCoordinatesCoordConstPrimesData →
  DepMatrixCondition → NumberFieldSmoothCurveCondition_4 → (∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) → NumberFieldFinrankCondition_44 → NumberFieldSmoothCurveCondition_8

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
