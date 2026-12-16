import P.PointedCurveHeights.SharpnessExamples.HeightBelow
import P.PointedCurveHeights.SharpnessExamples.ArithmeticCondition2

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
namespace Arithmetic.MilnorWood.SharpnessExamples
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

section
variable {k K K' κ L M : Type} [Field k] [Field K] [Field K'] [Field κ] [Field L] [Algebra k K] [Algebra K K']
  [Algebra κ L] [AddCommGroup M] [Module K M]

def AlgebraMapFinrankCondition (n : ℕ) (f : K) (w : K') : Prop := w ^ n = algebraMap K K' f ∧ K⟮w⟯ = ⊤ ∧ finrank K K' = n

def UpdateCondition (n : ℕ) (f : K) : Prop := ∀ (d : ℕ) (h : K), 0 < d → d < n → h ^ (2 * n) ≠ f ^ (2 * d)

variable (κ) in
def AlgebraMapSurjectiveCondition (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (ρ : V →+* L) (φ : V) : Prop :=
  (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ ρ φ ∉ (algebraMap κ L).range ∧
      finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def ValuationSubringAlgebraMapCondition_13 (i j : K →ₐ[k] k⸨X⸩) (h : K) : Prop := ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
  (∃ y ∈ P, (i y).order < 0) → (∃ y ∈ P, (j y).order < 0) → h ∈ P

def OrderCondition_2 (i j : K →ₐ[k] k⸨X⸩) (e : ℕ) (f : K) : Prop := (∃ t, (i t).order = 1) ∧ (∃ t, (j t).order = 1) ∧
  0 < e ∧ (i f).order = e ∧ (j f).order = -e ∧ ValuationSubringAlgebraMapCondition_13 i j f ∧ ValuationSubringAlgebraMapCondition_13 i j f⁻¹

def IndexMatrixCondition (O : ValuationSubring K) (D : K → M) (s : Set K) (η : M) : Prop :=
  η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O, u ∈ Subfield.closure s ∧ m = a • D u}

def valuationIdentity_6 (t x y : K) : K := ((5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
  (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 - ((2 * t - 2) * x - 2 * t) * y) /
    ((t - 3) ^ 2 * x ^ 4)

def existsDifferentiableOnEval (n : ℕ) : ℤ[X] := (X - 3) ^ n + 1
end

def ArithmeticCondition_210 (P : ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K'], Prop) :
    Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'], P k K K'

def PerfectFieldFiniteDimensional : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K)
  (j : K →ₐ[k] k⸨X⸩), FiniteDimensional k⟮φ⟯ K → (∃ t, (j t).order = 1) → ∃ g, AlgebraMapRangeCondition k K g

def UpdateConditionCondition : Prop := ∀ (K : Type) [Field K] (n : ℕ) (f : K), 0 < n → UpdateCondition n f →
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (w : K'), AlgebraMapFinrankCondition n f w

def OrderCoeffCondition_2 : Prop := ArithmeticCondition_210 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f : K) (w : K') (j : K →ₐ[k] k⸨X⸩) (c : k),
  (n : k) ≠ 0 → AlgebraMapFinrankCondition n f w → c ≠ 0 → (j f).order = 0 → (j f).coeff 0 = c ^ n → ∃ j' : K' →ₐ[k] k⸨X⸩,
    (∀ y, j' (algebraMap K K' y) = j y) ∧ (j' w).order = 0 ∧ (j' w).coeff 0 = c

def ClsPrimesCondition : Prop := ArithmeticCondition_210 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f φ : K) (w : K') (a : Fin n → K), (n : k) ≠ 0 →
  AlgebraMapFinrankCondition n f w → (IsIntegral (Algebra.adjoin k {algebraMap K K' φ}) (∑ i, a i • w ^ i.1) ↔
    ∀ i, IsIntegral (Algebra.adjoin k {φ}) (a i ^ n * f ^ i.1))

def OrderConditionAtTopCondition : Prop := PerfectFieldOrderCondition fun {k K} _ _ _ g j => ∀ i e f, OrderCondition_2 i j e f → ∀ α : ℤ, ∀ᶠ β : ℤ in atTop,
  ∀ W : Submodule k K, (∀ h, h ∈ W ↔ h = 0 ∨ ValuationSubringAlgebraMapCondition_13 i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) →
    FiniteDimensional k W ∧ (finrank k W : ℤ) + g = α + β + 1

def PerfectFieldOrderConditionCondition : Prop := ArithmeticCondition_210 fun k K K' _ _ _ _ _ _ => ∀ (g g' n e : ℕ) (f : K) (w : K') (i j : K →ₐ[k] k⸨X⸩),
  PerfectField k → (n : k) ≠ 0 → AlgebraMapRangeCondition k K g → OrderCondition_2 i j e f → AlgebraMapFinrankCondition n f w → AlgebraMapRangeCondition k K' g' →
    g' + n.gcd e = n * g + 1

def NumberFieldFinitePlaceCondition_53 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), (∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
    (G.map (Int.castRingHom κ)).Separable ∧ 0 < (G.map (Int.castRingHom κ)).natDegree) → w N = 1 →
  TranscendentalAevalCondition_2 (G.map (Int.castRingHom F)) x y → ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ) (_ : Field L)
    (_ : Algebra κ L) (ρ : V →+* L) (hx : x ∈ V) (hy : y ∈ V), Finite κ ∧ (N : κ) ≠ 0 ∧ AlgebraMapSurjectiveCondition κ w.1 ρ ⟨x, hx⟩ ∧
      TranscendentalAevalCondition_2 (G.map (Int.castRingHom κ)) (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩)

def AbsoluteValueValuationSubring : Prop := ArithmeticCondition_210 fun k K K' _ _ _ _ _ _ => ArithmeticCondition_210 fun κ L L' _ _ _ _ _ _ =>
  ∀ (v : AbsoluteValue k ℝ) (V : ValuationSubring K) (ρ : V →+* L) (φ f : V) (g n : ℕ) (w : K') (w' : L'), 0 < n →
    AlgebraMapSurjectiveCondition κ v ρ φ → AlgebraMapFinrankCondition n f.1 w → AlgebraMapFinrankCondition n (ρ f) w' → AlgebraMapRangeCondition κ L' g → ValuationSubringAlgebraMapCondition_6 K' g v

def WittVectorCardCondition : Prop := PerfectFieldOrderCondition fun {k K} _ _ _ _ j => ∀ η : k⸨X⸩, (∀ O : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ O) → η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O,
    m = j a * LaurentSeries.derivative k (j u)}) → IsPluriform 1 (regularOff j) η

def DerivationValuationSubringCondition_3 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (s : Set L) (η : L),
  IndexMatrixCondition O D s η → ∃ u ∈ Subfield.closure s, O.valuation η ≤ O.valuation (D u / u)

def CoeffDerivativeCondition : Prop := ∀ (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞), (∀ i, Ψ.coeff i = derivative (Φ.coeff i)) → Measurable h →
  ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧ Ψ.evalEval z T ≠ 0},
    h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z

def AevalFinrankCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩) (σ : k →+* ℂ), AlgebraMapRangeCondition k K g → AlgebraMapHahnSeriesCondition j x y a b → y ^ 2 = aeval x G →
    finrank k⟮x⟯ K ^ 2 * eNNRealLeMetric (p.map σ) (G.map σ) ≤ 1 → HasUnitMass 1 (regularOff j) (j (aeval x p / y)) σ

def TopologicalSpaceT2SpaceCondition : Prop := (∀ (c : ℂ) (p G : ℂ[X]), c ≠ 0 → eNNRealLeMetric (C c * p) G = ‖c‖ₑ ^ 2 * eNNRealLeMetric p G) ∧
  ∀ G : ℂ[X], G.Separable → 3 ≤ G.natDegree → eNNRealLeMetric 1 G < ⊤

def NumberFieldSubalgebraCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (η : InfinitePlace F → F⸨X⸩)
  (θ θ' : F⸨X⸩) (b c : F) (R : ℕ) (h : ℝ), b ≠ 0 → R ≠ 0 →
  (∀ v, IsPluriform 1 A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass 1 A (η v) σ) →
  IsPluriform 1 A θ → IsPluriform 1 A θ' → θ.coeff 0 = R / b → θ'.coeff 0 = R * c / b →
  (∀ v : FinitePlace F, (v c < 1 → IsIntegralForm 1 A θ v.1) ∧ IsIntegralForm 1 A θ' v.1) → FormsLe 1 (extend A F) h →
    logHeight₁ c - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) ≤ h

def PointAbsoluteValueCondition : Prop := NumberFieldSmoothCurveCondition_17 fun {k K} _ _ _ _ x y => ∀ j a b, AlgebraMapHahnSeriesCondition j x y a b → ∀ P : ValuationSubring K,
  (∀ c, algebraMap k K c ∈ P) → P.valuation (x - algebraMap k K a) < 1 → P.valuation (y - algebraMap k K b) < 1 →
    ∀ z ∈ P, 0 ≤ (j z).order

def FinsuppMembershipOrderCondition : Prop := ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (t : κ) (x y : K),
  6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → TranscendentalAevalCondition_2 (finsuppMembership t) x y →
    (∃ i j : K →ₐ[κ] κ⸨X⸩, OrderCondition_2 i j 4 (valuationIdentity_6 (algebraMap κ K t) x y) ∧
      ∀ h, ValuationSubringAlgebraMapCondition j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧ ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧
        (q (valuationIdentity_6 (algebraMap κ K t) x y)).order = 0 ∧ (q (valuationIdentity_6 (algebraMap κ K t) x y)).coeff 0 = 1

def PerfectFieldFinsuppMembership : Prop := ArithmeticCondition_210 fun κ K K' _ _ _ _ _ _ => ∀ (n : ℕ) (t : κ) (x y : K), PerfectField κ →
  (n : κ) ≠ 0 → 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → TranscendentalAevalCondition_2 (finsuppMembership t) x y →
    UpdateCondition n (valuationIdentity_6 (algebraMap κ K t) x y) ∧
      ∀ w : K', AlgebraMapFinrankCondition n (valuationIdentity_6 (algebraMap κ K t) x y) w → AlgebraMapRangeCondition κ K' (2 * n + 1 - n.gcd 4)

def AevalFinsuppMembershipCondition_2 : Prop := ∀ (n t : ℕ) (a : ℚ), 0 < n → 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K) (j : K →ₐ[ℚ] ℚ⸨X⸩) (b : ℚ), y ^ 2 = aeval x (finsuppMembership (t : ℤ)) ∧
    AlgebraMapHahnSeriesCondition j x y a b ∧ finrank ℚ⟮x⟯ K = 2 * n ∧ AlgebraMapRangeCondition ℚ K (2 * n + 1 - n.gcd 4) ∧ ∀ w : FinitePlace ℚ,
      w (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1 → ValuationSubringAlgebraMapCondition_6 K (2 * n + 1 - n.gcd 4) w.1

def CastRingHomSeparableCondition_66 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
  (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * existsDifferentiableOnEval n).map (Int.castRingHom κ)).Separable

def PerfectFieldSeparableCondition : Prop := ArithmeticCondition_210 fun κ K K' _ _ _ _ _ _ => ∀ (G H : κ[X]) (x y : K), PerfectField κ → (2 : κ) ≠ 0 →
  (G * H).Separable → G.natDegree = 3 → 0 < H.natDegree → TranscendentalAevalCondition_2 G x y → UpdateCondition 2 (aeval x H) ∧
    ∀ (w : K') g, AlgebraMapFinrankCondition 2 (aeval x H) w → AlgebraMapRangeCondition κ K' g → g = H.natDegree + 1

def DerivationValuationSubringCondition_7 : Prop := ∀ n : ℕ, 0 < n → ∃ R : ℕ, R ≠ 0 ∧ ∀ (L M : Type) [Field L] [AddCommGroup M] [Module L M]
  (D : Derivation ℤ L M) (O : ValuationSubring L) (x y w : L), y * w ≠ 0 → y ^ 2 = x ^ 3 - 2 →
    w ^ 2 = aeval x (existsDifferentiableOnEval n) → IndexMatrixCondition O D {x, y, w} ((R / y) • D x) ∧ IndexMatrixCondition O D {x, y, w} ((R / (y * w)) • D x)

def NumberFieldAevalCondition_5 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (a b c : F), b ≠ 0 →
  c ≠ 0 → b ^ 2 = a ^ 3 - 2 → c ^ 2 = aeval a (existsDifferentiableOnEval n) → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y w : K)
    (j : K →ₐ[F] F⸨X⸩), y ^ 2 = x ^ 3 - 2 ∧ w ^ 2 = aeval x (existsDifferentiableOnEval n) ∧ AlgebraMapHahnSeriesCondition j x y a b ∧ AlgebraMapHahnSeriesCondition j x w a c ∧
      finrank F⟮x⟯ K = 4 ∧ AlgebraMapRangeCondition F K (n + 1) ∧ ∀ v : FinitePlace F, v N = 1 → ValuationSubringAlgebraMapCondition_6 K (n + 1) v.1

def NumberFieldFinrankCondition_235 : Prop := ∀ (n r : ℕ) (α β B : ℝ), 0 < n → NumberFieldFinrankCondition_49 (n + 1) r α β B → ∃ s : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F), finrank ℚ F ≤ r → b ≠ 0 → c ≠ 0 → b ^ 2 = a ^ 3 - 2 →
    c ^ 2 = aeval a (existsDifferentiableOnEval n) → logHeight₁ c ≤ β * Real.log |(NumberField.discr F : ℝ)| + s

structure IndependentGeneratorDimensionData : Prop extends DegreeMvPolynomialCondition where
  slope : LaurentSeriesOrderTheory.SubgroupEquivBoxPminData
  orderInProof_3 : LaurentSeriesOrderTheory.SubalgebraIdealCondition_3
  orderInProof_4 : ArithmeticCondition_262
  normal : SubMatrixLowRelEqCases
  evalCondition : EvalCondition_7
  reverse : ReflectSeparableCondition
  orderInProof_15 : PerfectFieldCondition
  leibniz : DerivationLaurentSeriesCondition
  radical : IsAlgClosedSubringCondition
  orderInProof_17 : DerivationValuationSubringCondition
  pairwiseEqInjOn : MeasurableSetAnalyticAtCondition
  orderInProof_9 : NumberFieldFinitePlaceCondition_31
  heightOneSpectrum_13 : NumberFieldFinitePlaceCondition_36
  orderInProof_2 : FinsuppMembershipDerivativeCondition
  orderInProof_7 : DerivationValuationSubringCondition_5
  orderInProof_11 : FinsuppMembershipCondition
  orderInProof_19 : AevalFinsuppMembershipCondition
  orderInProof_14 : IsSquareDenCondition
  subfieldsInProof : NumberFieldFinrankCondition_69
  polynomialInProof_24 : NumberFieldIsSquareCondition

def ArithmeticCondition_281 : Prop := IndependentGeneratorDimensionData → PerfectFieldFiniteDimensional
def ArithmeticCondition_506 : Prop := IndependentGeneratorDimensionData → OrderConditionAtTopCondition
def ArithmeticCondition_150 : Prop := IndependentGeneratorDimensionData → ClsPrimesCondition → OrderConditionAtTopCondition → PerfectFieldOrderConditionCondition
def ArithmeticCondition_371 : Prop := IndependentGeneratorDimensionData → NumberFieldFinitePlaceCondition_53
def CardConditionCondition_11 : Prop := IndependentGeneratorDimensionData → WittVectorCardCondition
def ArithmeticCondition_403 : Prop := IndependentGeneratorDimensionData → CoeffDerivativeCondition
def ArithmeticCondition_492 : Prop := IndependentGeneratorDimensionData → CoeffDerivativeCondition → AevalFinrankCondition
def ArithmeticCondition_129 : Prop := IndependentGeneratorDimensionData → NumberFieldSubalgebraCondition_7
def GcdConditionCondition_6 : Prop := IndependentGeneratorDimensionData → PointAbsoluteValueCondition → FinsuppMembershipOrderCondition
def GcdConditionCondition_10 : Prop := IndependentGeneratorDimensionData → PointAbsoluteValueCondition
def GcdConditionCondition : Prop := IndependentGeneratorDimensionData → PerfectFieldFiniteDimensional → OrderCoeffCondition_2 → PerfectFieldOrderConditionCondition → FinsuppMembershipOrderCondition → PerfectFieldFinsuppMembership
def GcdConditionCondition_5 : Prop :=
  IndependentGeneratorDimensionData → UpdateConditionCondition → OrderCoeffCondition_2 → NumberFieldFinitePlaceCondition_53 → AbsoluteValueValuationSubring → PerfectFieldFinsuppMembership → AevalFinsuppMembershipCondition_2
def GcdConditionCondition_9 : Prop := IndependentGeneratorDimensionData → WittVectorCardCondition → AevalFinrankCondition → TopologicalSpaceT2SpaceCondition → NumberFieldSubalgebraCondition_7 → AevalFinsuppMembershipCondition_2 → GcdCondition_3
def ProCondition_6 : Prop := IndependentGeneratorDimensionData → ClsPrimesCondition → PerfectFieldSeparableCondition
def ArithmeticConditionCondition_69 : Prop := IndependentGeneratorDimensionData → CastRingHomSeparableCondition_66 → DerivationValuationSubringCondition_7
def ArithmeticConditionCondition_19 : Prop :=
  IndependentGeneratorDimensionData → PerfectFieldFiniteDimensional → UpdateConditionCondition → OrderCoeffCondition_2 → NumberFieldFinitePlaceCondition_53 → AbsoluteValueValuationSubring → CastRingHomSeparableCondition_66 → PerfectFieldSeparableCondition → NumberFieldAevalCondition_5
def ArithmeticConditionCondition_100 : Prop :=
  IndependentGeneratorDimensionData → WittVectorCardCondition → DerivationValuationSubringCondition_3 → AevalFinrankCondition → TopologicalSpaceT2SpaceCondition → NumberFieldSubalgebraCondition_7 → CastRingHomSeparableCondition_66 → DerivationValuationSubringCondition_7 → NumberFieldAevalCondition_5 → NumberFieldFinrankCondition_235
def ArithmeticConditionCondition_87 : Prop := IndependentGeneratorDimensionData → NumberFieldFinrankCondition_235 → ArithmeticCondition_140

theorem gcdCondition_3 (b : IndependentGeneratorDimensionData) (gen : ArithmeticCondition_281) (reflectMap_2 : UpdateConditionCondition) (powerSeriesEqTeichmuller : OrderCoeffCondition_2) (par : ClsPrimesCondition)
    (two : ArithmeticCondition_506) (inlInrAbel : ArithmeticCondition_150) (hyp : ArithmeticCondition_371) (red : AbsoluteValueValuationSubring) (loc : CardConditionCondition_11)
    (log : DerivationValuationSubringCondition_3) (pullInProof_26 : ArithmeticCondition_403) (matrixLoc : ArithmeticCondition_492) (law : TopologicalSpaceT2SpaceCondition) (vEqZero : ArithmeticCondition_129) (div : GcdConditionCondition_6)
    (powerSeries_59 : GcdConditionCondition) (cof : GcdConditionCondition_5) (one : GcdConditionCondition_9) (pts_3 : CastRingHomSeparableCondition_66) (proCondition_5 : ProCondition_6)
    (orderInProof_35 : ArithmeticConditionCondition_69) (orderInProof_34 : ArithmeticConditionCondition_19) (orderInProof_38 : ArithmeticConditionCondition_100) (fin : ArithmeticConditionCondition_87)
    (absoluteValueEqNorm : GcdConditionCondition_10) : GcdCondition_3 ∧ ArithmeticCondition_140 :=
  ⟨one b (loc b) (matrixLoc b (pullInProof_26 b)) law (vEqZero b)
      (cof b reflectMap_2 powerSeriesEqTeichmuller (hyp b) red (powerSeries_59 b (gen b) powerSeriesEqTeichmuller (inlInrAbel b par (two b)) (div b (absoluteValueEqNorm b)))),
    fin b (orderInProof_38 b (loc b) log (matrixLoc b (pullInProof_26 b)) law (vEqZero b) pts_3 (orderInProof_35 b pts_3)
      (orderInProof_34 b (gen b) reflectMap_2 powerSeriesEqTeichmuller (hyp b) red pts_3 (proCondition_5 b par)))⟩

end Arithmetic.MilnorWood.SharpnessExamples
