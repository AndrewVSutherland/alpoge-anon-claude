import P.PointedCurveHeights.FamilyHeightBounds.PairDiscLe
import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing Module IntermediateField Filter Height NumberField Polynomial WithZero
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds SubringMapsCondition MilnorWood
open scoped Classical LaurentSeries

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def InfinitePlaceFinitePlaceCondition (x : valuationSubringInProof K L) (u : L) (J : L →ₐ[K] K⸨X⸩) : Prop := J u = HahnSeries.single 1 1 ∧ ∀ z, (J z).order = x.valuationIdentity z

def IsThetaGenEvalIdentityActionData {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (u : A) (c : Fin n → K) (q : Fin n → Fin n → Fin n → K)
    (w : Fin n → A) : Prop := ∀ i, w i = algebraMap K A (c i) + u * ∑ a, ∑ a', q i a a' • (w a * w a')

variable (K L) in
structure ValuationAlgebraMapNatTraceDualData : Type where
  n : ℕ
  u : L
  w : Fin n → L
  q : Fin n → Fin n → Fin n → K
  z : ℕ → L

structure ValuationAlgebraMapNatTraceDualData.ValuationCondition (Δ : ValuationAlgebraMapNatTraceDualData K L) (g : ℕ) (x : valuationSubringInProof K L) : Prop where
  ord : x.valuationIdentity Δ.u = 1
  reg : ∀ i, x.1 (Δ.w i) ≤ 1
  sys : IsThetaGenEvalIdentityActionData Δ.u (fun i => x.ev (Δ.w i)) Δ.q Δ.w
  pole : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), Δ.z k ∈ pImpl (k • mvPolynomialEqAeval x) ∧ Δ.z k * Δ.u ^ k ∈ Set.range Δ.w ∧
    x.ev (Δ.z k * Δ.u ^ k) = 1

def ValuationAlgebraMapNatTraceDualData.LowStepFtopData (Δ : ValuationAlgebraMapNatTraceDualData K L) (g : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) (b : Set K) : Prop :=
  (∀ i, x.ev (Δ.w i) ∈ b) ∧ (∀ i a a', Δ.q i a a' ∈ b) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, (y j).ev (Δ.z k) ∈ b

def OrderDualCondition (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) : Prop := x ∉ Set.range y ∧ Function.Injective y

def IccCoeffCondition (g : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) (t : L) (z : ℕ → L) (b : Set K) : Prop := ∀ J, InfinitePlaceFinitePlaceCondition x t J →
  ∀ k ∈ Set.Icc (2 * g) (4 * g), z k ∈ pImpl (k • mvPolynomialEqAeval x) ∧ (J (z k)).coeff (-k) = 1 ∧ (∀ n, (J (z k)).coeff n ∈ b) ∧
    ∀ j, (y j).ev (z k) ∈ b

section
variable {Φ : WeilFamily} {d : Derivation K L L} (S : NumberFieldCloseLogHeightSetupData Φ d)

def BGtIsAdmissibleSubData (U : Set L) (κ : L) : Prop := ∃ i, S.A i ≠ 0 ∧ ∀ j, κ ^ Φ.k * S.B j / S.A i ∈ U

def SubmoduleCondition (y : Fin m → valuationSubringInProof K L) : Prop := (∀ (P : valuationSubringInProof K L) v, P.1 v ≤ 1 → BGtIsAdmissibleSubData S {z | P.1 z ≤ 1} (d v)) ∧
  ∀ j v, BGtIsAdmissibleSubData S {z | (y j).1 z ≤ 1} (d v / v)

def SignIdentityWittVectorCondition (x : valuationSubringInProof K L) (u : L) (b : Set K) : Prop := BGtIsAdmissibleSubData S {z | x.1 z ≤ 1 ∧ x.ev z ∈ b} (d u)

end

section
variable {W : ValuationSubring K} {f : L} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q) (i : Fin m)

abbrev subringInProof_112 : Subring L := (ν.logLeLogHeight i).detLog f

abbrev AnalyticAtBallCondition (P : valuationSubringInProof K L) : Prop := detLog W f (bijectiveKer W P) = subringInProof_112 ν i

end

abbrev comapSubmodule_5 (P : valuationSubringInProof K L) (f : L) : L := f - algebraMap K L (P.ev f)

def NumberFieldRangeCondition_2 (g : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) (τ : L) (T : Finset (ValuationAlgebraMapNatTraceDualData K L)) (N : ℕ) (h : ℝ) : Prop :=
  ∃ s : Finset K, ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* K), ↑s ⊆ Set.range σ →
    ∃ (μ : InfinitePlace E → E) (μ' : FinitePlace E → E), (∀ v, ∃ Δ ∈ T, σ (μ v) = x.ev (τ / Δ.u) ∧ ∃ χ : K →+* ℂ,
      (∀ a, ‖χ (σ a)‖ = v a) ∧ Δ.LowStepFtopData g x y {a | ‖χ a‖ ≤ N}) ∧ (∀ v, ∃ Δ ∈ T, σ (μ' v) = x.ev (τ / Δ.u) ∧
        ∃ W : ValuationSubring K, (∀ a, σ a ∈ W ↔ v a ≤ 1) ∧ Δ.LowStepFtopData g x y {a | (N : K) * a ∈ W}) ∧
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v))) ≤
        finrank ℚ E * h

variable {F : Type} [Field F] [Algebra F K]

structure SignTypeCondition_2 (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (x : valuationSubringInProof K L) (τ : L) : Prop where
  const : ∀ c, ψ (algebraMap F A c) = algebraMap K L (algebraMap F K c)
  finite : Algebra.FiniteType F A
  param : x.valuationIdentity τ = 1
  lead : ∀ a, x.valuationIdentity (ψ a) = a.1.order ∧ x.ev (ψ a / τ ^ a.1.order) = algebraMap F K a.1.leadingCoeff
  reg : ∀ a, ∀ P ≠ x, P.1 (ψ a) ≤ 1
  span : ∀ k : ℕ, pImpl (k • mvPolynomialEqAeval x) ≤ Submodule.span K (Set.range ψ)

structure PairFieldValuationSubringValuation (P : Pair F) (ι : P.C.field →+* L) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) : Prop where
  const : ∀ c, ι (algebraMap F _ c) = algebraMap K L (algebraMap F K c)
  top : adjoin K (Set.range ι) = ⊤
  genusImpl : AlgebraicFunctionFields.V.genusImpl K L = P.C.genus
  degree : m = P.degree
  matrixInProof_15 : OrderDualCondition x y
  point : ∀ f, x.1 (ι f) ≤ 1 ↔ f ∈ localRing P.x.valuationLtOne_4
  divisor : ∀ f, (∀ z ∈ P.Δ, VanishesAt z f) → ∀ j, (y j).1 (ι f) < 1

end

section
variable (𝒰 : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω)
  (M : IntermediateField K Ω)

variable (E) in
structure IsCompactMvPolynomialCondition : Prop where
  fn : submoduleInProof_4 K M
  closed : ∀ z, IsAlgebraic M z → z ∈ M
  bounded : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (natDegreeBound (E k) (w k))⁻.degree ≤ n) → ℓ w ∈ M

structure ValuationSubringSurjSurjectiveData (π : (∀ k, valuationSubringInProof (E k) (L k)) → valuationSubringInProof K M) : Prop where
  surj : Function.Surjective π
  inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k
  val : ∀ P (z : M) w (n : ℤ), z = ℓ w → ((π P).1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n)
  ev : ∀ P (z : M) w, z = ℓ w → (π P).ev z = e fun k => (P k).ev (w k)
  pole : ∀ P (z : M) w (n : ℕ), z = ℓ w → (z ∈ pImpl (n • mvPolynomialEqAeval (π P)) ↔ ∀ᶠ k in 𝒰, w k ∈ pImpl (n • mvPolynomialEqAeval (P k)))

end

def EtaleCoordinatesCondition_14 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], valuationSubringInProof K L → L → (L →ₐ[K] K⸨X⸩) → Prop) : Prop :=
  IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (x : valuationSubringInProof K L) u J, InfinitePlaceFinitePlaceCondition x u J → P x u J

def ArithmeticCondition_643 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → valuationSubringInProof K L}, ValuationSubringTranscendentalPair W f Q → Fin m → Prop) : Prop := ValuationSubringCondition_16 fun ν => ν.ContinuousOnClosedBallCondition → ∀ i, P ν i

def NumberFieldSmoothCurveCondition_17 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → ℕ → Prop) : Prop := ArithmeticCondition_210 fun 𝒰 {E L} _ _ _ {K _} _ _ _ e ℓ =>
  ∀ [∀ k, IsAlgClosed (E k)] [∀ k, CharZero (E k)] [∀ k, submoduleInProof_4 (E k) (L k)] [IsAlgClosed K] (g : ℕ),
    (∀ k, genusImpl (E k) (L k) = g) → P 𝒰 e ℓ g

def ValuationSubringAlgebraMapCondition_11 (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra K L], Prop) :
    Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K], P F K L

def ValuationSubringValuationIdentity_2 : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (x : valuationSubringInProof K L) (u : L), (x.valuationIdentity u = 1 ↔ ∃ J, InfinitePlaceFinitePlaceCondition x u J) ∧
  ∀ J, InfinitePlaceFinitePlaceCondition x u J → ∀ z, (∀ n : ℤ, x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0) ∧
    (∀ n : ℤ, x.1 z ≤ exp n → (J z).coeff (-n) = x.ev (z * u ^ n)) ∧
      ∀ n l : ℤ, (J (z * u ^ n)).coeff (l + n) = (J z).coeff l

def DepSubalgebraEndDegreeDepData : Prop := EtaleCoordinatesCondition_14 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → ValuationSubringValuationIdentity d C → ∀ φ,
  (∀ P ≠ x, P.1 φ ≤ exp (C P)) → (J (φ / d u)).coeff (-1) = 0

def CharZeroSchemeCondition : Prop := EtaleCoordinatesCondition_14 fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → ValuationSubringValuationIdentity d C → ∀ (k : ℕ)
  (a : Fin k → K), (∀ φ ∈ pImpl C, ∑ i, a i * (J (φ / d u)).coeff i = 0) →
    ∃ z ∈ pImpl (k • mvPolynomialEqAeval x), ∀ i : Fin k, (J z).coeff (-i - 1) = a i

def SpaceAnalyticAtCondition : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K) (n : ℕ)
  (l : Dual K V) (l' : Fin n → Dual K V), (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i

def CharZeroHahnSeriesCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (ρ : K) (c : Fin n → K)
  (q : Fin n → Fin n → Fin n → K) (w : Fin n → K⸨X⸩), 0 < N →
  IsThetaGenEvalIdentityActionData (HahnSeries.single 1 ρ) c q w → (∀ i, ∀ l < 0, (w i).coeff l = 0) →
  (∀ R : Subring K, ρ = N ^ 3 → (∀ i, N * c i ∈ R) → (∀ i a a', N * q i a a' ∈ R) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ R) ∧
    ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → n ≤ N → (∀ i, ‖χ (c i)‖ ≤ N) → (∀ i a a', ‖χ (q i a a')‖ ≤ N) →
      ∀ i, ∀ l ≠ 0, ‖χ ((w i).coeff l)‖ ≤ 1

def System : Prop := TranscendentalCondition fun {K L} _ _ _ W f => ∀ (x : valuationSubringInProof K L) (u : L), u ≠ 0 →
  (∀ z ∈ detLog W f (bijectiveKer W x), comapSubmodule_5 x z / u ∈ detLog W f (bijectiveKer W x)) → ∀ s : Finset L, (∀ z ∈ s, z ∈ detLog W f (bijectiveKer W x)) →
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ detLog W f (bijectiveKer W x)) ∧
      (∀ i a a', q i a a' ∈ W) ∧ IsThetaGenEvalIdentityActionData u (fun i => x.ev (w i)) q w

def IsOpenValuationConditionCondition : Prop := EtaleCoordinatesCondition_14 fun {K _} _ _ _ _ _ J => ∀ z, ∃ s : Finset K,
  ∀ n, (J z).coeff n ∈ Subfield.closure (s : Set K)

def ValuationIdentityComapSubmodule : Prop := ArithmeticCondition_643 fun {K L} _ _ _ {W f _ Q} ν i => ((Q i).valuationIdentity (comapSubmodule_5 (Q i) f) = 1 ∧
  comapSubmodule_5 (Q i) f ∈ subringInProof_112 ν i ∧ (ν.logLeLogHeight i).2.valuationIdentity ((ν.logLeLogHeight i).1.polynomialIdentity (comapSubmodule_5 (Q i) f)) = 1) ∧
  (∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = subringInProof_112 ν i → b = ν.logLeLogHeight i) ∧
  (∀ z, z ∈ subringInProof_112 ν i ↔ z ∈ (ν.logLeLogHeight i).1.V ∧ ∀ P : valuationSubringInProof K L, AnalyticAtBallCondition ν i P → P.1 z ≤ 1) ∧
  (∀ P, AnalyticAtBallCondition ν i P → P.valuationIdentity (comapSubmodule_5 P f) = 1 ∧ (P ≠ Q i → P.1 (comapSubmodule_5 (Q i) f) = 1 ∧ P ∉ Set.range Q)) ∧
  ∀ z ∈ subringInProof_112 ν i, (Q i).ev z ∈ W ∧ comapSubmodule_5 (Q i) z / comapSubmodule_5 (Q i) f ∈ subringInProof_112 ν i ∧
    (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity z) ≤ 1 ∧ (W.valuation ((Q i).ev z) < 1 ↔ (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity z) < 1)

def CountImpl : Prop := ArithmeticCondition_643 fun {K L} _ _ _ {_ _ _ _} ν i => ∀ (D : Dv K L), ∀ z ∈ pImpl D, (ν.logLeLogHeight i).1.V.valuation z = 1 →
  (∀ P, AnalyticAtBallCondition ν i P → D P = 0) → (ν.logLeLogHeight i).2.valuationIdentity ((ν.logLeLogHeight i).1.polynomialIdentity z) ≤ D.degree

def ComapSubmoduleSubringCondition : Prop := ArithmeticCondition_643 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, InfinitePlaceFinitePlaceCondition (Q i) (comapSubmodule_5 (Q i) f) J → ∀ z ∈ subringInProof_112 ν i,
  (∀ l, (J z).coeff l ∈ W) ∧ ∀ n : ℕ, (∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1) ↔
    (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity z) ≤ exp (-n : ℤ)

def ValuationSubringSubfieldDerivation : Prop := ArithmeticCondition_643 fun {K L} _ _ _ {W f _ Q} _ i => ∀ J, InfinitePlaceFinitePlaceCondition (Q i) (comapSubmodule_5 (Q i) f) J → ∀ k : ℕ,
  2 * genusImpl K L ≤ k → ∃ z ∈ pImpl (k • mvPolynomialEqAeval (Q i)), (J z).coeff (-k) = 1 ∧ ∀ l ≤ 0, (J z).coeff l ∈ W

def RealRangeCondition : Prop := ArithmeticCondition_643 fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, InfinitePlaceFinitePlaceCondition (Q i) (comapSubmodule_5 (Q i) f) J → ∀ k : ℕ,
  ∀ z ∈ pImpl (k • mvPolynomialEqAeval (Q i)), (∀ l ≤ 0, (J z).coeff l ∈ W) → z * comapSubmodule_5 (Q i) f ^ k ∈ subringInProof_112 ν i ∧ ∀ j, (Q j).ev z ∈ W

def LeadInlCarrier : Prop := ValuationSubringCondition_16 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : SubringResidueFieldUnitData W f) (b : AnalyticOnNhdSubfieldCondition L W), b.1 ∈ isReducedCompleteOrthogonal W f → b ∉ ν.N →
  (∀ V ∈ isReducedCompleteOrthogonal W f, V ≠ b.1 → 2 * V.g - 1 + ν.rangeBound V ≤ (c.E V).degree) →
  2 * b.1.g + ν.rangeBound b.1 ≤ (c.E b.1).degree ∨ b.1.g = 0 ∧ (c.E b.1).degree = 0 ∧
    (∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = b.1 → a'.1 = b.1 → a.detLog f = a'.detLog f → a = a') →
  ∃ z ∈ pImpl c.D, (∀ V ∈ isReducedCompleteOrthogonal W f, z ∈ V.V) ∧ b.2.1 (b.1.polynomialIdentity z) = exp (c.E b.1 b.2)

def SubfieldWittVectorCondition : Prop := ArithmeticCondition_643 fun {K L} _ _ _ {W f m Q} ν i => ν.MatrixCondition_4 → 3 < 2 * genusImpl K L + m →
  ∀ (d : Derivation K L L) C, d ≠ 0 → ValuationSubringValuationIdentity d C → ∃ η ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (Q j) - mvPolynomialEqAeval (Q i))),
    (∀ V ∈ isReducedCompleteOrthogonal W f, η / d f ^ 16 ∈ V.V) ∧ SubringCondition_4 (subringInProof_112 ν i) (η / d f ^ 16)

def ForAllDataInProof : Prop := ValuationSubringCondition_16 fun {K L} _ _ _ {W f _ Q} ν => ν.ContinuousOnClosedBallCondition → ν.MatrixCondition_4 → ∀ (d : Derivation K L L) C, d ≠ 0 →
  ValuationSubringValuationIdentity d C → ∀ η ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (Q j))), (∀ V ∈ isReducedCompleteOrthogonal W f, η / d f ^ 16 ∈ V.V) →
    ∀ (V : OrderEmbOfFinCondition L W) t, MatrixAlgCondition K V.V t → η / d t ^ 16 ∈ V.V

def SubmoduleUnivCondition : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (m : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) (d : Derivation K L L) C,
  OrderDualCondition x y → 2 < 2 * genusImpl K L + m → d ≠ 0 → ValuationSubringValuationIdentity d C → ∃ Δ : ValuationAlgebraMapNatTraceDualData K L, Δ.ValuationCondition (genusImpl K L) x ∧
    Δ.LowStepFtopData (genusImpl K L) x y W ∧ ∃ η ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (y j))), (bijectiveKer W x).valuation (η / d Δ.u ^ 16) = 1 ∧
      ∀ (V : OrderEmbOfFinCondition L W) t, MatrixAlgCondition K V.V t → η / d t ^ 16 ∈ V.V

def ValuationSubringValuationCondition_14 : Prop := CharZeroDerivationCondition_28 fun {_ L} _ _ _ {_ _} S => ∀ (U : ValuationSubring L) γ κ, S.CardNatAbsCondition U γ →
  (BGtIsAdmissibleSubData S U κ ↔ U.valuation κ ≤ U.valuation γ)

def ContainsSpecialLinearNumberField : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (Φ : WeilFamily) (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d) (m : ℕ)
  (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L), OrderDualCondition x y → 2 < 2 * genusImpl K L + m → SubmoduleCondition S y →
    ∃ Δ : ValuationAlgebraMapNatTraceDualData K L, Δ.ValuationCondition (genusImpl K L) x ∧ Δ.LowStepFtopData (genusImpl K L) x y W ∧ SignIdentityWittVectorCondition S x Δ.u W

def UniformlyEncardCondition : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (Φ : WeilFamily) (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d) (m : ℕ)
  (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L), OrderDualCondition x y → 2 < 2 * genusImpl K L + m → SubmoduleCondition S y → ∃ T : Finset (ValuationAlgebraMapNatTraceDualData K L),
    (∀ Δ ∈ T, Δ.ValuationCondition (genusImpl K L) x) ∧ ∀ W : ValuationSubring K, RationalPointInProof W →
      ∃ Δ ∈ T, Δ.LowStepFtopData (genusImpl K L) x y W ∧ SignIdentityWittVectorCondition S x Δ.u W

def Core : Prop := NumberFieldSmoothCurveCondition_17 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∃ M : IntermediateField K Ω, IsCompactMvPolynomialCondition 𝒰 E ℓ M

def primeAlgebraicNumbers : Prop := NumberFieldSmoothCurveCondition_17 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ _ => ∀ M : IntermediateField K Ω, IsCompactMvPolynomialCondition 𝒰 E ℓ M →
  ∃ π, ValuationSubringSurjSurjectiveData 𝒰 e ℓ M π

def IntermediateFieldGenusCondition : Prop := NumberFieldSmoothCurveCondition_17 fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π,
  IsCompactMvPolynomialCondition 𝒰 E ℓ M → ValuationSubringSurjSurjectiveData 𝒰 e ℓ M π → genusImpl K M = g

def IntermediateFieldValuationCondition_2 : Prop := NumberFieldSmoothCurveCondition_17 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π x
  (Δ : ValuationAlgebraMapNatTraceDualData K M), IsCompactMvPolynomialCondition 𝒰 E ℓ M → ValuationSubringSurjSurjectiveData 𝒰 e ℓ M π → Δ.ValuationCondition g (π x) → ∃ Δ' : ∀ k, ValuationAlgebraMapNatTraceDualData (E k) (L k),
    (∀ k, (Δ' k).n = Δ.n) ∧ (Δ.u = ℓ fun k => (Δ' k).u) ∧ (∀ᶠ k in 𝒰, (Δ' k).ValuationCondition g (x k)) ∧ ∀ (m : ℕ)
      (y : ∀ k, Fin m → valuationSubringInProof (E k) (L k)) (b : Set K) (b' : ∀ k, Set (E k)), (∀ a, e a ∈ b → ∀ᶠ k in 𝒰, a k ∈ b' k) →
      Δ.LowStepFtopData g (π x) (fun j => π fun k => y k j) b → ∀ᶠ k in 𝒰, (Δ' k).LowStepFtopData g (x k) (y k) (b' k)

def IntermediateFieldDerivationCondition_3 : Prop := NumberFieldSmoothCurveCondition_17 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∀ (M : IntermediateField K Ω)
  (Φ : WeilFamily) (d : ∀ k, Derivation (E k) (L k) (L k)) (S : ∀ k, NumberFieldCloseLogHeightSetupData Φ (d k)), IsCompactMvPolynomialCondition 𝒰 E ℓ M →
  (∀ k, adjoin (E k) (finrankEqLogHeight (S k).q) = ⊤) → ∃ (δ : Derivation K M M) (R : NumberFieldCloseLogHeightSetupData Φ δ), ∀ i,
    (R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0) ∧ ∀ j (v c : M) v' c', v = ℓ v' → c = ℓ c' →
      ((δ v / c) ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => (d k (v' k) / c' k) ^ Φ.k * (S k).B j / (S k).A i

def BoundedDegreeImpl : Prop := ∀ (Φ : WeilFamily) (g m : ℕ), 2 < 2 * g + m → ∃ N : ℕ+, IsAlgClosedCharZeroCondition_9 fun K L _ _ _ =>
  ∀ (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L), genusImpl K L = g →
  adjoin K (finrankEqLogHeight S.q) = ⊤ → OrderDualCondition x y → SubmoduleCondition S y → ∃ T : Finset (ValuationAlgebraMapNatTraceDualData K L), (∀ Δ ∈ T, Δ.ValuationCondition g x ∧ Δ.n ≤ N) ∧
    ∀ β, AevalUniformBoundsCondition β → ∃ Δ ∈ T, Δ.LowStepFtopData g x y (β N) ∧ SignIdentityWittVectorCondition S x Δ.u (β N)

def DerivationValuationSubringCondition_4 : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (Φ : WeilFamily) (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d) (x : valuationSubringInProof K L) (τ : L)
  a b, x.valuationIdentity τ = 1 → S.CardNatAbsCondition x.1.valuationSubring (d τ) → InlConditionLamCondition x.1.valuationSubring S.A a →
  InlConditionLamCondition x.1.valuationSubring S.B b → ∃ l ≠ 0, ∀ u β, x.valuationIdentity u = 1 → SignIdentityWittVectorCondition S x u β →
    ∃ i, ∀ j, ∃ G ∈ β, l * b j = G * a i * x.ev (τ / u) ^ Φ.k

def ValuationSubringAlgebraMapCondition_18 : Prop := ValuationSubringAlgebraMapCondition_11 fun F K L _ _ _ _ _ _ => ∀ (g m n n' k : ℕ) (N : ℕ+) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) (τ : L)
  (T : Finset (ValuationAlgebraMapNatTraceDualData K L)) (a : Fin n → F) (b : Fin n' → F) (l : K), 0 < k → a ≠ 0 → b ≠ 0 → l ≠ 0 →
  (∀ β, AevalUniformBoundsCondition β → ∃ Δ ∈ T, Δ.LowStepFtopData g x y (β N) ∧ ∃ i, ∀ j, ∃ G ∈ β N,
    l * algebraMap F K (b j) = G * algebraMap F K (a i) * x.ev (τ / Δ.u) ^ k) →
    NumberFieldRangeCondition_2 g x y τ T N ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log N)

def UltrafilterTendstoAtTopRepData : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (g m N : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) (Δ : ValuationAlgebraMapNatTraceDualData K L) (ρ : K),
  0 < g → 0 < N → OrderDualCondition x y → Δ.ValuationCondition g x → (∀ R : Subring K, ρ = N ^ 3 → Δ.LowStepFtopData g x y {a | (N : K) * a ∈ R} →
    IccCoeffCondition g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) R) ∧ ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → Δ.n ≤ N →
      Δ.LowStepFtopData g x y {a | ‖χ a‖ ≤ N} → IccCoeffCondition g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) {a | ‖χ a‖ ≤ 1}

def PointsImpl : Prop := ValuationSubringAlgebraMapCondition_11 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (m : ℕ) (x : valuationSubringInProof K L)
  (y : Fin m → valuationSubringInProof K L) τ, SignTypeCondition_2 A ψ x τ → OrderDualCondition x y → ∃ s : Finset K, ∀ (E : Type) [Field E] [Algebra F E]
    (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ → ∃ χ : Fin m → A →ₐ[F] E, Function.Injective χ ∧
      ∀ j a, σ (χ j a) = (y j).ev (ψ a)

def SubalgebraValuationSubringCondition_4 : Prop := ValuationSubringAlgebraMapCondition_11 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (g m : ℕ) (x : valuationSubringInProof K L)
  (y : Fin m → valuationSubringInProof K L) τ t z, SignTypeCondition_2 A ψ x τ → OrderDualCondition x y → x.valuationIdentity t = 1 → ∃ s : Finset K, ∀ (E : Type) [Field E]
    [Algebra F E] (σ : E →ₐ[F] K) (χ : Fin m → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (μ : E) (b : Set K),
    ↑s ⊆ Set.range σ → (∀ j a, σ (χ j a) = (y j).ev (ψ a)) → σ μ = x.ev (τ / t) → (∀ a, σ a ∈ b → v a ≤ 1) →
      IccCoeffCondition g x y t z b → ∃ ι, IsDivisorDisc g χ v ι μ

def SubalgebraIdealCondition_2 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, ValuationSubringAlgebraMapCondition_11 fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A)
  (ψ : A →+* L) (g m : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) τ T h, 0 < g → m = finrank F (A ⧸ I) → SignTypeCondition_2 A ψ x τ →
  OrderDualCondition x y → (∀ a ∈ I, ∀ j, (y j).1 (ψ a) < 1) → (∀ Δ ∈ T, Δ.ValuationCondition g x ∧ Δ.n ≤ N) → NumberFieldRangeCondition_2 g x y τ T N h →
    DivisorHeightLe g I (finrank ℚ F * (h + c))

def PrimeNeZeroCondition : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, ValuationSubringAlgebraMapCondition_11 fun F K L _ _ _ _ _ _ => ∀ (m n : ℕ) (x : valuationSubringInProof K L)
  (y : Fin m → valuationSubringInProof K L) (t : L) T h (α : Fin n → F), t ∈ pImpl (mvPolynomialEqAeval x) → x.valuationIdentity t = -1 → OrderDualCondition x y → (∃ i i', α i ≠ α i') →
  (∀ i, ∃ j, algebraMap F K (α i) = (y j).ev t) → (∀ Δ ∈ T, Δ.ValuationCondition 0 x) → NumberFieldRangeCondition_2 0 x y t⁻¹ T N h →
    diffHeight α ≤ finrank ℚ F * (h + c)

def PairValuationSubringCondition_3 : Prop := ValuationSubringAlgebraMapCondition_11 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) j I,
  PairFieldValuationSubringValuation P ι x y → OrderLocalRingCondition P.x j → P.SubalgebraCondition_2 j I → ∃ ψ τ, SignTypeCondition_2 (regularOff j) ψ x τ ∧
    m = finrank F (regularOff j ⧸ I) ∧ ∀ a ∈ I, ∀ i, (y i).1 (ψ a) < 1

def UniformCondition : Prop := ValuationSubringAlgebraMapCondition_11 fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L) u f,
  PairFieldValuationSubringValuation P ι x y → P.LocalRingMonicCondition u f → P.C.genus = 0 ∧ ι u ∈ pImpl (mvPolynomialEqAeval x) ∧ x.valuationIdentity (ι u) = -1 ∧
    (Function.Injective fun j => (y j).ev (ι u)) ∧ ∀ a : K, aeval a f = 0 ↔ ∃ j, a = (y j).ev (ι u)

def UltrafilterTendstoTendstoCharZero : Prop := ∀ (Φ : WeilFamily) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ), Φ.HasHeight Φ.s Φ.r Φ.k m P w → ∃ (L : Type)
    (_ : Field L) (_ : Algebra K L) (_ : submoduleInProof_4 K L) (ι : P.C.field →+* L) (x : valuationSubringInProof K L) (y : Fin m → valuationSubringInProof K L)
    (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d) (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* K) (a : Fin Φ.ν → E)
    (b : Fin Φ.ν' → E), PairFieldValuationSubringValuation P ι x y ∧ adjoin K (finrankEqLogHeight S.q) = ⊤ ∧ SubmoduleCondition S y ∧
      (∀ τ, x.valuationIdentity τ = 1 → S.CardNatAbsCondition x.1.valuationSubring (d τ)) ∧ InlConditionLamCondition x.1.valuationSubring S.A (σ ∘ a) ∧
      InlConditionLamCondition x.1.valuationSubring S.B (σ ∘ b) ∧ w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

def mvPolynomialMatrix : Prop := DiscsOfWeil

structure ValuationSubringData_16 : Prop extends SubringMapsCondition.ValuationSubringData_3

structure ValuationSubringData_29 : Prop extends valuationSubringInProof_149 : LaurentExpansions.ValuationSubringData_16 where
  valuationSubringInProof_20 : LaurentExpansions.ValuationSubringValuationIdentity_2

structure ValuationSubringData_23 : Prop extends valuationSubringInProof_134 : LaurentExpansions.ValuationSubringData_29 where
  valuationSubringInProof_70 : LaurentExpansions.DepSubalgebraEndDegreeDepData

structure ValuationSubringData_18 : Prop extends valuationSubringInProof_146 : LaurentExpansions.ValuationSubringData_23 where
  valuationSubringInProof_57 : LaurentExpansions.CharZeroSchemeCondition

structure ValuationSubringData_8 : Prop extends valuationSubringInProof_156 : LaurentExpansions.ValuationSubringData_18 where
  valuationSubringInProof_88 : LaurentExpansions.SpaceAnalyticAtCondition

structure ValuationSubringData_9 : Prop extends valuationSubringInProof_151 : LaurentExpansions.ValuationSubringData_8 where
  valuationSubringInProof_46 : LaurentExpansions.CharZeroHahnSeriesCondition_2

structure SystemValuationSubringData : Prop extends valuationSubringInProof_142 : LaurentExpansions.ValuationSubringData_9 where
  systemInProof_8 : LaurentExpansions.System

structure ValuationSubringData_5 : Prop extends valuationSubringInProof_139 : LaurentExpansions.SystemValuationSubringData where
  valuationSubringInProof_90 : LaurentExpansions.IsOpenValuationConditionCondition

structure ValuationSubringData_4 : Prop extends valuationSubringInProof_161 : LaurentExpansions.ValuationSubringData_5 where
  valuationSubringInProof_24 : LaurentExpansions.ValuationIdentityComapSubmodule

structure CountValuationSubringData : Prop extends valuationSubringInProof_132 : LaurentExpansions.ValuationSubringData_4 where
  countInProof_15 : LaurentExpansions.CountImpl

structure ValuationSubringData_12 : Prop extends valuationSubringInProof_147 : LaurentExpansions.CountValuationSubringData where
  valuationSubringInProof_52 : LaurentExpansions.ComapSubmoduleSubringCondition

structure ValuationSubringData_7 : Prop extends valuationSubringInProof_165 : LaurentExpansions.ValuationSubringData_12 where
  valuationSubringInProof_76 : LaurentExpansions.ValuationSubringSubfieldDerivation

structure ValuationSubringData_28 : Prop extends valuationSubringInProof_160 : LaurentExpansions.ValuationSubringData_7 where
  valuationSubringInProof_79 : LaurentExpansions.RealRangeCondition

structure ValuationSubringData_21 : Prop extends valuationSubringInProof_136 : LaurentExpansions.ValuationSubringData_28 where
  valuationSubringInProof_62 : LaurentExpansions.LeadInlCarrier

structure ValuationSubringData_6 : Prop extends valuationSubringInProof_158 : LaurentExpansions.ValuationSubringData_21 where
  valuationSubringInProof_65 : LaurentExpansions.SubfieldWittVectorCondition

structure ForAllDataValuationSubringData : Prop extends valuationSubringInProof_163 : LaurentExpansions.ValuationSubringData_6 where
  forAllData_10 : LaurentExpansions.ForAllDataInProof

structure ValuationSubringData_27 : Prop extends valuationSubringInProof_154 : LaurentExpansions.ForAllDataValuationSubringData where
  valuationSubringInProof_64 : LaurentExpansions.SubmoduleUnivCondition

structure ValuationSubringData : Prop extends valuationSubringInProof_164 : LaurentExpansions.ValuationSubringData_27 where
  valuationSubringInProof_45 : LaurentExpansions.ValuationSubringValuationCondition_14

structure ValuationSubringData_19 : Prop extends valuationSubringInProof_157 : LaurentExpansions.ValuationSubringData where
  valuationSubringInProof_75 : LaurentExpansions.ContainsSpecialLinearNumberField

structure ValuationSubringData_25 : Prop extends valuationSubringInProof_145 : LaurentExpansions.ValuationSubringData_19 where
  valuationSubringInProof_68 : LaurentExpansions.UniformlyEncardCondition

structure CoreValuationSubringData : Prop extends valuationSubringInProof_144 : LaurentExpansions.ValuationSubringData_25 where
  coreInProof_68 : LaurentExpansions.Core

structure ValuationSubringData_14 : Prop extends valuationSubringInProof_133 : LaurentExpansions.CoreValuationSubringData where
  valuationSubringInProof_89 : LaurentExpansions.primeAlgebraicNumbers

structure ValuationSubringData_11 : Prop extends valuationSubringInProof_153 : LaurentExpansions.ValuationSubringData_14 where
  valuationSubringInProof_84 : LaurentExpansions.IntermediateFieldGenusCondition

structure ValuationSubringData_17 : Prop extends valuationSubringInProof_159 : LaurentExpansions.ValuationSubringData_11 where
  valuationSubringInProof_81 : LaurentExpansions.IntermediateFieldValuationCondition_2

structure ValuationSubringData_2 : Prop extends valuationSubringInProof_150 : LaurentExpansions.ValuationSubringData_17 where
  valuationSubringInProof_54 : LaurentExpansions.IntermediateFieldDerivationCondition_3

structure BoundedDegreeValuationSubringData : Prop extends valuationSubringInProof_131 : LaurentExpansions.ValuationSubringData_2 where
  boundedDegree_65 : LaurentExpansions.BoundedDegreeImpl

structure ValuationSubringData_20 : Prop extends valuationSubringInProof_140 : LaurentExpansions.BoundedDegreeValuationSubringData where
  valuationSubringInProof_55 : LaurentExpansions.DerivationValuationSubringCondition_4

structure ValuationSubringData_24 : Prop extends valuationSubringInProof_152 : LaurentExpansions.ValuationSubringData_20 where
  valuationSubringInProof_74 : LaurentExpansions.ValuationSubringAlgebraMapCondition_18

structure ValuationSubringData_13 : Prop extends valuationSubringInProof_162 : LaurentExpansions.ValuationSubringData_24 where
  valuationSubringInProof_80 : LaurentExpansions.UltrafilterTendstoAtTopRepData

structure PointsValuationSubringData : Prop extends valuationSubringInProof_138 : LaurentExpansions.ValuationSubringData_13 where
  pointsInProof_7 : LaurentExpansions.PointsImpl

structure ValuationSubringData_22 : Prop extends valuationSubringInProof_137 : LaurentExpansions.PointsValuationSubringData where
  valuationSubringInProof_86 : LaurentExpansions.SubalgebraValuationSubringCondition_4

structure ValuationSubringData_26 : Prop extends valuationSubringInProof_155 : LaurentExpansions.ValuationSubringData_22 where
  valuationSubringInProof_82 : LaurentExpansions.SubalgebraIdealCondition_2

structure ValuationSubringData_15 : Prop extends valuationSubringInProof_166 : LaurentExpansions.ValuationSubringData_26 where
  valuationSubringInProof_59 : LaurentExpansions.PrimeNeZeroCondition

structure ValuationSubringData_10 : Prop extends valuationSubringInProof_135 : LaurentExpansions.ValuationSubringData_15 where
  valuationSubringInProof_72 : LaurentExpansions.PairValuationSubringCondition_3

structure UniformConditionValuationSubringData : Prop extends valuationSubringInProof_148 : LaurentExpansions.ValuationSubringData_10 where
  uniformCondition_6 : LaurentExpansions.UniformCondition

structure ValuationSubringData_3 : Prop extends valuationSubringInProof_143 : LaurentExpansions.UniformConditionValuationSubringData where
  valuationSubringInProof_77 : LaurentExpansions.UltrafilterTendstoTendstoCharZero

end Arithmetic.FunctionFieldValuations.LaurentExpansions
