module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Arithmetic.V.PairForm
open AbcStatement NumberField Height Real Module MvPolynomial

def specIdentity_3 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure UniformlyEncardCondition (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  measurableSetLeVolume : ℕ
  algebraMapIff : ℕ
  chartImpl : Fin measurableSetLeVolume → Fin (P.M + 1)
  s : Fin measurableSetLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin measurableSetLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chartImpl t = b, specIdentity_3 P b (r t * s t) = den
  c : Fin measurableSetLeVolume → Fin N → Fin algebraMapIff → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin measurableSetLeVolume → Fin algebraMapIff → Fin m → Fin P.n → P.K
  expand : ∀ t i, specIdentity_3 P (chartImpl t) (s t) * (f i / P.x (chartImpl t) ^ k) =
    ∑ a, specIdentity_3 P (chartImpl t) (c t i a) * ∏ l, P.matrixDet (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    specIdentity_3 P (chartImpl t) (s t * P.g j ^ n) * u t a l i = specIdentity_3 P (chartImpl t) p ∧
    specIdentity_3 P (chartImpl t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = specIdentity_3 P (chartImpl t) p'

def normFinrank {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def AevalDegCondition (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure NumberFieldFinitePlaceValuationData {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (supportLeLog : FinitePlace F → Prop) (valuationSubringInProof_10 : Fin m → InfinitePlace F → B)
    (finitePlace_19 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (valuationSubringInProof_10 l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (finitePlace_19 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ supportLeLog w → ∀ l i, w (U (finitePlace_19 l w) i) = 1

def MvPolynomialIsHomogeneousCondition_37 (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def PairCondition_6 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) → Nonempty (UniformlyEncardCondition P m k f)

def PairNumberFieldCondition_4 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → UniformlyEncardCondition P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.matrixDet (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (valuationSubringInProof_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
        NumberFieldFinitePlaceValuationData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a)))
          (fun a i => z.val (u a i)) (AevalDegCondition P fun b => z.val (P.x b)) valuationSubringInProof_10 finitePlace_19

def NumberFieldFinitePlaceCondition_3 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (supportLeLog : FinitePlace F → Prop)
  (valuationSubringInProof_10 : Fin m → InfinitePlace F → B) (finitePlace_19 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | supportLeLog w}.Finite → NumberFieldFinitePlaceValuationData k R y x J U supportLeLog valuationSubringInProof_10 finitePlace_19 →
  logHeight y ≤ k * logHeight x + ∑ l, infinitePlaceMult J U (valuationSubringInProof_10 l) (finitePlace_19 l) + m * (∑ᶠ (w) (_ : supportLeLog w), normFinrank w) +
    (m + 2) * finrank ℚ F * log R

def PairNumberFieldCondition : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.heightOneSpectrumValuation y = (∑ᶠ (w) (_ : AevalDegCondition P y w), normFinrank w) / finrank ℚ F ∧ 0 ≤ P.heightOneSpectrumValuation y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | AevalDegCondition P y w}.Finite)

def ErrPairCondition_2 : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), PairNumberFieldCondition_2 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.SubalgebraPairData f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.NumberFieldFinrankCondition_43 m k U d ε fun L => m * (err C L / d) + C'

def PairConditionCondition_2 : Prop := PairCondition_6 → PairNumberFieldCondition_4 → NumberFieldFinitePlaceCondition_3 → PairNumberFieldCondition → ErrPairCondition_2

def UniformConditionCondition_4 : Prop := PairNumberFieldCondition → ErrPairCondition_2 → GermCondition ∧ UniformCondition_4

def PairErrCondition_2 : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.AevalConditionMatrixDetCondition 1 0 (f i)) ∧ ∀ U : P.SubalgebraPairData f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.NumberFieldFinrankCondition_43 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ logarithmicRadical x + err (log |(discr F : ℝ)|)

def UniformConditionCondition_3 : Prop := PairErrCondition_2 → UniformCondition

def PairSubalgebraCondition_3 : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → MvPolynomialIsHomogeneousCondition_37 P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def NumberFieldMvPolynomialCondition_104 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure ModelInProof {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aevalIffSumAlgEquiv : e 0 = 0
  inlEqValueNonpos_2 : ∀ b, P.x b = ι (γ b) * z (e b)
  gEqInl : ∀ i, ∃ b, e b = i
  algebraMapMembership : ∀ b c, ι c ∈ P.chart b
  empty : ∀ j, P.g j = 1
  specIdentity : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.aevalEqPolynomial j (z i.succ.castSucc) = if i = j then 1 else 0

def NumberFieldMvPolynomialCondition_103 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (ModelInProof P (rename (Fin.cast (congrArg (· + 2) h)) F))

def NumberFieldPairCondition_13 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : ModelInProof P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.AevalConditionMatrixDetCondition 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def ArithmeticCondition_519 : Prop := PairSubalgebraCondition_3 → NumberFieldMvPolynomialCondition_104 → NumberFieldMvPolynomialCondition_103 → NumberFieldPairCondition_13 → MonotoneConditionExplicitCondition

theorem uniformCondition_5 (cover : PairCondition_6) (normLeEval : PairNumberFieldCondition_4) (sum : NumberFieldFinitePlaceCondition_3) (count : PairNumberFieldCondition)
    (formsImpl : PairConditionCondition_2) (sqrtBound_14 : UniformConditionCondition_4) : GermCondition ∧ UniformCondition_4 :=
  sqrtBound_14 count (formsImpl cover normLeEval sum count)

theorem uniformCondition_2 (pair : PairErrCondition_2) (glue : UniformConditionCondition_3) : UniformCondition := glue pair

theorem gluePoints (points : PairSubalgebraCondition_3) (prime : NumberFieldMvPolynomialCondition_104) (model : NumberFieldMvPolynomialCondition_103)
    (residue : NumberFieldPairCondition_13) (glue : ArithmeticCondition_519) : MonotoneConditionExplicitCondition := glue points prime model residue

end Arithmetic.V.PairForm
