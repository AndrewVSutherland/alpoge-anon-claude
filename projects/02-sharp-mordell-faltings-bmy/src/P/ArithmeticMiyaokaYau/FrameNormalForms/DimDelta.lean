import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer
import P.CurvesOverFunctionFields.CurveUltraproducts.Frames
import P.ArithmeticMiyaokaYau.SlopeInequalities.NumberFieldFinrankCondition

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition MvPolynomial
open scoped Classical

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

def valuationBound_9 {r M : ℕ} (Q : Fin M → PlaceImpl k K) (f : Fin r → K) : Matrix (Fin r) (Fin M) k := .of fun i j => (Q j).val (f i)

def wt (v : k → ℝ) {s M : ℕ} (b : Fin s → k) (ξ : Fin M → k) (w : ℕ) (j : Fin M) : ℝ := (⨅ l, v (ξ j - b l)) ^ w

def AtTopMeasureCondition (X : Frame k K) (s w L : ℕ) : Prop := s * w * asIdealEqP X + s + asIdealEqP X ≤ L

def LinearIndependentAevalCondition {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k) (u : Fin r → Fin s → k) : Prop :=
  n' + r = s ∧ LinearIndependent k u ∧ LinearIndependent k (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

theorem iffIff_17 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → DynamicalSetting.AlgebraicClosureCarrier)
    (u : Fin r → Fin s → DynamicalSetting.AlgebraicClosureCarrier) : IndexMatrixCondition p b u ↔ LinearIndependentAevalCondition p b u := Iff.rfl

structure DepTauCardDepData where
  (g n₀ n₁ A m s r M M' M₁ L L' L₁ : ℕ)
  σ : Fin (dim g (2 * n₀ + n₁ + 1)) → Fin M
  σ' : Fin (dim g m) → Fin M'
  σ₁ : Fin g → Fin M₁

variable (S : DepTauCardDepData)

variable (k) in
structure MatrixDimDimData where
  q : k
  A : Matrix (Fin (dim S.g 2)) (Fin S.M) k
  (B B' : Matrix (Fin (dim S.g S.n₀)) (Fin S.M) k)
  C : Matrix (Fin (dim S.g S.n₁)) (Fin S.M) k
  D : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) (Fin S.M) k
  E : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (Fin S.M) k
  p : Matrix (Fin S.r) (Fin (dim S.g 2)) k

abbrev FlatComapBoundMemSpanData : Type := (Fin (dim S.g S.n₀) × Fin (dim S.g S.n₀) × Fin (dim S.g S.n₁)) ⊕
  (Fin (dim S.g 2) × Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) ⊕ Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))

abbrev DimCarrier : Type := Fin (dim S.g 2) ⊕ (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1)) ×
  (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → FlatComapBoundMemSpanData S) × Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)))

variable (k) in
structure PowBoundAddBoundLamSqLeData where
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  ξ : Fin S.M → k
  finiteIndexInProof : Fin S.M' → k
  ξ₁ : Fin S.M₁ → k
  V : Matrix (Fin (dim S.g S.m)) (Fin S.M') k
  V₁ : Matrix (Fin S.g) (Fin S.M₁) k
  c : Fin S.g → MatrixDimDimData k S

variable (k K) in
structure BaseRedAlgebraMapOnFunData where
  X : Frame k K
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  q : Fin S.g → k
  G : Fin S.g → ∀ w, Fin (dim S.g w) → K
  f : Fin (dim S.g S.m) → K
  f₁ : Fin S.g → K
  Q : Fin S.M → PlaceImpl k K
  Q' : Fin S.M' → PlaceImpl k K
  Q₁ : Fin S.M₁ → PlaceImpl k K

variable {S}

namespace MatrixDimDimData

variable (z : MatrixDimDimData k S) (v : k → ℝ) (ν : ℕ)

def map (φ : k → k') : MatrixDimDimData k' S :=
  ⟨φ z.q, z.A.map φ, z.B.map φ, z.B'.map φ, z.C.map φ, z.D.map φ, z.E.map φ, z.p.map φ⟩

def SubalgebraCondition (T : Set k) : Prop := z.q ∈ T ∧ (∀ i j, z.A i j ∈ T) ∧ (∀ i j, z.B i j ∈ T ∧ z.B' i j ∈ T) ∧
  (∀ i j, z.C i j ∈ T) ∧ (∀ i j, z.D i j ∈ T) ∧ (∀ i j, z.E i j ∈ T) ∧ ∀ i j, z.p i j ∈ T

def rangeEqTop : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (FlatComapBoundMemSpanData S) k := .of fun j => Sum.elim
  (fun t => (z.B t.1 (S.σ j) * z.B' t.2.1 (S.σ j) - z.B t.2.1 (S.σ j) * z.B' t.1 (S.σ j)) * z.C t.2.2 (S.σ j))
  (Sum.elim (fun t => if ν ≤ t.1 then z.A t.1 (S.σ j) * z.D t.2 (S.σ j) else 0) fun t => z.q * z.E t (S.σ j))

def matrixDim_2 : Matrix (Fin (dim S.g 2)) (DimCarrier S) k := .of fun a => Sum.elim (fun j => if a = j then 1 else 0)
  fun t => (((z.rangeEqTop ν).submatrix id t.2.1).updateCol t.2.2 fun j => z.A a (S.σ j) * z.D t.1 (S.σ j)).det

def dimCarrier : DimCarrier S → ℝ := Sum.elim (fun _ => 1) fun _ => (submatrixDet v (z.rangeEqTop ν) 1)⁻¹

def aevalIdentity_4 : ℝ := Real.log (max 1 (⨆ a, idealMembership_2 v (z.matrixDim_2 ν) (z.dimCarrier v ν) (z.p a)))

def delta (ω : ℕ → Fin S.M → ℝ) : ℝ := Real.log (maxTop v z.A (ω 2) * maxTop v z.B (ω S.n₀) * maxTop v z.C (ω S.n₁) *
  maxTop v z.D (ω (2 * S.n₀ + S.n₁ - 1)) * maxTop v z.E (ω (2 * S.n₀ + S.n₁ + 1)))

end MatrixDimDimData

namespace PowBoundAddBoundLamSqLeData

variable (z : PowBoundAddBoundLamSqLeData k S) (v : k → ℝ)

def map (φ : k → k') : PowBoundAddBoundLamSqLeData k' S := ⟨fun i => φ (z.b i), fun a i => φ (z.u a i), fun j => φ (z.ξ j), fun j => φ (z.finiteIndexInProof j),
  fun j => φ (z.ξ₁ j), z.V.map φ, z.V₁.map φ, fun ν => (z.c ν).map φ⟩

def SubalgebraCondition (T : Set k) : Prop := (∀ i, z.b i ∈ T) ∧ (∀ a i, z.u a i ∈ T) ∧ (∀ j, z.ξ j ∈ T) ∧ (∀ j, z.finiteIndexInProof j ∈ T) ∧
  (∀ j, z.ξ₁ j ∈ T) ∧ (∀ i j, z.V i j ∈ T) ∧ (∀ i j, z.V₁ i j ∈ T) ∧ ∀ ν, (z.c ν).SubalgebraCondition T

def existsIdealMvPolynomial (ν : Fin S.g) : ℝ := (2 * S.g - 2) * ((z.c ν).aevalIdentity_4 v ν + valuationEqOne_2 v z.b z.u S.r - valuationEqOne_2 v z.b z.u 1) +
  3 * ν * rankLeMinpoly v (z.c ν).q + S.A * (z.c ν).delta v (wt v z.b z.ξ)

def dimInProof : ℝ := min ((2 * S.g - 2) * valuationEqOne_2 v z.b z.u S.r) (⨅ ν, z.existsIdealMvPolynomial v ν)

def integralIdentity : ℝ := Real.log (submatrixDet v z.V (wt v z.b z.finiteIndexInProof S.m))

def logInProof_44 : ℝ := Real.log (submatrixDet v z.V₁ (wt v z.b z.ξ₁ 1))

def mvPolynomialInProof_4 : ℝ := S.m * (S.m - 1) / 2 * z.dimInProof v + z.integralIdentity v - z.logInProof_44 v

end PowBoundAddBoundLamSqLeData

namespace BaseRedAlgebraMapOnFunData

variable (D : BaseRedAlgebraMapOnFunData k K S)

def oneLeValuation (ν : Fin S.g) : MatrixDimDimData k S := ⟨D.q ν, valuationBound_9 D.Q (D.G ν _), valuationBound_9 D.Q (D.G ν _),
  valuationBound_9 D.Q fun i => D.X.D (D.G ν _ i), valuationBound_9 D.Q (D.G ν _), valuationBound_9 D.Q (D.G ν _), valuationBound_9 D.Q (D.G ν _),
  .of fun a i => evalEqZero D.X D.b (D.u a) (D.G ν 2 i)⟩

def ackBound : PowBoundAddBoundLamSqLeData k S := ⟨D.b, D.u, fun j => (D.Q j).val D.X.x, fun j => (D.Q' j).val D.X.x,
  fun j => (D.Q₁ j).val D.X.x, valuationBound_9 D.Q' D.f, valuationBound_9 D.Q₁ D.f₁, D.oneLeValuation⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : PlaceImpl k K → PlaceImpl k' K') : BaseRedAlgebraMapOnFunData k' K' S :=
  ⟨X, fun i => φ (D.b i), fun a i => φ (D.u a i), fun ν => φ (D.q ν), fun ν w i => Φ (D.G ν w i), fun i => Φ (D.f i),
    fun i => Φ (D.f₁ i), fun j => sp (D.Q j), fun j => sp (D.Q' j), fun j => sp (D.Q₁ j)⟩

structure InjOnSubmoduleCondition : Prop where
  low : 2 ≤ S.g ∧ 2 ≤ S.n₀ ∧ 2 ≤ S.n₁ ∧ 2 ≤ S.m
  genusImpl : genusImpl k K = S.g
  branch : AnalyticOnNhdSubfieldCondition D.X D.b
  normLePow : Set.range D.Q = normLePow D.X D.b S.L ∧ Set.range D.Q' = normLePow D.X D.b S.L' ∧
    Set.range D.Q₁ = normLePow D.X D.b S.L₁
  valuationBound_2 : AtTopMeasureCondition D.X S.s (2 * S.n₀ + S.n₁ + 1) S.L ∧ AtTopMeasureCondition D.X S.s S.m S.L' ∧ AtTopMeasureCondition D.X S.s 1 S.L₁
  cell : ∀ ν, D.q ν ≠ 0 ∧ ((D.oneLeValuation ν).E.submatrix id S.σ).det ≠ 0 ∧ ∀ w ∈ toNNRealIdentity S.n₀ S.n₁, BijectiveOfRealCondition D.X w (D.G ν w)
  basis : BijectiveOfRealCondition D.X S.m D.f ∧ BijectiveOfRealCondition D.X 1 D.f₁
  unit : D.ackBound.V.submatrix id S.σ' = 1 ∧ D.ackBound.V₁.submatrix id S.σ₁ = 1

end BaseRedAlgebraMapOnFunData

structure DistCondition (g n₀ n₁ N L : ℕ) (z : Fin 2 → K) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (e : ∀ w, Fin (dim g w) → K) : Prop where
  low : 2 ≤ g ∧ 2 ≤ n₀ ∧ 2 ≤ n₁
  genusImpl : genusImpl k K = g
  x : ∃ (j : Fin 2) (l l' : ℕ), l ≤ N ∧ l' ≤ N ∧ X.x = l' + (z j - l)⁻¹
  branch : AnalyticOnNhdSubfieldCondition X b
  ne : ∀ i, b i ≠ 0
  valuationBound_2 : AtTopMeasureCondition X s (2 * n₀ + n₁ + 1) L ∧ L ≤ N
  basis : ∀ w ∈ toNNRealIdentity n₀ n₁, BijectiveOfRealCondition X w (e w) ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
    (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, schemeSetting X z (J j) (e w i) = if i = j then 1 else 0

def GenusDimCondition (g n₀ n₁ A : ℕ) : Prop := GenusCondition_2 fun L Ω F _ _ _ _ _ X β s b => genusImpl Ω F = g →
  ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ),
    0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = evalEqZero X b (u a) η) → MonicCondition (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      EtaleCoordinatesGenusCondition L X β ξ ((2 * g - 2) * (θ + valuationEqOne_2 (fun a => β a) b u r - valuationEqOne_2 (fun a => β a) b u 1) +
        3 * ν * rankLeMinpoly (fun a => β a) q + A * δ)

end Arithmetic.Parshin.DataImpl
