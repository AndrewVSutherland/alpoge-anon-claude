import P.ArithmeticMiyaokaYau.PlaceIntegrality.DegreeBoundCondition
import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData

open Module FunctionFieldCurves SpecialisationHeights UnivFilterCondition DataImpl

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K'] {g s M r : ℕ}

abbrev AtTopCondition_4 (r M : ℕ) : Type := (Fin r → Fin M) × Fin r

def fderivEqZero (A A' : Matrix (Fin r) (Fin M) k) (x : AtTopCondition_4 r M) (j : Fin M) : k :=
  ((A.submatrix id x.1).updateCol x.2 fun l => A' l j).det

def countableLeIntermediateField (A : Matrix (Fin r) (Fin M) k) (x : AtTopCondition_4 r M) : Fin r → k := (A.submatrix id x.1).adjugate x.2

def detNeAlgebraMap (v : k → ℝ) (A : Matrix (Fin r) (Fin M) k) (ω : Fin M → ℝ) (x : AtTopCondition_4 r M) : ℝ := (⨆ j, v (fderivEqZero A A x j) * ω j)⁻¹

abbrev ConstVarSaturationData (g M : ℕ) : Type := AtTopCondition_4 (dim g 7) M × AtTopCondition_4 (dim g 7) M × AtTopCondition_4 (dim g 17) M

variable (k g s M) in
structure MatrixInProof where
  b : Fin s → k
  ξ : Fin M → k
  V₁ : Matrix (Fin g) (Fin M) k
  V₂ : Matrix (Fin (dim g 2)) (Fin M) k
  (B B' : Matrix (Fin (dim g 7)) (Fin M) k)
  C : Matrix (Fin (dim g 17)) (Fin M) k

namespace MatrixInProof

variable (z : MatrixInProof k g s M) (v : k → ℝ)

def map (φ : k → k') : MatrixInProof k' g s M :=
  ⟨fun i => φ (z.b i), fun j => φ (z.ξ j), z.V₁.map φ, z.V₂.map φ, z.B.map φ, z.B'.map φ, z.C.map φ⟩

def row : Matrix (ConstVarSaturationData g M) (Fin M) k := .of fun t j =>
  (fderivEqZero z.B z.B t.1 j * fderivEqZero z.B z.B' t.2.1 j - fderivEqZero z.B z.B t.2.1 j * fderivEqZero z.B z.B' t.1 j) * fderivEqZero z.C z.C t.2.2 j

def submoduleInProof_112 (t : ConstVarSaturationData g M) : ℝ :=
  detNeAlgebraMap v z.B (wt v z.b z.ξ 7) t.1 * detNeAlgebraMap v z.B (wt v z.b z.ξ 7) t.2.1 * detNeAlgebraMap v z.C (wt v z.b z.ξ 17) t.2.2

def factorialBound : ℝ := ⨆ a : Fin (dim g 32) → ConstVarSaturationData g M, submatrixDet v (z.row.submatrix a id) (wt v z.b z.ξ 32) * ∏ i, z.submoduleInProof_112 v (a i)

def comapDistinct : ℝ := max 0 (-Real.log (z.factorialBound v))

def logInProof_16 : ℝ := -Real.log (submatrixDet v z.V₁ (wt v z.b z.ξ 1))

def logSubmatrixDet : ℝ := -Real.log (submatrixDet v z.V₂ (wt v z.b z.ξ 2))

end MatrixInProof

variable (k K g s M) in
structure FramePlaceDimDimData where
  X : Frame k K
  b : Fin s → k
  Q : Fin M → PlaceImpl k K
  f₁ : Fin g → K
  f₂ : Fin (dim g 2) → K
  p : Fin (dim g 7) → K
  q : Fin (dim g 17) → K

namespace FramePlaceDimDimData

variable (D : FramePlaceDimDimData k K g s M)

def matrixEqAeval : MatrixInProof k g s M := ⟨D.b, fun j => (D.Q j).val D.X.x, valuationBound_9 D.Q D.f₁, valuationBound_9 D.Q D.f₂, valuationBound_9 D.Q D.p,
  valuationBound_9 D.Q fun i => D.X.D (D.p i), valuationBound_9 D.Q D.q⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : PlaceImpl k K → PlaceImpl k' K') : FramePlaceDimDimData k' K' g s M :=
  ⟨X, fun i => φ (D.b i), fun j => sp (D.Q j), fun i => Φ (D.f₁ i), fun i => Φ (D.f₂ i), fun i => Φ (D.p i),
    fun i => Φ (D.q i)⟩

structure InjOnSubmoduleCondition (N : ℕ) : Prop where
  two : 2 ≤ g
  genusImpl : genusImpl k K = g
  branch : AnalyticOnNhdSubfieldCondition D.X D.b
  normLePow : Set.range D.Q = normLePow D.X D.b N
  valuationBound_2 : AtTopMeasureCondition D.X s 32 N
  one : BijectiveOfRealCondition D.X 1 D.f₁
  distBound_4 : BijectiveOfRealCondition D.X 2 D.f₂
  p : BijectiveOfRealCondition D.X 7 D.p
  q : BijectiveOfRealCondition D.X 17 D.q

def pderivDivisibility (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : K :=
  ((∑ i, a i • D.p i) * D.X.D (∑ i, a' i • D.p i) - (∑ i, a' i • D.p i) * D.X.D (∑ i, a i • D.p i)) * ∑ i, c i • D.q i

def gen (t : ConstVarSaturationData g M) : K := D.pderivDivisibility (countableLeIntermediateField D.matrixEqAeval.B t.1) (countableLeIntermediateField D.matrixEqAeval.B t.2.1) (countableLeIntermediateField D.matrixEqAeval.C t.2.2)

end FramePlaceDimDimData

end Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData
