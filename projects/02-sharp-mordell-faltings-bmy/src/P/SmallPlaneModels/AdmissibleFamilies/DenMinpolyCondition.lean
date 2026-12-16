module
public import P.SmallPlaneModels.BranchClasses.FinInf
public import P.SmallPlaneModels.AdmissibleFamilies.IsHomogeneousEvalCondition

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

@[ext] structure InfiniteGoodLinesPivotData (s : BasisBranchData) where
  infinite : Bool
  good : Bool
  lines : Set s.ArithmeticCarrierCarrier
  line : Fin (branchInProof s.σ.g 4) → s.ArithmeticCarrierCarrier
  eeInProof : Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2
  contDiffEqFderiv : Fin (branchInProof s.σ.g 4) → Fin (branchInProof s.σ.g 4) → BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2
  index : Fin (branchInProof s.σ.g 4) → Fin (s.logInProof_14 + 1)
  coneInProof_12 : ∀ l, line l ∈ lines
  hAddIdentity_4 : ∀ l c i, (contDiffEqFderiv l c i : ℕ) = eeInProof l i + if i = s.inlTwoLe c then 1 else 0

namespace InfiniteGoodLinesPivotData

variable {s : BasisBranchData}

instance : Finite (InfiniteGoodLinesPivotData s) :=
  Finite.of_injective (fun t : InfiniteGoodLinesPivotData s => (t.infinite, t.good, t.lines, t.line, t.eeInProof, t.contDiffEqFderiv, t.index))
    fun t t' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact InfiniteGoodLinesPivotData.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

def kindInProof (t : InfiniteGoodLinesPivotData s) : ℕ := if t.infinite then 1 else 0

def evalIff {R : Type} [CommRing R] (t : InfiniteGoodLinesPivotData s) (A : ℕ) (tendstoGt_10 : BranchCarrier s.σ.g → R) (computableGt_4 : R) :
    BranchCarrierCarrier s.σ.g → R
  | .inl i => if t.infinite then (if i.1.1 = 4 then tendstoGt_10 i else computableGt_4 ^ A) else 1
  | .inr true => 1
  | .inr false => if t.good then 1 else 0

def cNePolynomial (Λ : Set (InfiniteGoodLinesPivotData s)) (A : ℕ) (pivot : Fin (branchInProof s.σ.g 4)) : PivotLineConeClassesData s Λ where
  lines f := f.1.lines
  ε f := f.1.kindInProof
  cardDepLe f := by unfold kindInProof; split_ifs <;> simp
  A := A
  pivot := pivot
  line f := f.1.line
  coneInProof_12 f := f.1.coneInProof_12
  eeInProof f := f.1.eeInProof
  contDiffEqFderiv f := f.1.contDiffEqFderiv
  hAddIdentity_4 f := f.1.hAddIdentity_4
  index f l := f.1.index l

end InfiniteGoodLinesPivotData

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) (f : BranchCarrier s.σ.g → X.K) (t : InfiniteGoodLinesPivotData s)
  (sc : BranchCarrierCarrier s.σ.g → X.F)

def matrixInProof_319 : Matrix (Fin (branchInProof s.σ.g 4)) (Fin (branchInProof s.σ.g 4)) X.F := Matrix.of fun l a =>
  ((C.fieldIdentity (t.line l)).aevalIdentityTrace (∏ c, (sc c • C.jumpInProof f (t.line l) c) ^ (t.contDiffEqFderiv l a c : ℕ))).coeff (t.index l)

variable (z : X.F) (pivot : Fin (branchInProof s.σ.g 4))

structure HeightOneSpectrumFiniteInfiniteData (l : HeightOneSpectrum (𝓞 X.F)) : Prop where
  finite : t.infinite = false
  mem : ∀ η ∈ t.lines, ∀ c, sc c • C.jumpInProof f η c ∈ (C.fieldIdentity η).abc_and_logarithmicRadicalBound l
  inverse : ∃ N, N * C.matrixInProof_319 f t sc = 1 ∧ ∀ j, l.valuation X.F (z * sc (s.inlTwoLe pivot) * N pivot j) ≤ 1

structure InfinitePlaceInfiniteNormLePivotData (v : InfinitePlace X.F) (B : ℝ) : Prop where
  infinite : t.infinite = true
  norm_le : ∀ η ∈ t.lines, ∀ c, (C.fieldIdentity η).univSup v s.logInProof_14 (sc c • C.jumpInProof f η c) ≤ (s.β.r + 2) ^ s.β.r
  inverse : ∃ N, N * C.matrixInProof_319 f t sc = 1 ∧ ∀ j, v (z * sc (s.inlTwoLe pivot) * N pivot j) ≤ B

end PairHeightOneSpectrumRangeLaData

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

structure PivotHeightOneSpectrumInfiniteData (V : LamLogCardBoundAdmissibleData hT s d Ω) (pivot : Fin (branchInProof s.σ.g 4)) (A : ℕ) (c δ : ℝ) (o : Ω) where
  q : ℕ
  U : ℕ
  t : BranchCarrier s.σ.g → (V.X o).F
  heightOneSpectrum_8 : HeightOneSpectrum (𝓞 (V.X o).F) → InfiniteGoodLinesPivotData s
  infinitePlaceInProof_4 : InfinitePlace (V.X o).F → InfiniteGoodLinesPivotData s
  q_pos : 0 < q
  hUPos : 0 < U
  singleNeZero : ∀ i, t i ≠ 0
  logBound_14 : Real.log q ≤ c * V.J o
  logLeB : Real.log U ≤ c * V.J o
  hMulBound_12 : ∀ i, ht (t i) ≤ c * V.J o
  hMulLeLog_2 : δ * V.J o / 8 ≤ Real.log q
  powBoundInProof_114 : ∀ (v : InfinitePlace (V.X o).F) a,
    v (t ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ * (q : (V.X o).F)⁻¹ ^ 8) ≤ 2
  pivotInProof_2 : ∀ l, (V.C o).HeightOneSpectrumFiniteInfiniteData (V.f o) (heightOneSpectrum_8 l)
    ((heightOneSpectrum_8 l).evalIff A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) U pivot l
  infinitePlaceInProof_5 : ∀ v, (V.C o).InfinitePlaceInfiniteNormLePivotData (V.f o) (infinitePlaceInProof_4 v)
    ((infinitePlaceInProof_4 v).evalIff A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
    (Real.exp (c * (V.X o).size))

namespace PivotHeightOneSpectrumInfiniteData

variable {V : LamLogCardBoundAdmissibleData hT s d Ω} {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ} {c δ : ℝ} {o : Ω}
  (h : PivotHeightOneSpectrumInfiniteData V pivot A c δ o)

def onePointInfinite : Set (InfiniteGoodLinesPivotData s) := Set.range h.heightOneSpectrum_8 ∪ Set.range h.infinitePlaceInProof_4

abbrev evalIff (t : InfiniteGoodLinesPivotData s) : BranchCarrierCarrier s.σ.g → (V.X o).F :=
  t.evalIff A (fun i => (h.t i)⁻¹) (h.q : (V.X o).F)⁻¹

structure DenMinpolyCondition {Λ : Set (InfiniteGoodLinesPivotData s)} (D : BaseClassesClassesData s Λ (V.X o).F) : Prop where
  hSizeLeN : D.base.hSizeLeN = (h.U : (V.X o).F)⁻¹
  computableGt_4 : D.base.computableGt_4 = (h.q : (V.X o).F)⁻¹
  table : ∀ f η, (D.classes.table f η).IsHomogeneousEvalCondition ((V.C o).fieldIdentity η)
    fun i => h.evalIff f.1 i • (V.C o).jumpInProof (V.f o) η i
  θ : ∀ f a, D.θ f a =
    if f.1.infinite then h.t ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ * (h.q : (V.X o).F)⁻¹ ^ 8 else 1
  M : ∀ f N, N * (V.C o).matrixInProof_319 (V.f o) f.1 (h.evalIff f.1) = 1 → ∀ j, D.M f j =
    h.U * (h.q : (V.X o).F) ^ (8 * f.1.kindInProof) * h.evalIff f.1 (s.inlTwoLe pivot) * N pivot j

end PivotHeightOneSpectrumInfiniteData

end Arithmetic.CurveReduction
