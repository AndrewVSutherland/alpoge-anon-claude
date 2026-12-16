module
public import P.SmallPlaneModels.ChartEquations.SpecCommRingCatCondition
public import P.SmallPlaneModels.ChartEquations.MemBijectiveKerBoundedLaData
public import P.SmallPlaneModels.ChartEquations.DependsOnMeasureCondition
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm
import P.SmallPlaneModels.SectionLatticeNorms.AsIdealLeLog

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {d : ℕ}

structure SizeLeSizeAdmissibleAdmissibleData (s : BasisBranchData) (d : ℕ) (Ω : Type) : Type 1 where
  normLePow : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d
  X : Ω → BaseRedAlgebraMapOnFunData s.σ.g d
  J : Ω → ℝ
  e : ∀ o, Fin (corollariesLogCotangent s.σ.g d) → (X o).K
  C : ∀ o, PairHeightOneSpectrumRangeLaData normLePow (X o) (e o)
  size_le : ∀ o, (X o).size ≤ J o
  admissible : ∀ o, (X o).SubmoduleReductionData (J o) (e o)
  aevalMemValuationSubring : ∀ i, (fun o => (C o).π.coeff i) ∈ subringInProof_31 (fun o => (X o).F) J
  isRightMembership : ∀ i, (fun o => (C o).a i) ∈ subringInProof_31 (fun o => (X o).F) J

abbrev SizeLeSizeAdmissibleAdmissibleData.SubringCarrier {Ω : Type} (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) : Type := subringInProof_31 (fun o => (V.X o).F) V.J

abbrev SizeLeSizeAdmissibleAdmissibleData.valueImpl {Ω : Type} (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) (o : Ω) : V.SubringCarrier →+* (V.X o).F :=
  subringInProof_31.valueImpl o

structure LamLogCardBoundAdmissibleData (hT : LogConditionLeafData) (s : BasisBranchData) (d : ℕ) (Ω : Type) : Type 1 extends SizeLeSizeAdmissibleAdmissibleData s d Ω where
  f : ∀ o, BranchCarrier s.σ.g → (X o).K
  lam : Ω → BranchCarrier s.σ.g → ℝ
  logInProof : ℕ
  cardBound : ℝ
  reduced : ∀ o (k : ValuationSubringNeZeroUnitGermData s.σ.g), SubmoduleInfinitePlaceLamNormLeData ((X o).bijectiveKer k.1) (((C o).matrixCard hT).iffLinearIndependentSubmodule ((X o).bijectiveKer k.1) k.1)
    (((C o).matrixCard hT).norm s.logInProof_14 k.1) (logInProof * ((discr (X o).F).natAbs : ℝ) ^ logInProof) (fun a => f o ⟨k, a⟩)
    fun a => lam o ⟨k, a⟩
  bounded : ∀ i, MemBijectiveKerBoundedLaData X J e (normLePow s.σ.chartSize) i.1.1 fun o => f o i
  lamStrictBound : ∀ o i, 0 < lam o i
  logLeT : ∀ o i, |Real.log (lam o i)| ≤ cardBound * J o

theorem BaseRedAlgebraMapOnFunData.oneLeMax {g : ℕ} (X : BaseRedAlgebraMapOnFunData g d) : 1 ≤ X.size :=
  oneBound_74 _

theorem BaseRedAlgebraMapOnFunData.arithmeticLeSize {g : ℕ} (X : BaseRedAlgebraMapOnFunData g d) : Arithmetic.modularFormCard.logDiscr X.F ≤ X.size :=
  logBound_100 _

theorem SizeLeSizeAdmissibleAdmissibleData.logBound_2 {Ω : Type} (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) (o : Ω) : 1 ≤ V.J o :=
  (V.X o).oneLeMax.trans (V.size_le o)

theorem aLeMax_3 (a : ℝ) : a ≤ 1 * max 1 a := by
  rw [one_mul]
  exact le_max_right _ _

private def subringInProof_31.toFunMapOne_9 {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) :
    subringInProof_31 F H →+* subringInProof_31 (fun o => F (φ o)) H' where
  toFun x := ⟨fun o => x.1 (φ o), subringInProof_31.homogeneousComponentMemGen φ C hH x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem subringInProof_64.homogeneousComponentMemGen {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}
    (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) {w : ∀ o, K o}
    (hw : w ∈ subringInProof_64 F H x y) :
    (fun o => w (φ o)) ∈ subringInProof_64 (fun o => F (φ o)) H' (fun o => x (φ o)) (fun o => y (φ o)) := by
  obtain ⟨P, Q, h⟩ := hw
  set ψ := subringInProof_31.toFunMapOne_9 (F := F) φ C hH
  have logHeightLeFinrank : ∀ (R : (subringInProof_31 F H)[X][Y]) o, subringInProof_132 (fun o => x (φ o)) (fun o => y (φ o)) o
      (R.map (mapRingHom ψ)) = subringInProof_132 x y (φ o) R := fun R o => by
    simp only [subringEqAevalAeval, Polynomial.map_map, Polynomial.mapRingHom_comp]
    rfl
  exact ⟨P.map (mapRingHom ψ), Q.map (mapRingHom ψ), fun o => by rw [logHeightLeFinrank, logHeightLeFinrank]; exact h (φ o)⟩
theorem MemBijectiveKerBoundedLaData.comapSubmodule {g : ℕ} {Ω Ω' : Type} {X : Ω → BaseRedAlgebraMapOnFunData g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (corollariesLogCotangent g d) → (X o).K} {c : ℕ} {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {k : ℕ}
    {t : ∀ o, (X o).K} (h : MemBijectiveKerBoundedLaData X J e la k t) (φ : Ω' → Ω) :
    MemBijectiveKerBoundedLaData (fun o => X (φ o)) (fun o => J (φ o)) (fun o => e (φ o)) la k fun o => t (φ o) :=
  ⟨fun o => h.mem (φ o), subringInProof_64.homogeneousComponentMemGen φ 1 (fun _ => aLeMax_3 _) h.bounded⟩

def SizeLeSizeAdmissibleAdmissibleData.comapSubmodule {Ω Ω' : Type} (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) (φ : Ω' → Ω) : SizeLeSizeAdmissibleAdmissibleData s d Ω' where
  normLePow := V.normLePow
  X o := V.X (φ o)
  J o := V.J (φ o)
  e o := V.e (φ o)
  C o := V.C (φ o)
  size_le o := V.size_le (φ o)
  admissible o := V.admissible (φ o)
  aevalMemValuationSubring i := subringInProof_31.homogeneousComponentMemGen (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).π.coeff i) φ 1 (fun _ => aLeMax_3 _) (V.aevalMemValuationSubring i)
  isRightMembership i := subringInProof_31.homogeneousComponentMemGen (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).a i) φ 1 (fun _ => aLeMax_3 _) (V.isRightMembership i)

def LamLogCardBoundAdmissibleData.comapSubmodule {hT : LogConditionLeafData} {Ω Ω' : Type} (V : LamLogCardBoundAdmissibleData hT s d Ω) (φ : Ω' → Ω) :
    LamLogCardBoundAdmissibleData hT s d Ω' where
  toSizeLeSizeAdmissibleAdmissibleData := V.toSizeLeSizeAdmissibleAdmissibleData.comapSubmodule φ
  f o := V.f (φ o)
  lam o := V.lam (φ o)
  logInProof := V.logInProof
  cardBound := V.cardBound
  reduced o := V.reduced (φ o)
  bounded i := (V.bounded i).comapSubmodule φ
  lamStrictBound o := V.lamStrictBound (φ o)
  logLeT o := V.logLeT (φ o)

structure BasisBranchData.LinearIndependentCondition (s : BasisBranchData) : Prop where
  largeImpl : s.β.toAffinePoint_2
  indepFunGt : s.β.DependsOnMeasureCondition
  injective : Function.Injective (Sum.elim (fun cjImpl : s.σ.Γ × Fin 3 => s.σ.s cjImpl.1 cjImpl.2) s.basis)
  ne : ∀ l i, s.β.inlInf l ≠ s.basis i

end Arithmetic.CurveReduction
