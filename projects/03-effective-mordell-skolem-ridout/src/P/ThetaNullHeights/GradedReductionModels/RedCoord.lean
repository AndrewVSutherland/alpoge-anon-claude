module
public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

structure UltrafilterTendstoTendstoCharZero (k : Type) [Field k] where
  Base : Type
  Red : Type
  EtaleCoordinates : Type
  Func : Type
  SubfieldWittVectorCondition : Type
  Frame : Type
  Coord : Type
  [subringInProof_205 : CommRing Base]
  [redInProof_21 : CommRing Red]
  [redInProof_19 : Algebra k Red]
  [redInProof_20 : Fintype SubfieldWittVectorCondition]
  [funcInProof : Fintype Func]
  [coordInProof_19 : Fintype Coord]
  [coordInProof_18 : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  maxMaxCandidateOrder : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [submoduleIdentity : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  naturalInProof_7 : ℕ
  hRedMemGrade_2 : ∀ f, red (jacobian f) ∈ grade naturalInProof_7
  integerInProof_5 : ℤ
  monicConditionFactorial : ℤ
  integerInProof_2 : ℤ

attribute [instance] UltrafilterTendstoTendstoCharZero.subringInProof_205 UltrafilterTendstoTendstoCharZero.redInProof_21 UltrafilterTendstoTendstoCharZero.redInProof_19 UltrafilterTendstoTendstoCharZero.redInProof_20
  UltrafilterTendstoTendstoCharZero.funcInProof UltrafilterTendstoTendstoCharZero.coordInProof_19 UltrafilterTendstoTendstoCharZero.coordInProof_18 UltrafilterTendstoTendstoCharZero.submoduleIdentity

variable {k : Type} [Field k]

abbrev UltrafilterTendstoTendstoCharZero.RankFuncCarrier (𝒮 : UltrafilterTendstoTendstoCharZero k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.SubfieldWittVectorCondition)

def UltrafilterTendstoTendstoCharZero.expBound (𝒮 : UltrafilterTendstoTendstoCharZero k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.integerInProof_5 + (𝒮.dim + 𝒮.rank) * 𝒮.monicConditionFactorial +
    p * (𝒮.integerInProof_2 + 𝒮.dim * 𝒮.naturalInProof_7)

structure ModelInProof (𝒮 : UltrafilterTendstoTendstoCharZero k) (R : Type) [CommRing R] [Algebra k R] where
  carrierInProof_5 : Type
  Lift : Type
  Total : Type
  [carrierInProof_40 : CommRing carrierInProof_5]
  [liftInProof_72 : CommRing Lift]
  [totalInProof_2 : CommRing Total]
  [algebraMapToAlgebra_4 : Algebra 𝒮.Base carrierInProof_5]
  [liftAlgebra : Algebra carrierInProof_5 Lift]
  [totalInProof : Algebra R Total]
  subgroupGtArithmeticAction : BaseRedAlgebraMapOnFunData 𝒮.dim 𝒮.order 𝒮.maxMaxCandidateOrder 𝒮.EtaleCoordinates carrierInProof_5 Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  hBaseEqCoord : ∀ t, subgroupGtArithmeticAction.base (algebraMap 𝒮.Base carrierInProof_5 t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ carrierInProof_5
  formallySmoothBase : Algebra.FormallySmooth 𝒮.Base carrierInProof_5
  partDerivative : ∀ f, PartDerivationExpandOnFunData ℤ (fun i => algebraMap 𝒮.Base carrierInProof_5 (𝒮.frame f i))
    (algebraMap 𝒮.Base carrierInProof_5 (𝒮.jacobian f))
  funcDualNumber : subgroupGtArithmeticAction.FuncFormFormsOnFunData 𝒮.Func 𝒮.SubfieldWittVectorCondition
  formForms : funcDualNumber.IsAlgClosedPrimeCondition 𝒮.rank

attribute [instance] ModelInProof.carrierInProof_40 ModelInProof.liftInProof_72 ModelInProof.totalInProof_2 ModelInProof.algebraMapToAlgebra_4
  ModelInProof.liftAlgebra ModelInProof.totalInProof

structure ModelInProof.ModelOnBaseAlgebraMapRedData {𝒮 : UltrafilterTendstoTendstoCharZero k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : ModelInProof 𝒮 R) (M' : ModelInProof 𝒮 R')
    extends M.subgroupGtArithmeticAction.OnBaseAlgebraMapRedOnFunData M'.subgroupGtArithmeticAction where
  hOnBaseEqAlgebraMap : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.carrierInProof_5 t
  hMvPolynomialEqCoord : ∀ a, mvPolynomialInProof_36 (M.coord a) = M'.coord a
  injectiveMvPolynomial_2 : Function.Injective mvPolynomialInProof_36
  compatible : M.funcDualNumber.OnFunFuncCondition M'.funcDualNumber toOnFunMatrixMatrixOnFunData 1 1
  hMatrixEqAlgebraMap : matrix.det = 1

structure ModelInProof.ModelRedGradeData {𝒮 : UltrafilterTendstoTendstoCharZero k} {R : Type} [CommRing R] [Algebra k R] (M : ModelInProof 𝒮 R)
    (Γ : M.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun) (t : kˣ) extends M.subgroupGtArithmeticAction.OnFunMatrixMatrixOnFunData M.subgroupGtArithmeticAction where
  redInProof_5 : 𝒮.Red →ₐ[k] 𝒮.Red
  hGradeEqPow : ∀ d, ∀ a ∈ 𝒮.grade d, redInProof_5 a = (t : k) ^ d • a
  hMvPolynomialEqCoord : ∀ a, mvPolynomialInProof_36 (M.coord a) = M.coord (redInProof_5 a)
  hDegreeMembership : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.subgroupGtArithmeticAction.red v) = algebraMap k R ((t : k) ^ d) • M.subgroupGtArithmeticAction.red v
  compatible : M.funcDualNumber.OnFunFuncCondition M.funcDualNumber toOnFunMatrixMatrixOnFunData (algebraMap k R (t ^ 𝒮.integerInProof_5))
    (algebraMap k R (t ^ 𝒮.monicConditionFactorial))
  hMatrixEqAlgebraMap : matrix.det = algebraMap k R (t ^ 𝒮.integerInProof_2)

structure GenIndexLocRedData (𝒮 : UltrafilterTendstoTendstoCharZero k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [genInProof_29 : CommRing Gen]
  [nontrivialGen : Nontrivial Gen]
  [genInProof_27 : Algebra k Gen]
  [subringInProof_143 : ∀ a, CommRing (Loc a)]
  [locInProof_73 : ∀ a, Algebra k (Loc a)]
  gen : ModelInProof 𝒮 Gen
  loc : ∀ a, ModelInProof 𝒮 (Loc a)
  res : ∀ a, (loc a).ModelOnBaseAlgebraMapRedData gen
  coord_injective : Function.Injective gen.coord
  univLeAdd : ∀ z : Gen, (∀ a, ∃ w, (res a).mvPolynomialInProof_36 w = z) → ∃ w, gen.coord w = z
  isUnitGen : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).funcDualNumber.ArithmeticCondition
  depInProof_18 : gen.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun
  hAlgebraMapMemDep : ∀ f i, algebraMap _ gen.carrierInProof_5 (𝒮.frame f i) ∈ depInProof_18.integerInProof_6 1
  toAlgebraSubtype : ∀ t, gen.ModelRedGradeData depInProof_18 t

attribute [instance] GenIndexLocRedData.genInProof_29 GenIndexLocRedData.nontrivialGen GenIndexLocRedData.genInProof_27 GenIndexLocRedData.subringInProof_143
  GenIndexLocRedData.locInProof_73

namespace GenIndexLocRedData

variable {𝒮 : UltrafilterTendstoTendstoCharZero k} (𝒜 : GenIndexLocRedData 𝒮) {A : Type} [CommRing A]

def ElimCondition_2 (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def RegularImpl (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).subgroupGtArithmeticAction.chartImpl (𝒜.loc a).subgroupGtArithmeticAction.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).funcDualNumber.finrankEqLogHeight y
      ((𝒜.loc a).subgroupGtArithmeticAction.formsInProof ((𝒜.loc a).funcDualNumber.func (β b)))

end GenIndexLocRedData

noncomputable def UltrafilterTendstoTendstoCharZero.valueImpl (𝒮 : UltrafilterTendstoTendstoCharZero k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure GenIndexLocRedData.WittVectorMvPolynomialCondition {𝒮 : UltrafilterTendstoTendstoCharZero k} (𝒜 : GenIndexLocRedData 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.expBound p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.ElimCondition_2 x →
    MapAddDepMapMulLeftEqAddData p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.valueImpl x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.valueImpl x δ f' (P f')

def PrimeCharPCondition_75 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮), ∃ P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.WittVectorMvPolynomialCondition p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.RegularImpl x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def PrimeCharPCondition_83 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.RegularImpl (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.WittVectorMvPolynomialCondition p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end Arithmetic.AbelianHeights.PDerivationLifts
