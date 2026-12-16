import P.LocalDegreesAtPrimes.LipschitzStepBounds.PostCarrier
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework RadialMetricAction NumberField Module modularFormCard

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* WittVectorSubfieldCarrier P

def Pair.finrankBound {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* AlgebraicClosureZMod π.1 := WittVector.constantCoeff.comp π.2

def NumberFieldPrimesCondition : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def PrimesMatrixCondition (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod P)) (S : A.M.Sub ι),
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P S).map t)

def DegCondition : Prop := Nonempty ArithmeticGaussianGeometry → ∃ A : ArithmeticGaussianGeometry, PrimesMatrixCondition A

abbrev mvPolynomialFractionRing {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure NumberFieldPrimesPlaceDegData (A : ArithmeticGaussianGeometry) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends GaussianGeometry 𝔽 where
  pl : Nat.Primes → GeometryPlace (M.Sub Unit)
  hUnivIdentity : ∀ ℓ, (pl ℓ).B = Set.univ
  normLeN : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SubmoduleSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.scale (padicValInt ℓ q) S
  grpOver : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSubmoduleSystem.Sub ι
  hGrpOverIdentity_2 : ∀ ℓ S, grpOver ℓ S = (pl ℓ).realize S
  hGrpOverIdentity : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.IsPure (grpOver ℓ S) ∧ (pl ℓ).T.localRank (grpOver ℓ S) = FiniteMassSubmoduleSystem.rank S
  subInProof_17 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    grpOver ℓ (S.directSum S' : M.Sub (ι ⊕ κ)) = (grpOver ℓ S).directSum (grpOver ℓ S')
  grpOverIdentity : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    grpOver ℓ (S ⊓ S'.comap (intMatrixCast 𝔽 t)) = grpOver ℓ S ⊓ (grpOver ℓ S').comap t
  aevalEqValuationSubring : ∀ ℓ, (pl ℓ).T.Action (renamingGroup MixedAlphabetIndex)
  hAppEqGrpOver : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (aevalEqValuationSubring ℓ).app g (grpOver ℓ S) = grpOver ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toSubmoduleSystem.Sub ι → (pl ℓ).T.toSubmoduleSystem.Sub κ
  matrixInProof_101 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (intMatrixCast (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  matrixSub_2 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (grpOver ℓ S) ≤ grpOver ℓ (S.map (mvPolynomialFractionRing t))
  hADistinct : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (grpOver ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  finrankBoundPolynomialIdentity : ∀ π {ι} [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := (A.res π.1).M) (red π S) = FiniteMassSubmoduleSystem.rank S
  polynomialIdentityEqFinrankBound : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  polynomialIdentityIdentity_3 : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.directSum S' : M.Sub (ι ⊕ κ)) = (red π S).directSum (red π S')
  pairMatrix : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.finrankBound) ≤ red π (S.map (mvPolynomialFractionRing t))
  polynomialIdentityBound : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (intMatrixCast 𝔽 t))) ((red ⟨P, τ⟩ S).map (intMatrixCast _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (grpOver P (S.map (intMatrixCast 𝔽 t))) ((grpOver P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  hEqInProof_11 : ∀ U, FiniteMassSubmoduleSystem.rank (ext U) = FiniteMassSubmoduleSystem.rank U
  ext_top : ext ⊤ = ⊤
  hMap_44 : ∀ U, A.IsStepGenerated U → toGaussianGeometry.IsStepGenerated (ext U)
  hRedIdentity : ∀ π U, red π (ext U) = A.red π.1 U

namespace NumberFieldPrimesPlaceDegData
variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def relGrpOver (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.grpOver ℓ (S.map (intMatrixCast F t))) ((B.grpOver ℓ S).map t)
def primesENNReal (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.relGrpOver ℓ t S
def rankLeMinpoly (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.relGrpOver ℓ t S).toReal
theorem redEqTop_2 (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  CompleteRankLattice.aEqTop (L := (A.res π.1).M.Sub Unit) (((B.finrankBoundPolynomialIdentity π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def resInProof (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  L2Filtration.mapRankPreserving (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.finrankBoundPolynomialIdentity π) (B.redEqTop_2 π) y
def derivationInProof_8 (y : A.M.F) : B.M.F := L2Filtration.mapRankPreserving (L' := B.M.Sub Unit) B.ext B.hEqInProof_11 B.ext_top y
def RangeStepCondition (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toGaussianGeometry.IsStepGenerated (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toLatticeSystem.X
instance (ℓ : Nat.Primes) : MulAction (renamingGroup MixedAlphabetIndex) (B.X ℓ) := (B.aevalEqValuationSubring ℓ).mulActionInProof
instance (ℓ : Nat.Primes) : IsIsometricSMul (renamingGroup MixedAlphabetIndex) (B.X ℓ) := ⟨(B.aevalEqValuationSubring ℓ).isometryInProof_3⟩
abbrev cardPos_2 (g : renamingGroup MixedAlphabetIndex) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def relGrpOver_2 (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.grpOver ℓ (S ⊔ S')) (B.grpOver ℓ S ⊔ B.grpOver ℓ S')).toReal
def withZeroMultiplicative (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.relGrpOver_2 ℓ S S'
def boundConditionPrimesLog (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.withZeroMultiplicative S S' - Real.log q * B.relGrpOver_2 q S S'
def scalarColumnImage (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.grpOver ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.grpOver ℓ (y.step a ⊓ z.step (c - a)))).toReal
def grpOverPrimes (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.limUnderAtTop_2 (B.grpOver ℓ S) n.pt.1
def relToReal_2 (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def indepConditionNorm (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.relToReal_2 ℓ a U U'
def matrixSupportMonomial (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).isUnitIffEval x) - conePairing x.shiftByNegFirstMoment z.shiftByNegFirstMoment
structure SupportMonomialDataMatrixDegData (k : ℕ) extends BinaryForms.Data B.M k where
  existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = intMatrixCast F (existsIsUnitFactorial v)
  one : ∀ v, (existsIsUnitFactorial v).det = 1
  fin : ∀ v, B.RangeStepCondition (z v)
  H : ℕ
  bound : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ H
def SupportMonomialDataMatrixDegData.ResCondition {B : NumberFieldPrimesPlaceDegData A F} {k} (E : B.SupportMonomialDataMatrixDegData k) (π : Pair F) (E' : BinaryForms.Data (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = intMatrixCast _ (E.existsIsUnitFactorial v)) ∧ (∀ v, E'.z v = B.resInProof π (E.z v)) ∧ E'.R = E.R
end NumberFieldPrimesPlaceDegData

def normFinrankPadicValInt {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  normFinrank a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def logFinrank_2 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F

structure NumberFieldDegSubDegData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.IsStepGenerated S → B.primesENNReal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.IsStepGenerated S → deg S ≤ 0
  directSumSubmodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.IsStepGenerated S → B.IsStepGenerated S' →
    deg (S.directSum S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.IsStepGenerated S →
    deg (S.map (reindexMatrix F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.IsStepGenerated S → deg ((B.act.hom g).app ι S) = deg S
  evalDistinct : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.IsStepGenerated S → Function.Injective g.mulVec →
    deg S + B.rankLeMinpoly g S - FiniteMassSubmoduleSystem.rank S * Real.log (maxEntryNatAbs g) - logRowSupportCost g ≤ deg (S.map (intMatrixCast F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.IsStepGenerated S →
    deg S + B.rankLeMinpoly (projLeftMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.comap (intMatrixCast F (inclRightMatrix ι κ)) : B.M.Sub κ) + deg (S.map (intMatrixCast F (projLeftMatrix ι κ)) : B.M.Sub ι)
  matrixSub_7 : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.IsStepGenerated S → Function.Injective g.mulVec →
    (∀ k i, varLocalHeight (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (mvPolynomialFractionRing g) : B.M.Sub ι)
  hDegIdentity : ∀ U, A.IsStepGenerated U → deg (B.ext U) = d.deg U

def NumberFieldCondition_33 : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (F : Type) [Field F] [NumberField F], PrimesMatrixCondition A →
  ∃ B : NumberFieldPrimesPlaceDegData A F, Nonempty (NumberFieldDegSubDegData d B)

end Arithmetic.AllDegreesForm
