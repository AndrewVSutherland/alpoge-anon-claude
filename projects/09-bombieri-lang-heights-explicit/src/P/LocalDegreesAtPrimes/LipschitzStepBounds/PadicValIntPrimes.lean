import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.SubgroupEquivBoxPminData

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

def MvPolynomialAlgebraicNumbers : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k), E.subalgebraMvPolynomial (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, PadicValIntPureTheory.rangeInProof_2 E ℓ * Real.log ℓ ≤ inrIdentitySubmodule d E

def C2Impl : Prop := ∀ (A : ArithmeticGaussianGeometry) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.subalgebraMvPolynomial ((s : ℚ), 1) →
  E.sections (j + 1) ≤ rationalImage (BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1))
    (BinaryForms.piSubspace fun i : Fin (j + 1) => (E.ringHomBound ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k))

def fEqFinrank : Prop := ∀ (A : ArithmeticGaussianGeometry) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.subalgebraMvPolynomial ((s : ℚ), 1) →
  (A.realize ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.scale (((E.sumR : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).realizeFiltration ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ringHomBound ((s : ℚ), 1))).pt.1

def IsWeightedHomogeneousSingleCondition_2 : Prop := ∀ (A : ArithmeticGaussianGeometry) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), BinaryForms.IsIntegerStepWithin y R →
  (A.pl ℓ).T.BoundedDegreeImpl ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.scale (-((ξ : ℝ) * a)) (A.realize ℓ (y.step a)) ≤ ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.scale (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.scale (-((ξ : ℝ) * a)) (A.realize ℓ (y.step a))) G

def logHeightDistinct : Prop := ∀ (A : ArithmeticGaussianGeometry) (_ : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.subalgebraMvPolynomial (0, 1) → E.subalgebraMvPolynomial ((s : ℚ), 1) →
  dist ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ringHomBound (0, 1)))
    ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ringHomBound ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.sumR / k) * PadicValIntPureTheory.rangeInProof_2 E ℓ

def matrixLeSubmodule : Prop := ∀ (A : ArithmeticGaussianGeometry) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.subalgebraMvPolynomial (0, 1) → E.subalgebraMvPolynomial ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.realize ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j)))
    ((A.pl ℓ).T.subInProof ((G : ℝ) * padicValInt ℓ u) (A.realize ℓ ((E.ringHomBound ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))) ≤
    A.localImageDefectENNReal ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1))

def evalNeEvalEval : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.subalgebraMvPolynomial (0, 1) → E.subalgebraMvPolynomial ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * BoundCondition.logRel A u G ((E.ringHomBound (0, 1)).step a) ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ inrIdentitySubmodule d E

def LieCastCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (n : A.X q),
  (∀ T, A.grpOverPrimes q (cardPos_2 A g T) (g • n) = A.grpOverPrimes q T n) ∧ (∀ T, A.IsStepGenerated T → polynomialInProof_2 d q (g • n) (cardPos_2 A g T) = polynomialInProof_2 d q n T) ∧
  (∀ y, A.IsFiniteStepGenerated y → logInProof_2 d q (g • n) (A.toGaussianGeometry.actFiltration g y) = logInProof_2 d q n y) ∧
  ∀ y z, A.scalarColumnImage q (A.toGaussianGeometry.actFiltration g y) (A.toGaussianGeometry.actFiltration g z) = A.scalarColumnImage q y z

def T2Impl : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).integralIdentity n = 0 → (A.pl q).integralIdentity n' = 0 →
  (∀ T, |polynomialInProof_2 d q n T - polynomialInProof_2 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |logInProof_2 d q n y - logInProof_2 d q n' y| ≤ Real.log q * (radius y.shiftByNegFirstMoment * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.grpOverPrimes q S n - A.grpOverPrimes q T n| ≤ √(RealValuedLattice.rankDistance S T) * dist n L2Point.o) ∧
  (∀ y, A.IsFiniteStepGenerated y → -logInProof_2 d q n y ≤ Real.log q * dist n L2Point.o * radius y.shiftByNegFirstMoment) ∧
  ∀ y w : A.M.F, logInProof_2 d q ((A.pl q).isUnitIffEval w) y ≤ d.D y - Real.log q * conePairing y.shiftByNegFirstMoment w.shiftByNegFirstMoment

def SpanBoundArithmeticActionCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n : A.X q), (A.pl q).integralIdentity n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), logInProof_2 d q n (c • L2Filtration.ofLatticeElement T) = -(c * polynomialInProof_2 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.LogPrimesLogCondition C → 1 ≤ R → A.IsFiniteStepGenerated y → A.IsFiniteStepGenerated z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    logInProof_2 d q n (y ⊞₂ z) ≤ logInProof_2 d q n y + logInProof_2 d q n z + C * R * Real.log (2 * R)

def ArithmeticActionSpanBoundCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.IsStepGenerated S → A.IsStepGenerated T →
  0 ≤ boundConditionPrimesLog A q S T ∧ polynomialInProof_2 d q n S + polynomialInProof_2 d q n T + boundConditionPrimesLog A q S T ≤ polynomialInProof_2 d q n (S ⊔ T) + polynomialInProof_2 d q n (S ⊓ T) + 4

def PrimesIntegralIdentityCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).integralIdentity n = 0 → A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R → 0 < L →
  A.IsFiniteStepGenerated (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) ∧ BinaryForms.IsIntegerStepWithin (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ radius (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).shiftByNegFirstMoment ≤ radius y.shiftByNegFirstMoment ∧
  (∀ P, A.reduceFiltration P (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) = Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) (A.reduceFiltration P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    logInProof_2 d q n (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) - logInProof_2 d q n y ≤ L * polynomialInProof_2 d q n (y.step c)

def PrimesSubCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (_ : ArakelovDegree A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.IsStepGenerated U → A.IsStepGenerated U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → BoundCondition.logRel A m φ U U' ≤ BoundCondition.logRel A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    BoundCondition.logRel A m φ (U ⊔ U') V ≤ BoundCondition.logRel A m φ U V + BoundCondition.logRel A m φ U' V + boundConditionPrimesLog A q U U' ∧
    BoundCondition.logRel A m φ V (U ⊓ U') ≤ BoundCondition.logRel A m φ V U + BoundCondition.logRel A m φ V U' + boundConditionPrimesLog A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * RealValuedLattice.rel U U' - BoundCondition.logRel A (m f) (φ f) U U') ≤ boundConditionPrimesLog A q U U'

def LatticeSubmoduleCondition_2 : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : submoduleInProof_6 α, x.ForAllDataInProof ok → BoundCondition.submoduleInProof_177 x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : submoduleInProof_6 α, x.ForAllDataInProof ok → x'.ForAllDataInProof ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : submoduleInProof_6 α, x.ForAllDataInProof ok → BoundCondition.submoduleInProof_177 x ≤ N → -f (x.eval v) ≤ (3 * BoundCondition.submoduleInProof_177 x - 2) * e) ∧
  ∀ x x' : submoduleInProof_6 α, x.ForAllDataInProof ok → x'.ForAllDataInProof ok → BoundCondition.submoduleInProof_177 x + BoundCondition.submoduleInProof_177 x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (BoundCondition.submoduleInProof_177 x + BoundCondition.submoduleInProof_177 x') * e

end Arithmetic.E.ValuationSubringMvPolynomial
