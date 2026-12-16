import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

def mvPolynomialInProof_269 (r : ℕ) : MvPolynomial (LtImpl r) ℤ := finrankEqSubmodule r 0 * (finrankEqSubmodule r 2 * X (LtImpl.q 1) + X LtImpl.eighthPowerDifference ^ r * finrankEqSubmodule r 1 * X (LtImpl.q 2))
def mvPolynomialInProof_246 (r : ℕ) : MvPolynomial (LtImpl r) ℤ := finrankEqSubmodule r 1 * (finrankEqSubmodule r 2 * X (LtImpl.q 0) - X LtImpl.coeffGt ^ r * finrankEqSubmodule r 0 * X (LtImpl.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def isoLin : idealMvPowerSeries K (arithmeticInProof_2 r m) →ₐ[K] idealMvPowerSeries K (arithmeticInProof_2 r m) :=
  ev (p := p) K (arithmeticInProof_2 r m) fun y => if y = LtImpl.aevalEqCoeff then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.aevalEqCoeff + aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_269 r)
    else if y = LtImpl.b0Impl then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.b0Impl + aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_246 r) else aevalIdentity p (arithmeticInProof_2 r m) K y
def mvPolynomialInProof_72 : idealMvPowerSeries K (arithmeticInProof_2 r m) →ₐ[K] idealMvPowerSeries K (arithmeticInProof_2 r m) :=
  ev (p := p) K (arithmeticInProof_2 r m) fun y => if y = LtImpl.aevalEqCoeff then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.aevalEqCoeff - aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_269 r)
    else if y = LtImpl.b0Impl then aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.b0Impl - aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_246 r) else aevalIdentity p (arithmeticInProof_2 r m) K y
end

def elimInr_44 {r m : ℕ} (y : LtImpl r) : elimInr (arithmeticInProof_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

def SubmoduleElimInrCondition (p r s l m : ℕ) (a : ProjectiveVarietiesCondition (arithmeticInProof_2 r m)) : Prop :=
  1 ≤ asIdealEqP p (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory.ex r j →
      (ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory.ex r j - 1) * (submoduleInProof_26 m * (l - (2 * s + 1))) * p ^ m ≤ a (elimInr_44 (LtImpl.u v j))

def PrimeMvPolynomialCondition_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (X ⟨(LtImpl.aevalEqCoeff, j), hj⟩) = (aevalAevalIdentity p _ r m 0).coeff j ∧
    mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (X ⟨(LtImpl.b0Impl, j), hj⟩) = (aevalAevalIdentity p _ r m 1).coeff j) ∧
  (∀ (y : LtImpl r) (j : ℕ) (hj : j < m + 1), y ≠ LtImpl.aevalEqCoeff → y ≠ LtImpl.b0Impl →
    mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)), 0 ≤ x → Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ 1 x →
    mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)), 0 ≤ y → Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ 1 x →
    Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) y →
    isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) y

def PrimeSubfieldCondition_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)))
  (Pt : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ submoduleInProof_14 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m) P =
      (grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference) ^ submoduleUniv_2 r s l m * Pt →
  ∀ a ∈ (isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Pt).support, SubmoduleElimInrCondition p r s l m a

def PrimeSubfieldCondition_34 : Prop := PrimeCharPCondition_15 → PrimeMvPolynomialCondition_57 → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → submoduleUniv_3 r s l m ≤ k →
  Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ 1 (((r + 1) * (2 * submoduleInProof_26 m * (l + s)) : ℕ) : ℝ) →
  Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) ((2 * submoduleInProof_26 m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q).support, SubmoduleElimInrCondition p r s l m a) →
  Q ∈ (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {grpOver_2 p _ r m LtImpl.maxLeRange ^ (submoduleInProof_26 m * (l - (2 * s + 1)))} ⊔
    submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k) * submoduleDep p (arithmeticInProof_2 r m) _ 1 (submoduleUniv_3 r s l m)

def PrimeSubfieldCondition_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (Pt : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.aevalEqCoeff}) ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) →
  Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.b0Impl}) ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) →
  Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.coeffGt}) ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.eighthPowerDifference}) ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ)) 0 →
  Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ 1 (((r + 1) * (2 * submoduleInProof_26 m * (l + s)) : ℕ) : ℝ) ∧
    Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) ((2 * submoduleInProof_26 m * (l + s) : ℕ) : ℝ)

def PrimeSubfieldCondition_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (Pt succPos_3 : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)),
  (grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference) ^ g * Pt = (grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference) ^ g * succPos_3 → Pt = succPos_3

theorem hESubmoduleUniv (hR : PrimeCharPCondition_15) (depInProof_133 : PrimeMvPolynomialCondition_57) (factInProof_2 : PrimeSubfieldCondition_39) (hA : PrimeSubfieldCondition_34) (hF : PrimeSubfieldCondition_19) (hcomapEq : PrimeSubfieldCondition_35)
    (hU : PrimeSubfieldCondition_37) : PrimeSubfieldCondition_24 := by
  intro p _ r s l m k P Pt hr hl hp hk hP hE
  obtain ⟨succPos_3, hEImpl, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : Pt = succPos_3 := hU p r m (submoduleUniv_2 r s l m) Pt succPos_3 (hE.symm.trans hEImpl)
  subst e
  obtain ⟨hAlgebraMapEqHd, hDistGtInl⟩ := hcomapEq p r s l m Pt hr hl h1 h2 h3 h4 h5
  exact hA hR depInProof_133 p r s l m k Pt hr hl hk hAlgebraMapEqHd hDistGtInl (factInProof_2 p r s l m P Pt hr hl hp hP hE)

end Arithmetic.A
