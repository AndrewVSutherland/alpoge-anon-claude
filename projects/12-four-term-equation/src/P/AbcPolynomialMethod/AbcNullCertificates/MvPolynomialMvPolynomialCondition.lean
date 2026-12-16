import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.Arithmetic

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

def SubmoduleUnivCondition_2 : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < powEqMul d r s l m κ ∧ κ < powEqMul d r s l m κ ∧ submoduleUniv_3 r s l m ≤ powEqMul d r s l m κ

def PrimeCharPCondition_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  grpOver p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (rel r j)) ∈ submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k

def PrimeSubmoduleCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k).map (boxInProof_3 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m i).toLinearMap ≤
      submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k ∧
    (∀ f : MvPolynomial (LtImpl r) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p), boxInProof_3 p _ d r m i (grpOver p (arithmeticInProof_2 r m) _ f) =
      grpOver p (arithmeticInProof_59 d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : LtImpl r → ℝ) (x : ℝ) (Q : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)), Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ τ x →
      boxInProof_3 p _ d r m i Q ∈ submoduleDep p (arithmeticInProof_59 d r m) _ (fun y => τ y.1) x

def PrimeSubfieldCondition_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ submoduleInProof_14 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ Pt : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m),
    ev (p := p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m) P =
      (grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference) ^ submoduleUniv_2 r s l m * Pt ∧
    Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.aevalEqCoeff}) ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.b0Impl}) ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.coeffGt}) ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 {LtImpl.eighthPowerDifference}) ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ submoduleDep p (arithmeticInProof_2 r m) _ (valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ)) 0

def PrimeSubfieldCondition_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)))
  (Pt : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → submoduleUniv_3 r s l m ≤ k →
  P ∈ submoduleInProof_14 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m) P =
      (grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference) ^ submoduleUniv_2 r s l m * Pt →
  Pt ∈ (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {grpOver_2 p _ r m LtImpl.maxLeRange ^ (submoduleInProof_26 m * (l - (2 * s + 1)))} ⊔
    submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k) * submoduleDep p (arithmeticInProof_2 r m) _ 1 (submoduleUniv_3 r s l m)

def PrimeLocalResolutionDataCondition : Prop := SubmoduleUnivCondition_2 → PrimeCharPCondition_15 → PrimeSubmoduleCondition_2 → PrimeSubfieldCondition_19 → PrimeSubfieldCondition_24 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  grpOver p _ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) h ∈ submoduleInProof_123 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : LtImpl r → ℝ, (∀ x, 0 ≤ τ x) →
  grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ 0) ∈
    (submoduleInProof_180 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 ⊔
      submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k) * submoduleDep p (arithmeticInProof_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ)

def MvPolynomialIsHomogeneousCondition_16 : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (LtImpl r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (LtImpl.c, i) ^ δ * X (LtImpl.m, i) ^ G =
      mvPolynomialInProof_63 K d r h i * Q₁ + X (LtImpl.c, i) ^ G * Q₂ + mvPolynomialInProof_297 K d r 4 i * Q₃ + mvPolynomialInProof_297 K d r 5 i * Q₄

def PrimeMvPolynomialCondition_41 : Prop := PrimeCharPCondition_15 → PrimeSubmoduleCondition_2 → MvPolynomialIsHomogeneousCondition_16 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ (j + 1)) ∈
    (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {(∏ i, grpOver p (arithmeticInProof_59 d r m) _ (X (LtImpl.c, i))) ^ subgroupEquiv d κ (j + 1)} ⊔
      submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k ⊔
      Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ j)}) *
    submoduleDep p (arithmeticInProof_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ)

def PrimeMvPolynomialCondition_48 : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : LtImpl r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ j) ∈ submoduleDep p (arithmeticInProof_59 d r m) _ 1 (powEqMul d r s l m κ : ℝ) ∧
  grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ j) ∈
    submoduleDep p (arithmeticInProof_59 d r m) _ (fun x => τ x.1) (gam d r s l m κ τ j)

def PrimeSubfieldCondition_28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k kkImpl : ℕ) (τ : LtImpl r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_59 d r m)), 1 ≤ d → 2 * kkImpl ≤ k →
  F 0 ∈ (submoduleInProof_180 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k τ γ g 1 ⊔ submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k) *
    submoduleDep p (arithmeticInProof_59 d r m) _ 1 (kkImpl : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {(∏ i, grpOver p (arithmeticInProof_59 d r m) _ (X (LtImpl.c, i))) ^ g (j + 1)} ⊔
      submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k ⊔ Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {F j}) * submoduleDep p (arithmeticInProof_59 d r m) _ 1 (kkImpl : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ submoduleDep p (arithmeticInProof_59 d r m) _ 1 (k : ℝ) ∧ F j ∈ submoduleDep p (arithmeticInProof_59 d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ submoduleInProof_180 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k τ γ g (d + 1)

def MvPolynomialMvPolynomialCondition : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  mvPolynomialInProof_43 K d r h κ δ d = ∏ i, X (LtImpl.c, i) ^ univErase_4 d κ δ i * X (LtImpl.m, i) ^ arithmeticInProof_115 d κ i

end Arithmetic.A
