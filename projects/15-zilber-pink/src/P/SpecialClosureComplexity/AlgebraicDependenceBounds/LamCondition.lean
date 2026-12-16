import P.SpecialClosureComplexity.AlgebraicDependenceBounds.IsCoveringMapOnBall

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

structure MvPolynomialSubringLinLamData (D : Dt) {r : ℕ} (w : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (G : MatrixMvPolynomialCondition D.n ℝ → ℂ) (Q : ℕ) (B : ℝ) (A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ)
    (q : Fin (existsFderivContDiff D) → MvPolynomial (Fin (existsFderivContDiff D)) subringInProof_16) (d : ℂ) : Prop where
  d0 : d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d ∧ (Q : ℝ) ≤ B
  lin : AddSubgroupEncardCondition z A ∧ (∀ j i, A j i ∈ AlgebraicNumbersImpl) ∧ ∀ j, SubmoduleMvPolynomialCondition D.X B 1 (sAImpl z A · j) z
  mulIdentity_9 : SubmoduleMvPolynomialCondition D.X B (w * (existsFderivContDiff D + 1) + 1) (fun y => d * G y) (sAImpl z A)
  triImpl : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0
  logLeNatAbs : ∀ y, mvPolynomialAeval_5 D.X (fun x (o : Option _) => o.elim (G x) (z x)) y → G y ≠ 0 ∧ sAImpl z A y 0 ≠ 0 ∧ (∀ j, ez (afImpl (sAImpl z A y)) (q j) ≠ 0) ∧
    ∀ i, SubmoduleMatrixCondition Q (afImpl (sAImpl z A y)) (z y i / sAImpl z A y 0) ∧ submoduleInProof_23 q (afImpl (sAImpl z A y)) B w (d * (z y i * sAImpl z A y 0 ^ (w * (existsFderivContDiff D + 1)) / G y))
def FrameCardCondition : Prop := MvPolynomialSubringCondition_3 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B →
  ∃ Q A q d, MvPolynomialSubringLinLamData D w z (fun y => lam * pderivDivisibility D β (sAImpl z A) y ^ w) Q ((Δ + B + 2) ^ c) A q d
structure subringInProof_7 (D D' : Dt) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (β' : Fin (existsFderivContDiff D') → MatrixMvPolynomialCondition D'.n ℂ) (π : MatrixMvPolynomialCondition D'.n ℝ → MatrixMvPolynomialCondition D.n ℝ) (J : MatrixMvPolynomialCondition D'.n ℝ → ℂ)
    (L : ℕ) : Prop where
  on : Set.MapsTo π D'.X D.X ∧ Set.SurjOn π D'.X D.X
  differentiableAtGtTop : (∀ y ∈ D'.X, J y ≠ 0) ∧ D'.OpensDifferentiableAtToMulData J ∧ ∀ f, D.OpensDifferentiableAtToMulData f → D'.OpensDifferentiableAtToMulData fun x => f (π x)
  wr : ∃ h : existsFderivContDiff D' = existsFderivContDiff D, ∀ s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ, (∀ j, D.OpensDifferentiableAtToMulData (s · j)) → ∀ y ∈ D'.X,
    pderivDivisibility D' β' (fun x j => s (π x) (j.cast (congrArg (· + 1) h))) y = J y * pderivDivisibility D β s (π y)
  isHomogeneousIdentity : ∀ M k f, D.subringInProof_4 M k f → D'.subringInProof_4 (M * L) k fun y => J y ^ k * f (π y)
def MatrixAckCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Dt) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam mvPolynomialInProof_1020
  (B : ℝ) (L ν : ℕ), D.n ≤ n → D'.n ≤ n → M ≤ Δ → M' ≤ Δ → 0 ≤ B → 0 < L → 0 < ν →
  RankMatrixCondition D M w z Δ → RankMatrixCondition D' M' w' z' Δ → submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B → submoduleRatFunc D' M' w' z' β' mvPolynomialInProof_1020 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((Δ + B + Real.log (L * ν) + 2) ^ c) d ∧ ∀ π J, subringInProof_7 D D' β β' π J L → EvalDistinctExpSymCondition D'.X (fun y => z (π y)) z' ν → ∀ i,
    SubmoduleMvPolynomialCondition D'.X ((Δ + B + Real.log (L * ν) + 2) ^ c) w (fun y => d * (mvPolynomialInProof_1020 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z'
def LamCondition_17 : Prop := ElimMvPolynomialCondition → CharZeroMvPolynomialCondition_3 → MatrixAckCondition → LamDetCondition

end PureShimura.AlgebraicCoordinates.H
