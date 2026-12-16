import P.PureShimuraBounds.CongruenceSpans.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof Matrix MvPolynomial

structure rangeIoiDivisorsImage_2 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (R : ℕ) {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (x : Fin r → T.R) : Prop where
  sz : ∀ b i, |π b i| ≤ R
  eq : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  ind : AlgebraicIndependent AlgebraicNumbersImpl x
  int : ∀ i, IsIntegral (Algebra.adjoin AlgebraicNumbersImpl (Set.range x)) (m.z i)
variable (F : ℕ → ℕ)
def MatrixGeneralPositionCondition_2 : Prop := CharZeroCondition_7 fun T m R => ∀ r (π : Matrix (Fin r) m.κ ℤ) x, r ≤ R → rangeIoiDivisorsImage_2 m R π x → ∀ f ξ, GeneralPositionImpl ξ → SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (T.ev ξ f) →
  ∃ Q : Polynomial (MvPolynomial (Fin r) AlgebraicNumbersImpl), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ F R ∧ (∀ i, matrixInProof_9 (F R) (Q.coeff i)) ∧
    Q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbersImpl] T.R) f = 0
def MatrixAdjoinCondition : Prop := CharZeroCondition_7 fun T m R => ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _) (s : m.κ → ℤ), rangeIoiDivisorsImage_2 m (F R) π x ∧ ∀ i, |s i| ≤ F R ∧
  let A := Algebra.adjoin AlgebraicNumbersImpl (Set.range x)
  Polynomial.aeval (∑ i, s i • m.z i) (minpoly A (∑ i, s i • m.z i)).derivative * m.z i ∈ Algebra.adjoin A {∑ i, s i • m.z i}

end PureShimuraBounds.M
