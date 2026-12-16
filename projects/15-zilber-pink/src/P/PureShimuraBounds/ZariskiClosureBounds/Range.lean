import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.SiegelModularVarieties.AnalyticZeroLoci.AckDvdNatCast

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AckLeAckLtAckRightTheory
open MvPolynomial

theorem powBoundInProof_211 {k R : ℕ} (h : 4 * k ≤ R) : finrankEqSubmodule^[k] R ≤ A 1 R := (ackBound_7 h).trans (ack_le_ack (by omega) le_rfl)
theorem powBoundUnfold {k R : ℕ} (b : ContainsSpecialLinearImpl R) (h : k ≤ 16384 := by omega) : finrankEqSubmodule^[k] R ≤ A 1 R := powBoundInProof_211 (by unfold ContainsSpecialLinearImpl at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem subringMono (h : IsAlgebraicSubringCondition R x) (l : R ≤ R') : IsAlgebraicSubringCondition R' x := subringInProof_5.mono h l
theorem oneLeR (h : IsAlgebraicSubringCondition R x) : 1 ≤ R := subringInProof_5.aIdentity h
theorem subringInProof_14 {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : IsAlgebraicSubringCondition R (c : K) := subringInProof_235 h p
theorem subringCard (p : 1 ≤ R) : IsAlgebraicSubringCondition R (0 : K) := subringMvPowerSeries_3 p
theorem subringCard_3 (h : IsAlgebraicSubringCondition R x) (h' : IsAlgebraicSubringCondition R y) (l : 2 ≤ R) : IsAlgebraicSubringCondition (finrankEqSubmodule^[4] R) (x + y) := subringInProof_5.add h h' l
theorem subringCard_2 (h : IsAlgebraicSubringCondition R x) (h' : IsAlgebraicSubringCondition R y) (l : 2 ≤ R) : IsAlgebraicSubringCondition (finrankEqSubmodule^[4] R) (x * y) := subringInProof_5.mul h h' l
theorem sumMembership_3 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsAlgebraicSubringCondition R (f a)) : IsAlgebraicSubringCondition (finrankEqSubmodule^[4] R) (∑ a ∈ s, f a) := contDiffAtGtSum c h
theorem prodIffFilter {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsAlgebraicSubringCondition R (f a)) : IsAlgebraicSubringCondition (finrankEqSubmodule^[4] R) (∏ a ∈ s, f a) := subringMembership_17 c h
theorem matrixInProof_46 (h : matrixInProof_9 R P) (l : R ≤ R') : matrixInProof_9 R' P := submoduleAddSubmonoid.mono h l
theorem matrixMvPolynomial_4 (h : IsAlgebraicSubringCondition R x) : matrixInProof_9 R (C x : MvPolynomial σ K) := mvPolynomialInProof_303 h
theorem matrixMvPolynomial_2 (l : 1 ≤ R) (i : σ) : matrixInProof_9 R (X i : MvPolynomial σ K) := mvPolynomialInProof_390 l i
theorem matrixMonomial {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, matrixInProof_9 R (f a)) : matrixInProof_9 (finrankEqSubmodule^[4] R) (∑ a ∈ s, f a) := sumGt_22 c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem submoduleMemCard {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, matrixInProof_9 R (f a)) : matrixInProof_9 (finrankEqSubmodule^[8] R) (∏ a ∈ s, f a) :=
  prodMembership_9 n c h
theorem matrixInProof_99 (h : matrixInProof_9 R P) (h' : matrixInProof_9 R Q) (l : 2 ≤ R) : matrixInProof_9 (finrankEqSubmodule^[8] R) (P * Q) := submoduleAddSubmonoid.mul n h h' l
theorem matrixBind [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, matrixInProof_9 R (f i)) (t : matrixInProof_9 R T) : matrixInProof_9 (finrankEqSubmodule^[28] R) (bind₁ f T) := bindInProof_6 n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem subringFderivIdentity (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R z⁻¹ := subringInProof_5.fderivIdentity h
theorem rangeInProof_17 {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, IsAlgebraicSubringCondition R (p.coeff i)) (e : p.eval z = 0) :
    IsAlgebraicSubringCondition (finrankEqSubmodule^[8] R) z := subringInProof_237 l p0 d h e

end PureShimuraBounds.AckLeAckLtAckRightTheory
