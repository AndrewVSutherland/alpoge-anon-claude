import P.TranscendenceValuations.ProjectiveEndomorphisms.IsHomogeneousHomogeneousComponent2
import P.TranscendenceValuations.ProjectiveEndomorphisms.IsHomogeneousHomogeneousComponent
import P.TranscendenceValuations.ProjectiveEndomorphisms.ExistsBasisHomogeneousSubmodule2
import P.TranscendenceValuations.ProjectiveEndomorphisms.MatrixNeZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints.ContainsSpecialLinearImpl
open MvPolynomial Module ValuationHeightToolkit ProjectiveDynamics
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem detLeUniv (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := ProjectiveDynamics.ContainsSpecialLinearImpl.detLeUniv O A n h
theorem valuationLeFinrank (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S :=
  ProjectiveDynamics.ContainsSpecialLinearImpl.valuationLeFinrank O A hA S t h
theorem valuationLeCard_2 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := ProjectiveDynamics.ContainsSpecialLinearImpl.valuationLeCard_2 O A hA C B t n h hB
theorem cardEqDet_2 [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := ProjectiveDynamics.ContainsSpecialLinearImpl.cardEqDet_2 χ M h
theorem cardNeZero [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = valueGroupInProof O (y i) := ProjectiveDynamics.ContainsSpecialLinearImpl.cardNeZero O hO y

variable {N : ℕ}
theorem matrixNeZero_18 {n m : ℕ} (g : Fin n → ModelEmbZetaZetaData L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → MvPolynomialCarrier L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, IsHomogeneousCoeffCondition (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 :=
  CardToMultisetToFinsuppTheory.matrixNeZero_18 g hg hm E z hc hz h
theorem cardEqAdd_6 (k : ℕ) : Fintype.card (submoduleSubmoduleZMod N k) = (k + N).choose N :=
  CardToMultisetToFinsuppTheory.cardEqAdd_6 k
theorem cardBound_119 {k k' : ℕ} (h : k ≤ k') : Fintype.card (submoduleSubmoduleZMod N k) ≤ Fintype.card (submoduleSubmoduleZMod N k') :=
  CardToMultisetToFinsuppTheory.cardBound_119 h
theorem cardBound_133 (n b : ℕ) : Fintype.card (submoduleSubmoduleZMod N (8 * n + b)) ≤ 2 ^ N * Fintype.card (submoduleSubmoduleZMod N (4 * n + b)) :=
  CardToMultisetToFinsuppTheory.cardBound_133 n b
theorem cardBound_124 (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (submoduleSubmoduleZMod N (2 * n + b)) ≤ 3 * Fintype.card (submoduleSubmoduleZMod N (4 * n + b)) :=
  CardToMultisetToFinsuppTheory.cardBound_124 hN hb
theorem degreeIdentity_3 (k : ℕ) : ∃ μ : Basis (submoduleSubmoduleZMod N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : ModelEmbZetaZetaData L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i :=
  CardToMultisetToFinsuppTheory.degreeIdentity_3 k
theorem existsBasisHomogeneousSubmodule {s b₀ : ℕ} (Φ : Fin (N + 1) → ModelEmbZetaZetaData L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → ModelEmbZetaZetaData L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (submoduleSubmoduleZMod N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, IsHomogeneousHomogeneousComponent Φ a ((N + 1) * b₀) (g α) :=
  CardToMultisetToFinsuppTheory.existsBasisHomogeneousSubmodule Φ hΦ A h a k hk

end
end DynamicalSmallPoints.ContainsSpecialLinearImpl
