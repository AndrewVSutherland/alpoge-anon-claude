import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe4
import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition

set_option autoImplicit false
namespace PureShimuraBounds.SizeBounds
variable {F : ℕ → ℕ} (g : submoduleCompletion F)
theorem primeSubring {h i n R : ℕ} {P : ℕ → Prop} (x : @matrixInProof_7 (aevalEqPolynomial_2 g) _ ((subringInProof_5 n).depGt .top) (mvPolynomialInProof_3 h) subringInProof_5 P) (l : n ≤ R) (e : 7 * h ≤ i) :
    ∃ c ≤ casesZero^[i] F R, P c := (@matrixInProof_7.matrixAckMembership (aevalEqPolynomial_2 g) _ _ R _ _ _ x ⟨l, trivial⟩).imp fun _ a => ⟨le_trans a.1 (mvPolynomialLePow_3 g e R), a.2⟩
theorem uniformPoints_6 (h : @PureShimura.InvariantKernel.MvPolynomialTopCondition_46 (aevalEqPolynomial_2 g)) : X.ValuationSubringOverCondition_3 (casesZero^[784] F) := fun n _ _ l => primeSubring g (h n) l (by decide)
theorem ackBound (h : @PureShimura.InvariantKernel.MvPolynomialTopCondition_10 (aevalEqPolynomial_2 g)) : X.PrimrecPrimrecRelCondition_2 (casesZero^[784] F) := fun n _ _ l => primeSubring g (h n) l (by decide)
theorem computableGtTail (h : @PureShimura.InvariantKernel.MvPolynomialTopCondition_119 (aevalEqPolynomial_2 g)) : X.matrixCondition_8 (casesZero^[784] F) := fun n _ _ l => primeSubring g (h n) l (by decide)
end PureShimuraBounds.SizeBounds
