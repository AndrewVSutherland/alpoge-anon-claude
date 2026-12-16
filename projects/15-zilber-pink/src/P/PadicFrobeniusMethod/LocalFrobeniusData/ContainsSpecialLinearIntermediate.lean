import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearIntermediate2
import P.PadicFrobeniusMethod.LocalFrobeniusData.OverSubringCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.SubalgebraForAllDataCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix

def ContainsSpecialLinearIntermediate_2 {p : ℕ} (v : valuationSubringInProof p) : Prop := ∃ u : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p, ToMonoidHomUnderTheory.affineHeightIdeal u ∧ ∀ x, x ∈ v.V ↔ u.ν x ≤ 1
def ContainsSpecialLinearIntermediate_4 (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), s.L = H.L ∧ ChevalleyGroups.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ placeMax (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (ContainsSpecialLinearIntermediate_2 v → ∃ 𝒜 Φ, IntermediateFieldLiftCoprimeData v (S.C D) s H 𝒜 Φ 𝒢 c δ ∧ CoprimeSubmoduleSubmoduleCondition 𝒜 r (3 * m) c 𝔱))

end PureShimura.matrixInProof_3
