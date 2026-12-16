import P.PadicFrobeniusMethod.LocalFrobeniusData.OverSubringCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3

variable {p : ℕ} [Fact p.Prime] {v : valuationSubringInProof p} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData}
def LieFinrankCondition (𝒜 : ∀ M, Set (EtaleCoordinates v C s M)) : Prop := ∀ L M, L ∣ 3 * M → M.Coprime p → ∀ b ∈ 𝒜 L, ∀ x' y E', b.subringInProof_3 x' y E' →
  ∃ a ∈ 𝒜 (3 * M), ∃ x η c, (∃ E, a.subringInProof_3 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c 1

end PureShimura.matrixInProof_3
