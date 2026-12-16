import P.SiegelModularVarieties.LieNormalizers.LieNormalizer

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open Matrix Complex SiegelModularVarieties

variable {g₁ r₁ g r : ℕ}

@[simp] theorem inlEqCastAdd (i : Fin g₁) : elimBoxEq g₁ r₁ g r (.inl (Fin.castAdd r₁ i)) = Fin.castAdd (r₁ + r) (Fin.castAdd g i) := by
  simp [elimBoxEq, Equiv.sumSumSumComm]
@[simp] theorem inlEqNatAdd (j : Fin r₁) : elimBoxEq g₁ r₁ g r (.inl (Fin.natAdd g₁ j)) = Fin.natAdd (g₁ + g) (Fin.castAdd r j) := by
  simp [elimBoxEq, Equiv.sumSumSumComm]
@[simp] theorem inrEqCastAdd (i : Fin g) : elimBoxEq g₁ r₁ g r (.inr (Fin.castAdd r i)) = Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i) := by
  simp [elimBoxEq, Equiv.sumSumSumComm]
@[simp] theorem inrEqNatAdd (j : Fin r) : elimBoxEq g₁ r₁ g r (.inr (Fin.natAdd g j)) = Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j) := by
  simp [elimBoxEq, Equiv.sumSumSumComm]

theorem fromBlocksIdentity_11 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (a b) :
    boundedDegreeMembership s T (elimBoxEq g₁ r₁ g r a) (elimBoxEq g₁ r₁ g r b) = fromBlocks s 0 0 T a b := by
  simp [boundedDegreeMembership, reindex_apply]

end OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
