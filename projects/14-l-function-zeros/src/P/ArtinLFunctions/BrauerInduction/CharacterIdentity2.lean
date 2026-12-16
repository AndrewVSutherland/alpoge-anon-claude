module

public import P.ArtinLFunctions.BrauerInduction.NontrivialSubmoduleCondition

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module


theorem characterIdentity {G : Type*} [Group G] [Fintype G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) (g : G) :
    ρ.character g * artinLSeries_3 H 1 g = subtypeToMonoidHom H (fun h => ρ.character (h : G)) g := by
  have hc : ∀ x : G, ρ.character (x⁻¹ * g * x) = ρ.character g := by
    intro x; rw [mul_assoc, Representation.char_mul_comm, mul_inv_cancel_right]
  simp only [artinLSeries_3, subtypeToMonoidHom, MonoidHom.one_apply, Units.val_one]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [hc]

end ArtinLSeries
