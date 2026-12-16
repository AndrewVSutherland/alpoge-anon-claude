module

public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.ZModDistinct
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.TraceDistinct
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.MatrixMemIcc

@[expose] public section

namespace Corollaries

open scoped MatrixGroups

theorem zModNeTrace (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  by_cases hp : p ∣ Nat.card G
  · rcases zModDistinct_10 G hp with hvImpl | hSLImpl
    · exact Or.inr (Or.inr (traceDistinct_2 hvImpl))
    · exact Or.inl hSLImpl
  · rcases matrixMemIcc p G hp with ⟨J, hJImpl, hdetImpl, hcomm⟩ | ⟨hidx, -⟩
    · refine Or.inr (Or.inr ⟨J, fun h => hdetImpl (by simp [h]), hJImpl, fun g hg => ?_⟩)
      rcases hcomm g hg with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    · refine Or.inr (Or.inl ⟨hp, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      omega

end Corollaries
