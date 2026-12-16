import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

private theorem coeffConditionCoeff_2 {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) {y : M} {m : ℕ}
    (hy : AbsoluteValueMvPolynomialCondition m (ι y)) (hc : (ι y).coeff (-m) ≠ 0) : CoeffCondition_2 m (ι (((ι y).coeff (-m))⁻¹ • y)) := by
  rw [map_smul]
  exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩

theorem rankEqCardinal {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) (N : Submodule ℂ M)
    (h0 : ∀ y, AbsoluteValueMvPolynomialCondition (-1) (ι y) → y ∈ N) : Module.rank ℂ (M ⧸ N) =
      Cardinal.mk ↥({j : ℕ | ∃ y, CoeffCondition_2 j (ι y)} \ {j : ℕ | ∃ y ∈ N, CoeffCondition_2 j (ι y)}) := by
  classical
  set S := {j : ℕ | ∃ y, CoeffCondition_2 j (ι y)} \ {j : ℕ | ∃ y ∈ N, CoeffCondition_2 j (ι y)}
  choose v hvImpl using fun j : S => j.2.1
  have hli : LinearIndependent ℂ fun j => N.mkQ (v j) := by
    refine linearIndependent_iff'.2 fun s c hc => ?_
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨i, hi, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image Subtype.val
      (let ⟨i, h⟩ := hNeInProof; ⟨i, Finset.mem_filter.2 h⟩)
    obtain ⟨hi, hci⟩ := Finset.mem_filter.1 hi
    have htop : ∀ j ∈ s, i.1 < j.1 → c j = 0 := fun j hj hlt => by_contra fun h =>
      absurd (hmax j (Finset.mem_filter.2 ⟨hj, h⟩)) (not_le.2 hlt)
    have hz : ∑ j ∈ s, c j • v j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hc
    have hι : ι (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • ι (v j) := by simp only [map_sum, map_smul]
    refine i.2.2 ⟨_, N.smul_mem _ hz, coeffConditionCoeff_2 ι ?_ ?_⟩
    · rw [hι]
      exact sumMembership_28 (fun j _ => hvImpl j) fun j hj h => htop j hj (by exact_mod_cast h)
    · rwa [hι, coeffIdentity_43 Subtype.val_injective.injOn (fun j _ => hvImpl j) hi htop]
  have hspImpl : ∀ (m : ℕ) y, AbsoluteValueMvPolynomialCondition (m - 1) (ι y) → N.mkQ y ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (h0 y (by simpa using hy))]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro y hy
      replace hy : AbsoluteValueMvPolynomialCondition m (ι y) := by simpa using hy
      by_cases hc : (ι y).coeff (-m) = 0
      · exact ih y (hy.succAevalIff hc)
      obtain ⟨z, hz, hs⟩ : ∃ z, CoeffCondition_2 m (ι z) ∧ N.mkQ z ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
        by_cases hm : ∃ z ∈ N, CoeffCondition_2 m (ι z)
        · obtain ⟨z, integerInProof_16, hz⟩ := hm
          exact ⟨z, hz, by
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 integerInProof_16]; exact Submodule.zero_mem _⟩
        · exact ⟨v ⟨m, ⟨_, coeffConditionCoeff_2 ι hy hc⟩, hm⟩, hvImpl _, Submodule.subset_span ⟨_, rfl⟩⟩
      have := ih (y - (ι y).coeff (-m) • z) (by rw [map_sub, map_smul]; exact hz.coeffInProof_8 hy)
      rw [map_sub, map_smul] at this
      simpa using Submodule.add_mem _ this (Submodule.smul_mem _ ((ι y).coeff (-m)) hs)
  refine (Module.Basis.mk hli fun q _ => ?_).mk_eq_rank''.symm
  obtain ⟨y, rfl⟩ := N.mkQ_surjective q
  obtain ⟨m, hm⟩ := existsOrderToNat (ι y)
  exact hspImpl (m + 1) y (by simpa using hm)

end Arithmetic.MilnorWood.PointedCurveAlgebra
