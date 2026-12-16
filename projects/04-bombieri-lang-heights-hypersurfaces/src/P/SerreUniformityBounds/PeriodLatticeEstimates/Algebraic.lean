module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

open AbcStatement Matrix MvPolynomial

namespace CorollariesCondition_232

variable {p : ℕ}

noncomputable def algebraicInProof_3 (u : AlgebraicImpl)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicImpl) : arithmeticAbelianHeights_24 p → AlgebraicImpl
  | none => u / 2
  | some (false, h, a) => x h a
  | some (true, h, a) => y h a

theorem aevalIdentity_737 (Λ : PeriodPair) (u : AlgebraicImpl)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicImpl) (hu : (u : ℂ) = Λ.g₂)
    (hxy : ∀ h a, (x h a : ℂ) = Λ.weierstrassP (elimCexp_2 Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (elimCexp_2 Λ h a))
    (P : MvPolynomial (arithmeticAbelianHeights_24 p) ℤ) :
    ((aeval (algebraicInProof_3 u x y) P : AlgebraicImpl) : ℂ) = aeval (weierstrassPDerivWeierstrassP Λ) P := by
  have hvImpl : (fun v => ((algebraicInProof_3 u x y v : AlgebraicImpl) : ℂ)) = weierstrassPDerivWeierstrassP Λ := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp only [algebraicInProof_3, weierstrassPDerivWeierstrassP, IntermediateField.coe_div, hu]
      rfl
    · exact (hxy h a).1
    · exact (hxy h a).2
  rw [← hvImpl]
  exact comp_aeval_apply (algebraicInProof_3 u x y)
    (IntermediateField.val (algebraicClosure ℚ ℂ)).toRingHom.toIntAlgHom P

theorem aevalIdentity_856 (σ : AlgebraicImpl ≃ₐ[ℚ] AlgebraicImpl) (u : AlgebraicImpl)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicImpl) (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hu : σ u = u) (hg : ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g))
    (P : MvPolynomial (arithmeticAbelianHeights_24 p) ℤ) :
    σ (aeval (algebraicInProof_3 u x y) P) = aeval (algebraicInProof_3 u x y) (rename (corollariesInProof_125 g) P) := by
  have hvImpl : (fun v => σ (algebraicInProof_3 u x y v)) = algebraicInProof_3 u x y ∘ corollariesInProof_125 g := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp [algebraicInProof_3, corollariesInProof_125, hu, map_ofNat]
    · exact (hg h a).1
    · exact (hg h a).2
  rw [aeval_rename, ← hvImpl]
  exact comp_aeval_apply (algebraicInProof_3 u x y) σ.toAlgHom.toRingHom.toIntAlgHom P

end CorollariesCondition_232

open CorollariesCondition_232 in
theorem hshiftMvPolynomial : CorollariesCondition_232 := by
  intro hfix hshift p _ L j Λ A Q N S b a k hL hS
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hL
  set P := mvPolynomialInProof_204 Q S b a k
  have hmem : aeval (algebraicInProof_3 (u : AlgebraicImpl) x y) P ∈ L := by
    refine hfix L _ fun σ hMatrixZModEqAdd => ?_
    obtain ⟨g, hgA, hunit, hg⟩ := hσ σ hMatrixZModEqAdd
    have hu' : σ (u : AlgebraicImpl) = u := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hMatrixZModEqAdd u u.2
    rw [aevalIdentity_856 σ _ x y g hu' hg,
      hshift p Q N S b a k g hunit fun i m => hS i m g hgA hunit]
  exact ⟨⟨_, hmem⟩, aevalIdentity_737 Λ _ x y hu hxy P⟩

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
