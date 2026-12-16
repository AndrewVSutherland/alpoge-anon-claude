module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ComapApplyMemFieldRange

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal
open NumberField Neron IntermediateField
open scoped TensorProduct

private theorem algebraMapDistinct {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra AlgebraicClosureCarrier F] {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} (h : IsCompositumAlgebraMapCondition a ψ) (φ : K →ₐ[L] K) :
    ∃ ν : F →ₐ[AlgebraicClosureCarrier] F, ∀ y, ν (ψ y) = ψ (φ y) := by
  let _ := a.toAlgebra
  let _ := (ψ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L AlgebraicClosureCarrier F := .of_algebraMap_eq fun y => RingHom.congr_fun h.1 y
  have := SubalgebraValuationCondition_2.letIInProof_7 a
  let ψ' : K →ₐ[L] F := ⟨ψ, fun _ => rfl⟩
  let μ : ∀ _ : K →ₐ[L] F, AlgebraicClosureCarrier ⊗[L] K →ₐ[AlgebraicClosureCarrier] F := fun k => Algebra.TensorProduct.lift (Algebra.ofId _ _) k
    fun _ _ => .all _ _
  have inj : Function.Injective (μ ψ') := by
    let b := Module.Basis.ofVectorSpace L K
    have li := h.2.1
    rw [show (algebraMap L K).toAlgebra = ‹Algebra L K› from Algebra.algebra_ext _ _ fun _ => rfl,
      show (algebraMap AlgebraicClosureCarrier F).toAlgebra = ‹Algebra AlgebraicClosureCarrier F› from Algebra.algebra_ext _ _ fun _ => rfl] at li
    refine (μ ψ').toLinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis AlgebraicClosureCarrier b).span_eq ?_
    rw [show (μ ψ').toLinearMap ∘ Algebra.TensorProduct.basis AlgebraicClosureCarrier b = ψ ∘ b from funext fun i => by simp [μ, ψ'],
      linearIndependent_iff_finset_linearIndependent]
    exact fun t => (linearIndependent_equiv t.equivFin.symm).1
      (li _ _ (b.linearIndependent.comp _ (Subtype.val_injective.comp t.equivFin.symm.injective)))
  have : IsDomain (AlgebraicClosureCarrier ⊗[L] K) := inj.isDomain (μ ψ').toRingHom
  have detIdentity_2 : IsField (AlgebraicClosureCarrier ⊗[L] K) := Algebra.TensorProduct.isField_of_isAlgebraic L AlgebraicClosureCarrier K (.inl inferInstance)
  have gEqInl : Function.Surjective (μ ψ') := fun y => by
    let _ := detIdentity_2.toField
    refine (Subfield.closure_le (t := (μ ψ').toRingHom.fieldRange)).2 ?_ (h.2.2 ▸ Subfield.mem_top y)
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, (μ ψ').commutes c⟩, ⟨1 ⊗ₜ x, by simp [μ, ψ']⟩]
  refine ⟨(μ (ψ'.comp φ)).comp (AlgEquiv.ofBijective _ ⟨inj, gEqInl⟩).symm, fun y => ?_⟩
  have e : (AlgEquiv.ofBijective _ ⟨inj, gEqInl⟩).symm (ψ y) = 1 ⊗ₜ y :=
    (AlgEquiv.symm_apply_eq _).2 (show ψ y = μ ψ' (1 ⊗ₜ y) by simp [μ, ψ'])
  exact (congrArg (μ (ψ'.comp φ)) e).trans (by simp [μ, ψ'])

public theorem fixCut_3 : TagConditionCondition_8 := by
  intro K₀ hA hF L K F _ _ _ _ _ _ a ψ hψ g s w O T φ hs hT hb fix
  obtain ⟨ν, hν⟩ := algebraMapDistinct hψ φ
  obtain ⟨v, hvImpl, fr, cut⟩ := K₀.dualInProof_28 L K F a ψ hψ g s w O T hs hT hb
  have hFilterIff : ∀ (n : ℕ) x, x ∈ O ↔ filterInProof_3 v (ν ^ n) (ψ x) ≤ 1 := fun n => by
    induction n with
    | zero => exact cut
    | succ n ih => exact fun x => by rw [← fix, ih, ← hν, pow_succ]; rfl
  have pl := fun n : ℕ => hA L K F a ψ hψ g s w O T (filterInProof_3 v (ν ^ n)) hs hT hb
    (fun c => (congrArg v ((ν ^ n).commutes c)).trans (hvImpl.const c)) (hFilterIff n)
  have := fr.basis.2
  obtain ⟨i, j, lt, e⟩ := (hF (adjoin AlgebraicClosureCarrier (Set.range (ψ ∘ T))) F 
    (v.comap (algebraMap (adjoin AlgebraicClosureCarrier (Set.range (ψ ∘ T))) F))).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => filterInProof_3 v (ν ^ n)) fun n => by
      refine Valuation.ext (R := adjoin AlgebraicClosureCarrier (Set.range (ψ ∘ T))) fun ⟨x, hx⟩ => ?_
      obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 hx
      change filterInProof_3 v (ν ^ n) (_ / _) = v (_ / _)
      rw [map_div₀, map_div₀, K₀.dualInProof_23 F s _ g _ (pl n).1 (pl n).2 P, K₀.dualInProof_23 F s _ g _ (pl n).1 (pl n).2 Q,
        K₀.dualInProof_23 F s _ g _ hvImpl fr P, K₀.dualInProof_23 F s _ g _ hvImpl fr Q]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact ⟨ν, _, m + 1, hν, m.succ_pos, .trans (by rw [add_assoc, pow_add ν i]; rfl) e.symm, (pl i).1, (pl i).2, hFilterIff i⟩

end Arithmetic.AbelianHeights.SmoothPlaces
