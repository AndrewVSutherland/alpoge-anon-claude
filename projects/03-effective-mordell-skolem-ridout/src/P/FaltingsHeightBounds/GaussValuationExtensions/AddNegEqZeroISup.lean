module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ComapSubmodule

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {E F : Type} [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] {g : ℕ} {s : FieldPointAbsoluteValueStrictData}

public theorem CharZeroAlgebraMapCondition.eq (h : CharZeroAlgebraMapCondition) (j : E →ₐ[AlgebraicClosureCarrier] F) {φ ψ : E} {x T : Fin g → E}
    (e : natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier ψ T) : natDegreeIdentity AlgebraicClosureCarrier (j φ) (j ∘ x) = natDegreeIdentity AlgebraicClosureCarrier (j ψ) (j ∘ T) := by
  have := (h AlgebraicClosureCarrier E AlgebraicClosureCarrier F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).1 (by
    simpa [natDegreeIdentity, add_neg_eq_zero] using e)
  simpa [natDegreeIdentity, add_neg_eq_zero] using this

private theorem comapInProof_10 (j : E ≃ₐ[AlgebraicClosureCarrier] F) {v : Valuation E ℝ≥0} {T : Fin g → E} (h : OrthonormalCondition v T) :
    OrthonormalCondition (v.comap (j.symm : F →+* E)) (j ∘ T) := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := AlgebraicClosureCarrier) (S := E) (A := F) fun c => (j.commutes c).symm
  refine ⟨⟨h.basis.1.map' (f := (j : E →ₐ[AlgebraicClosureCarrier] F)) j.injective, ?_⟩, fun i => by simpa using h.mem i, fun f hf => ?_⟩
  · have := h.basis.2
    have e : (adjoin AlgebraicClosureCarrier (Set.range T)).map (j : E →ₐ[AlgebraicClosureCarrier] F) = adjoin AlgebraicClosureCarrier (Set.range (j ∘ T)) := by
      rw [adjoin_map, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin AlgebraicClosureCarrier (Set.range T)).equivMap (j : E →ₐ[AlgebraicClosureCarrier] F)).trans
      (equivOfEq e)).toRingEquiv j.toRingEquiv (RingHom.ext fun _ => rfl)
  · obtain ⟨a, ha, hd⟩ := h.span (j.symm f) hf
    refine ⟨j ∘ a, fun i => by simpa using ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map AlgebraicClosureCarrier AlgebraicClosureCarrier E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [show algebraMap E F (j.symm f) = f from j.apply_symm_apply f] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul F (a i) _).symm

private theorem iSupISupLeLe (h : CharZeroAlgebraMapCondition) (j : E ≃ₐ[AlgebraicClosureCarrier] F) (φ : E) (x : Fin g → E) :
    valuationInProof_3 s φ x ≤ valuationInProof_3 s (j φ) (j ∘ x) :=
  iSup₂_le fun _ _ => iSup_le fun ⟨hvImpl, T, ψ, hT, e, ht⟩ => leISupOfLeLe_4 ⟨hvImpl.comapSubmodule (j.symm : F →ₐ[AlgebraicClosureCarrier] E), j ∘ T, j ψ,
    comapInProof_10 j hT, h.eq (j : E →ₐ[AlgebraicClosureCarrier] F) e, by simpa using ht⟩

private theorem mulLeMax (c : AlgebraicClosureCarrier) (φ : E) (x : Fin g → E) :
    s.v c * valuationInProof_3 s φ x ≤ valuationInProof_3 s (algebraMap AlgebraicClosureCarrier E c * φ) x := by
  simp only [valuationInProof_3.eq_1 s φ, ENNReal.mul_iSup]
  refine iSup₂_le fun _ _ => iSup_le fun ⟨hvImpl, T, ψ, hT, e, ht⟩ => ?_
  rw [← ENNReal.coe_mul]
  refine leISupOfLeLe_4 ⟨hvImpl, T, algebraMap AlgebraicClosureCarrier E c * ψ, hT, ?_, by rw [map_mul, hvImpl.const, ht]⟩
  simp only [natDegreeIdentity, mul_smul] at e ⊢
  rw [e]

public theorem leAntisymmMulLeMulRight : ArithmeticAbelianHeightsCondition_329 := by
  intro h E F _ _ _ _ s g φ x
  refine ⟨fun c hc => le_antisymm ?_ (mulLeMax c φ x), fun j => le_antisymm ?_ (iSupISupLeLe h j φ x)⟩
  · have := mul_le_mul_right (mulLeMax (s := s) c⁻¹ (algebraMap AlgebraicClosureCarrier E c * φ) x) (s.v c)
    rwa [← mul_assoc, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, ENNReal.coe_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · simpa [Function.comp_def] using iSupISupLeLe (s := s) h j.symm (j φ) (j ∘ x)

end Arithmetic.AbelianHeights.Dual
