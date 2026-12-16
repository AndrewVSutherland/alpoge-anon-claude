module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.GaussValuationResidues.ToOverSpec

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Module NumberField Neron

namespace IntermediateFieldAlgebraicClosure_14

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem existsRingEquivOfBijective (a : K →+* AlgebraicClosureCarrier) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* AlgebraicClosureCarrier, IsCompositumAlgebraMapCondition a ψ ∧ ValuationSubringRegularOnCondition (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* AlgebraicClosureCarrier := a.comp e.symm.toRingHom
  have hLamMembership_2 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have finsuppSingle_54 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => hLamMembership_2 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap AlgebraicClosureCarrier AlgebraicClosureCarrier).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicClosureCarrier (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicClosureCarrier (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    haveI : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero finsuppSingle_54, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [natDegreeIdentity, inv_mul_cancel₀ finsuppSingle_54]

section eReal_38

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F]
  {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} {g : ℕ}

theorem eNNRealEqCoeff (hL : TopFormModelCoordCondition) (hB : RelIndexCondition_2) (hψ : IsCompositumAlgebraMapCondition a ψ) (m : TopFormModel L K g)
    (σ : AlgebraicClosureCarrier →+* ℂ) : m.eNNReal (σ.comp a) = topFormModelCoeff σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have hNeInProof : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis hNeInProof σ).symm

theorem coeffGtCoord (hL : TopFormModelCoordCondition) (hB : RelIndexCondition_2) (hψ : IsCompositumAlgebraMapCondition a ψ) (m : TopFormModel L K g)
    (hm : m.Regular) : RelIndexCondition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have hNeInProof : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr hNeInProof, fun σ => ?_⟩
  rw [← eNNRealEqCoeff hL hB hψ m σ]
  exact hm _

end eReal_38

end IntermediateFieldAlgebraicClosure_14

public theorem hlowerEqFunctionField : ArithmeticAbelianHeightsCondition_326 := by
  intro hCoeffMemL hAB extInProof_5 hN hValuationIdentity_2 injectiveAlgebraMap_27 hlowerEq R C C' hZImpl hLog K _ A m hm
  obtain ⟨S, hS⟩ := (hValuationIdentity_2 K A).2
  have hupImpl := hLog 0 K A S hS m hm
  have hcov : ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicClosureCarrier F) (ψ : A.functionField →+* F),
      IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ ∧ ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rcases Nat.eq_zero_or_pos A.dim with h0 | hg
    · have hs := ((hValuationIdentity_2 K A).1 h0).2
      have hNeInProof : (m.coeff : A.functionField) ≠ 0 := by simpa using m.coeff_ne_zero
      obtain ⟨ψ, hψ, hc⟩ := IntermediateFieldAlgebraicClosure_14.existsRingEquivOfBijective (algebraMap K AlgebraicClosureCarrier) hs h0 _
        (fun j => (m.coord j : A.functionField)) hNeInProof
      exact ⟨AlgebraicClosureCarrier, inferInstance, inferInstance, ψ, hψ, hc⟩
    · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := hZImpl 0 K A
      obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, hHbasis_16, hHbasis_17, hHbasis_18, _c, hψ, hspImpl, -⟩ :=
        hN A.dim μ 2 two_pos K A (algebraMap K AlgebraicClosureCarrier) τ u W T hg hμ even_two hτ hW hu hzar
      have hreg := IntermediateFieldAlgebraicClosure_14.coeffGtCoord hCoeffMemL hAB hψ m hm
      obtain ⟨c₁, hc₁⟩ := (hspImpl.2.2 _ _).1 hreg
      exact ⟨F, inferInstance, inferInstance, ψ, hψ,
        extInProof_5.1 F F (AlgHom.id AlgebraicClosureCarrier F) A.dim φ₀ x₀ _ _ c₁ hspImpl.2.1 hc₁⟩
  obtain ⟨F, _, _, ψ, hψ, hc⟩ := hcov
  have hbot := injectiveAlgebraMap_27 K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hψ A.dim m hm hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htop : m.eReal ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hupImpl
  refine ⟨m.eReal.toReal / finrank ℚ K, ?_, fun H hH => ?_⟩
  · have h : (finrank ℚ K : ℝ) * (m.eReal.toReal / finrank ℚ K) = m.eReal.toReal := by
      field_simp
    rw [h, EReal.coe_toReal htop hbot]
  · have hlb := hlowerEq A.dim K A.functionField m H
      (fun y hy => toOverSpec K A y hy.isIntegral) hm hH
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlb
    rw [div_le_iff₀ hd]
    linarith

end Arithmetic.AbelianHeights.Dual
