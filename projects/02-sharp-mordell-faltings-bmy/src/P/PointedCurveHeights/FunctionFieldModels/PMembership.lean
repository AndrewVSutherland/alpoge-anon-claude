import P.PointedCurveHeights.FunctionFieldModels.ValuationSubring
import P.PointedCurveHeights.FunctionFieldModels.NumberFieldFinrankConditionRing

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace NumberFieldFinrankCondition
variable (D : NumberFieldFinrankCondition F K g)

theorem castRingHomMemIdeal (pl : NumberFieldPlaceCondition) (coeffIffRange : RegularImpl) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {ψ v f : K}
    (hψ : ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K)) (hvImpl : v ∈ D.ring ψ) (hv0Impl : 0 ≤ (j ψ).order → (j v).coeff 0 = 0)
    (hf : f ∈ D.V) (hoff : ValuationSubringAlgebraMapCondition j f) : ∃ d : ℕ, v ^ d * f ∈ D.ring ψ := by
  have hSubmoduleIdentity_16 : ψ ∈ D.V := by
    obtain rfl | rfl := hψ
    exacts [D.φ.2, D.fderivIdentity.2]
  refine ⟨(-(j f).order).toNat + 1, ((coeffIffRange F K g D).2.2.2 ψ hψ).2 _ |>.2 ⟨D.V.mul_mem _ _ (pow_mem
    (D.genLeDetLog D.V hSubmoduleIdentity_16 (fun a => (D.const a).2) hvImpl) _) hf, (fMemP _ _).2 fun P hP hAlgebraMapEqPolynomial => ?_⟩⟩
  have mvPolynomialInProof_37 := D.genLeDetLog P hAlgebraMapEqPolynomial (fun a => hP a) hvImpl
  by_cases h : ∃ y ∈ P, (j y).order < 0
  · exact P.mul_mem _ _ (pow_mem mvPolynomialInProof_37 _) (hoff P hP h)
  push Not at h
  refine (pl F K g j D.genusImpl.1 hj).2 P hP h _ ?_
  obtain rfl | h0 := eq_or_ne v 0
  · simp
  obtain rfl | rEqZero := eq_or_ne f 0
  · simp
  have h1 := (orderIffCoeff_2 (h v mvPolynomialInProof_37)).2 ⟨(map_ne_zero j).2 h0, hv0Impl (h ψ hAlgebraMapEqPolynomial)⟩
  rw [orderIdentity_4 j (pow_ne_zero _ h0) rEqZero, orderIdentity_7]
  push_cast
  nlinarith [Int.self_le_toNat (-(j f).order), Int.natCast_nonneg (-(j f).order).toNat]

theorem pMembership_18 (P : ValuationSubring D.L) (hκ : ∀ a, algebraMap D.κ D.L a ∈ P) {ψ f : D.V} (hψ : D.ρ ψ ∈ P)
    (hf : f.1 ∈ D.ring ψ.1) : D.ρ f ∈ P := by
  have key : ∀ y : K, y⁻¹ ∉ D.V → y ∈ (P.toSubring.comap D.ρ).map D.V.subtype := fun y hy => by
    refine ⟨⟨y, (D.V.mem_or_inv_mem y).resolve_right hy⟩, ?_, rfl⟩
    rw [← D.V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀] at hy
    change D.ρ _ ∈ P
    rw [(D.valuationIff_12 _).2 hy.2]
    exact P.zero_mem
  let Q : ValuationSubring K := ⟨(P.toSubring.comap D.ρ).map D.V.subtype, fun x => by
    obtain rfl | h0 := eq_or_ne x 0
    · exact .inl ((P.toSubring.comap D.ρ).map D.V.subtype).zero_mem
    by_cases h : x⁻¹ ∈ D.V
    swap
    · exact .inl (key x h)
    by_cases h' : x ∈ D.V
    swap
    · exact .inr (key _ (by rwa [inv_inv]))
    have e : D.ρ ⟨x⁻¹, h⟩ = (D.ρ ⟨x, h'⟩)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← D.ρ.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0)))
    exact (P.mem_or_inv_mem (D.ρ ⟨x, h'⟩)).imp (fun H => ⟨⟨x, h'⟩, H, rfl⟩) fun H => ⟨⟨x⁻¹, h⟩, (e ▸ H : D.ρ ⟨x⁻¹, h⟩ ∈ P), rfl⟩⟩
  obtain ⟨y, hy, e⟩ := D.genLeDetLog Q ⟨ψ, hψ, rfl⟩
    (fun a => ⟨D.const a, (D.algebraMapEqConst a ▸ hκ _ : D.ρ _ ∈ P), rfl⟩) hf
  exact (Subtype.ext e : y = f) ▸ hy

end NumberFieldFinrankCondition

end Arithmetic.MilnorWood.Field
