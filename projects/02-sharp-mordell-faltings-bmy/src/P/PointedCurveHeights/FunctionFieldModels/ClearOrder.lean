import P.PointedCurveHeights.FunctionFieldModels.PMembership

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem NumberFieldFinrankCondition.clearOrder (D : NumberFieldFinrankCondition F K g) (cl : ValuationSubringIdealCondition_2) (pl : NumberFieldPlaceCondition) (coeffIffRange : RegularImpl) (on : ValuationSubringFintyCondition)
    (j : K →ₐ[F] F⸨X⸩) (hj : D.OrderCoeffCondition j) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) (s u : D.ring D.φ.1)
    (hvalImpl : ∀ f : D.ring D.φ.1, 0 ≤ (j' (D.polynomialIdentity f)).order ∧
      ∃ c : D.O, (j f).coeff 0 = c ∧ (j' (D.polynomialIdentity f)).coeff 0 = D.τ c)
    (hs : 0 < (j' (D.polynomialIdentity s)).order) (hu : (j' (D.polynomialIdentity u)).coeff 0 ≠ 0)
    (hdivImpl : ∀ f ∈ D.ring D.φ.1, (j f).coeff 0 = 0 → u * f / s ∈ D.ring D.φ.1) (f : D.V) (hf : ValuationSubringAlgebraMapCondition j f.1) :
    ValuationSubringAlgebraMapCondition j' (D.ρ f) := by
  rintro P hκ ⟨y, hyP, hy⟩
  have clear : ∀ ψ v : D.V, ψ.1 ∈ ({D.φ.1, D.φ.1⁻¹} : Set K) → v.1 ∈ D.ring ψ.1 →
      (0 ≤ (j ψ).order → (j v).coeff 0 = 0) → D.ρ ψ ∈ P → P.valuation (D.ρ v) = 1 → D.ρ f ∈ P := by
    intro ψ v hψ hvImpl hv0Impl hP h1
    obtain ⟨d, hd⟩ := D.castRingHomMemIdeal pl coeffIffRange j hj.1 hψ hvImpl hv0Impl f.2 hf
    have h := D.pMembership_18 P hκ (f := v ^ d * f) hP hd
    rwa [← P.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow, h1, one_pow, one_mul,
      P.valuation_le_one_iff] at h
  have hconst : ∀ a, P.valuation (algebraMap D.κ D.L a) ≤ 1 := fun a => (P.valuation_le_one_iff _).2 (hκ a)
  by_cases hφ : D.ρ D.φ ∈ P
  · by_contra hfP
    have split : ∀ a : D.ring D.φ.1, ∃ b : D.ring D.φ.1, (j b).coeff 0 = 0 ∧
        D.polynomialIdentity a = D.polynomialIdentity b + algebraMap D.κ D.L ((j' (D.polynomialIdentity a)).coeff 0) := fun a => by
      obtain ⟨-, c, hc, hc'⟩ := hvalImpl a
      refine ⟨a - ⟨_, (D.algebraMapMembership_12 _).2 c⟩, ?_, ?_⟩
      · rw [AddSubgroupClass.coe_sub, map_sub, HahnSeries.coeff_sub, hc, (algebraMapEqA_6 j _).2, sub_self]
      · rw [hc', D.algebraMapEqConst, map_sub]
        exact (sub_add_cancel _ _).symm
    have small : ∀ b : D.ring D.φ.1, (j b).coeff 0 = 0 → P.valuation (D.polynomialIdentity b) < 1 := fun b hb =>
      ((P.valuation_le_one_iff _).2 (D.pMembership_18 P hκ (f := D.mvPolynomialIdentity_12 b) hφ b.2)).lt_of_ne fun h =>
        hfP (clear D.φ (D.mvPolynomialIdentity_12 b) (Or.inl rfl) b.2 (fun _ => hb) hφ h)
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    have hs0 : D.polynomialIdentity s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : (s : K) ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
    have hyi : 0 < (j' y⁻¹).order := by rw [orderIdentity_5]; omega
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, hab⟩ := coeffDistinct_4 j' D.polynomialIdentity.range
      (by rintro _ ⟨a, rfl⟩; exact (hvalImpl a).1) (fun y => by
        obtain ⟨a, b, hb, h⟩ := (D.isDedekindDomainNePolynomial cl coeffIffRange on).2 y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩) hs ⟨u, rfl⟩ hu (by
        rintro _ ⟨a, rfl⟩ ha
        obtain ⟨b, hb, hab⟩ := split a
        refine ⟨⟨_, hdivImpl b b.2 hb⟩, ?_⟩
        rw [hab, ha, map_zero, add_zero, eq_div_iff hs0, ← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hs1))) hyi.le
    have hb0Impl : D.polynomialIdentity b ≠ 0 := fun h => by simp [h] at hb
    rw [eq_div_iff hb0Impl] at hab
    have ha : (j' (D.polynomialIdentity a)).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
      rw [← hab, orderIdentity_4 j' (inv_ne_zero hy0) hb0Impl]
      linarith [(hvalImpl b).1]
    obtain ⟨a', ha', haaImpl⟩ := split a
    obtain ⟨b', hb', hbbImpl⟩ := split b
    have h1 : P.valuation (algebraMap D.κ D.L ((j' (D.polynomialIdentity b)).coeff 0)) = 1 := (hconst _).antisymm <| by
      have h := hconst ((j' (D.polynomialIdentity b)).coeff 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hb))] at h
    have h2 : P.valuation (D.polynomialIdentity b) = 1 := by
      rw [hbbImpl, Valuation.map_add_eq_of_lt_right _ (h1 ▸ small b' hb'), h1]
    have h3 := small a' ha'
    rw [ha, map_zero, add_zero] at haaImpl
    rw [← haaImpl, ← hab, map_mul, h2, mul_one, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hy0))] at h3
    exact h3.not_ge ((P.valuation_le_one_iff _).2 hyP)
  · have hlt : P.valuation (D.ρ D.fderivIdentity) < 1 := by
      rw [D.matrixZModMembership, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 hφ))
    have hConstantCoeffEqZero : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuationEqOne_55
    refine clear D.fderivIdentity (1 - D.const ⟨_, hj.2.2⟩ * D.fderivIdentity) (Or.inr rfl)
      (sub_mem (one_mem _) (mul_mem ((D.algebraMapMembership_12 _).2 ⟨_, hj.2.2⟩) (D.algebraMapMembership_12 _).1)) (fun h => ?_)
      ((P.valuation_le_one_iff _).1 hlt.le) (by
        rw [map_sub, map_one, map_mul, ← D.algebraMapEqConst, Valuation.map_one_sub_of_lt]
        rw [map_mul]
        exact (mul_le_of_le_one_left' (hconst _)).trans_lt hlt)
    change (j (1 - algebraMap F K ((j D.φ.1).coeff 0) * D.fderivIdentity)).coeff 0 = 0
    rw [map_sub, map_mul, HahnSeries.coeff_sub, coeffIdentity_46 (algebraMapEqZero_4 j _).ge h, (algebraMapEqA_6 j _).2,
      ← coeffIdentity_46 hj.2.1 h, ← map_mul, show D.φ.1 * D.fderivIdentity = 1 from mul_inv_cancel₀ hConstantCoeffEqZero, sub_self]

end Arithmetic.MilnorWood.Field
