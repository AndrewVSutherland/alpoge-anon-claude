import P.PointedCurveHeights.FunctionFieldModels.NumberFieldFinrankConditionConst

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace NumberFieldFinrankCondition
variable (D : NumberFieldFinrankCondition F K g)

def ring (ψ : K) : Subring K := (integralClosure (Algebra.adjoin D.O {ψ}) K).toSubring

theorem isIntegralIff_3 {ψ f : K} : f ∈ D.ring ψ ↔ IsIntegral (Algebra.adjoin D.O {ψ}) f := Iff.rfl

theorem algebraMapMembership_12 (ψ : K) : ψ ∈ D.ring ψ ∧ ∀ a : D.O, algebraMap F K a ∈ D.ring ψ :=
  ⟨isIntegral_algebraMap (x := (⟨ψ, Algebra.self_mem_adjoin_singleton _ _⟩ : Algebra.adjoin D.O {ψ})),
    fun a => isIntegral_algebraMap (x := algebraMap D.O (Algebra.adjoin D.O {ψ}) a)⟩

theorem genLeDetLog {ψ : K} (P : ValuationSubring K) (hψ : ψ ∈ P) (hO : ∀ a : D.O, algebraMap F K a ∈ P) {f : K}
    (hf : f ∈ D.ring ψ) : f ∈ P := by
  have h : ∀ x ∈ Algebra.adjoin D.O {ψ}, x ∈ P := fun x hx => Algebra.adjoin_induction (by simpa) hO
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((D.isIntegralIff_3.1 hf).map_of_comp_eq (T := P)
    ((Algebra.adjoin D.O {ψ}).val.toRingHom.codRestrict P fun x => h x x.2) (RingHom.id K) rfl)
  exact y.2

def mvPolynomialIdentity_12 : D.ring D.φ.1 →+* D.V :=
  (D.ring D.φ.1).subtype.codRestrict D.V fun f => D.genLeDetLog D.V D.φ.2 (fun a => (D.const a).2) f.2

@[simp] theorem fIdentity_53 (f : D.ring D.φ.1) : (D.mvPolynomialIdentity_12 f : K) = f := rfl

def polynomialIdentity : D.ring D.φ.1 →+* D.L := D.ρ.comp D.mvPolynomialIdentity_12

theorem isNoetherianRingInProof (coeffIffRange : RegularImpl) : IsNoetherianRing (D.ring D.φ.1) := by
  have : Algebra.FiniteType D.O (Algebra.adjoin D.O {D.φ.1}) := .adjoin_of_finite (Set.finite_singleton _)
  have := Algebra.FiniteType.isNoetherianRing D.O (Algebra.adjoin D.O {D.φ.1})
  have := ((coeffIffRange F K g D).2.2.2 D.φ.1 (by simp)).1
  exact IsNoetherianRing.of_finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K)

theorem evalDistinct_3 (cl : ValuationSubringIdealCondition_2) (coeffIffRange : RegularImpl) (y : K) :
    ∃ a ∈ D.ring D.φ.1, ∃ b ∈ D.ring D.φ.1, b ≠ 0 ∧ y = a / b := by
  have clear {f : K} (hf : IsIntegral (Algebra.adjoin F {D.φ.1}) f) :
      ∃ e : D.O, algebraMap F K e ≠ 0 ∧ algebraMap F K e * f ∈ D.ring D.φ.1 := by
    obtain ⟨a, ha⟩ := (coeffIffRange F K g D).2.2.1 f
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := D.O) a
    have h0 : (q : F) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hq
    refine ⟨q, (map_ne_zero _).2 h0, (((coeffIffRange F K g D).2.2.2 D.φ.1 (by simp)).2 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
      .mul (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) q)) hf⟩⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, show q * (algebraMap D.O F p / algebraMap D.O F q) = p from
      mul_div_cancel₀ _ h0]
    exact (D.V.valuation_le_one_iff _).2 (D.const p).2
  obtain ⟨c, hc, h0, hy⟩ := (cl F K _ D.transcendentalFiniteDimensional_2.1 D.transcendentalFiniteDimensional_2.2).2.2.1 y
  obtain ⟨d, hd, hdc⟩ := clear (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {D.φ.1})))
  obtain ⟨e, he, hValueNonneg_46⟩ := clear hy
  refine ⟨_, mul_mem ((D.algebraMapMembership_12 _).2 d) hValueNonneg_46, _, mul_mem ((D.algebraMapMembership_12 _).2 e) hdc,
    mul_ne_zero he (mul_ne_zero hd h0), ?_⟩
  change y = _ / (_ * (_ * c))
  field_simp

theorem isDedekindDomainNePolynomial (cl : ValuationSubringIdealCondition_2) (coeffIffRange : RegularImpl) (on : ValuationSubringFintyCondition) :
    IsDedekindDomain D.polynomialIdentity.range ∧ ∀ y : D.L, ∃ a b, D.polynomialIdentity b ≠ 0 ∧ y = D.polynomialIdentity a / D.polynomialIdentity b := by
  have := (coeffIffRange F K g D).1
  obtain ⟨-, hD, hc, -⟩ := cl D.κ D.L _ D.transcendentalFiniteDimensional.1 D.transcendentalFiniteDimensional.2
  have h (y : D.L) : y ∈ D.polynomialIdentity.range ↔ IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y :=
    ⟨fun ⟨f, hf⟩ => (on F K g D y).2 ⟨D.mvPolynomialIdentity_12 f, f.2, hf⟩, fun hy =>
      have ⟨f, hf, e⟩ := (on F K g D y).1 hy; ⟨⟨f, hf⟩, e⟩⟩
  refine ⟨?_, fun y => ?_⟩
  · rw [show D.polynomialIdentity.range = (integralClosure (Algebra.adjoin D.κ {D.ρ D.φ}) D.L).toSubring from Subring.ext h]
    exact hD
  · obtain ⟨c, hc, h0, hy⟩ := hc y
    obtain ⟨a, ha⟩ := (h _).2 hy
    obtain ⟨b, rfl⟩ := (h c).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin D.κ {D.ρ D.φ})))
    exact ⟨a, b, h0, by rw [ha, mul_div_cancel_left₀ _ h0]⟩

theorem ringHomEqIdeal (coeffIffRange : RegularImpl) {π : D.O} (hπ : Irreducible π) :
    RingHom.ker D.polynomialIdentity = Ideal.span {⟨algebraMap F K π, (D.algebraMapMembership_12 _).2 π⟩} := by
  have hk (a : D.O) : D.ρ (D.const a) = 0 ↔ π ∣ a := by
    rw [← D.algebraMapEqConst, map_eq_zero, ← not_ne_iff, isUnitIff_3 D.surjectiveInProof_18, ← Ideal.mem_span_singleton,
      ← hπ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine le_antisymm (fun f hf => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ((hk π).2 dvd_rfl))
  obtain ⟨-, h1, h2, h3⟩ := coeffIffRange F K g D
  have h3 := (h3 D.φ.1 (by simp)).2
  have hf := (h1 (D.mvPolynomialIdentity_12 f)).1 hf
  obtain ⟨a, ha⟩ := h2 f
  rw [fIdentity_53, ha] at hf
  have haO := (D.algebraMapMembership a).1 ((D.V.valuation_le_one_iff _).1 hf.le)
  obtain ⟨b, hb⟩ := (hk ⟨a, haO⟩).1 ((h1 _).2 hf)
  obtain rfl : a = π * b := congrArg Subtype.val hb
  have h0 : (π : F) ≠ 0 := by simpa using hπ.ne_zero
  refine Ideal.mem_span_singleton'.2 ⟨⟨f * algebraMap F K (π : F)⁻¹, (h3 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
    .mul ((h3 _).1 f.2).2 (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) _))⟩⟩,
    Subtype.ext (by simp [h0])⟩
  rw [map_mul, ha, ← map_mul, ← map_mul, mul_comm (π : F), mul_inv_cancel_right₀ h0]
  exact (D.V.valuation_le_one_iff _).2 (D.const b).2

end NumberFieldFinrankCondition

end Arithmetic.MilnorWood.Field
