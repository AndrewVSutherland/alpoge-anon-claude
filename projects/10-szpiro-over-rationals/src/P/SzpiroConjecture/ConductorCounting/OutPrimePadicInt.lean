module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padicIntIff (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem linearCombinationEq_3 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0) (hNormLtOne : V.b₄ = 0) (hNormLtOne_2 : V.b₆ = 0) :
    V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [b₄, ha₃] at hNormLtOne
  rw [b₆, ha₃] at hNormLtOne_2
  have h₄ : (2 : F) * V.a₄ = 0 := by linear_combination hNormLtOne
  have h₆ : (2 : F) ^ 2 * V.a₆ = 0 := by linear_combination hNormLtOne_2
  simpa [h2] using And.intro h₄ h₆

private theorem linearCombinationEq_2 {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0)
    (hb₂ : V.b₂ = 0) (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [c₄, hb₂] at hc
  rw [Δ, hb₂] at hΔ
  have hNormLtOne : V.b₄ = 0 := by
    have h : (2 : F) ^ 3 * 3 * V.b₄ = 0 := by linear_combination -hc
    simpa [h2, h3] using h
  have hNormLtOne_2 : V.b₆ = 0 := by
    have h : (3 : F) ^ 3 * V.b₆ ^ 2 = 0 := by linear_combination -hΔ - 8 * V.b₄ ^ 2 * hNormLtOne
    simpa [h3] using h
  exact linearCombinationEq_3 h2 ha₃ hNormLtOne hNormLtOne_2

private def VariableChangeZModCondition (V : WeierstrassCurve (ZMod p)) : Prop :=
  ∃ C : VariableChange (ZMod p), C.u = 1 ∧
    (C • V).a₃ = 0 ∧ (C • V).a₄ = 0 ∧ (C • V).a₆ = 0 ∧ (C • V).b₂ = 0

private theorem zModPowEqZeroIff_2 (V : WeierstrassCurve (ZMod 2)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : VariableChangeZModCondition V := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 12 * V.b₄ * h2
  rw [hb₂] at hΔ
  have hNormLtOne_2 : V.b₆ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination -hΔ - (4 * V.b₄ ^ 3 + 13 * V.b₆ ^ 2) * h2
  have ha₁ : V.a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₂] at hb₂
    linear_combination hb₂ - 2 * V.a₂ * h2
  have ha₃ : V.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₆] at hNormLtOne_2
    linear_combination hNormLtOne_2 - 2 * V.a₆ * h2
  obtain ⟨t, ht⟩ : ∃ t, t = V.a₆ + V.a₄ ^ 2 + V.a₄ ^ 2 * V.a₂ + V.a₄ ^ 3 := ⟨_, rfl⟩
  have arithmeticCondition_175 : V.a₄ ^ 2 = V.a₄ := ZMod.pow_card _
  have hFtImpl : t ^ 2 = t := ZMod.pow_card _
  refine ⟨⟨1, V.a₄, 0, t⟩, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [variableChange_a₃, variableChange_a₄, variableChange_a₆, variableChange_b₂,
      inv_one, Units.val_one, one_pow, one_mul]
  · linear_combination ha₃ + V.a₄ * ha₁ + t * h2
  · linear_combination 3 * arithmeticCondition_175 + (2 * V.a₄ + V.a₄ * V.a₂) * h2 - t * ha₁
  · linear_combination -hFtImpl - t * ha₃ - V.a₄ * t * ha₁ - ht
  · linear_combination hb₂ + 6 * V.a₄ * h2

private theorem zModPowEqZeroIff (V : WeierstrassCurve (ZMod 3)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : VariableChangeZModCondition V := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 8 * V.b₄ * h3
  rw [hb₂] at hΔ
  have hNormLtOne : V.b₄ = 0 := pow_eq_zero_iff three_ne_zero |>.1 <| by
    linear_combination hΔ + (3 * V.b₄ ^ 3 + 9 * V.b₆ ^ 2) * h3
  have hF : V.b₆ ^ 3 = V.b₆ := ZMod.pow_card _
  set C : VariableChange (ZMod 3) := ⟨1, -V.b₆, 0, V.a₃ - V.b₆ * V.a₁⟩ with hC
  have hToZMod : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination (V.a₃ - V.b₆ * V.a₁) * h3
  have hFderiv : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hb₂ - 4 * V.b₆ * h3
  have hPowEqBy_300 : (C • V).b₄ = 0 := by
    simp only [hC, variableChange_b₄, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hNormLtOne - V.b₆ * hb₂ + 2 * V.b₆ ^ 2 * h3
  have hPowIdentity_113 : (C • V).b₆ = 0 := by
    simp only [hC, variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -hF - 2 * V.b₆ * hNormLtOne + V.b₆ ^ 2 * hb₂ - V.b₆ ^ 3 * h3
  obtain ⟨h₄, h₆⟩ := linearCombinationEq_3 (by decide) hToZMod hPowEqBy_300 hPowIdentity_113
  exact ⟨C, rfl, hToZMod, h₄, h₆, hFderiv⟩

private theorem zModLeOfDvd_2 (hp : 5 ≤ p) (V : WeierstrassCurve (ZMod p))
    (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : VariableChangeZModCondition V := by
  have hNeInProof {n : ℕ} (h0 : 0 < n) (hn : n < 5) : (n : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).1 h)
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hNeInProof (n := 2) (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hNeInProof (n := 3) (by norm_num) (by norm_num)
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2 ^ 2 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h2) h3
  set C : VariableChange (ZMod p) :=
    ⟨1, -V.b₂ / 12, 0, -(V.a₃ - V.b₂ / 12 * V.a₁) / 2⟩ with hC
  have hToZMod : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have hFderiv : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have hc' : (C • V).c₄ = 0 := by rw [variableChange_c₄, hc, mul_zero]
  have hValueNeZero_15 : (C • V).Δ = 0 := by rw [variableChange_Δ, hΔ, mul_zero]
  obtain ⟨h₄, h₆⟩ := linearCombinationEq_2 h2 h3 hToZMod hFderiv hc' hValueNeZero_15
  exact ⟨C, rfl, hToZMod, h₄, h₆, hFderiv⟩

private theorem outPrime_43 (V : WeierstrassCurve (ZMod p)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : VariableChangeZModCondition V := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact zModPowEqZeroIff_2 V hc hΔ
  rcases eq_or_ne p 3 with rfl | h3
  · exact zModPowEqZeroIff V hc hΔ
  have := (Fact.out : p.Prime).two_le
  exact zModLeOfDvd_2 (by omega) V hc hΔ

theorem outPrimePadicInt : PrimeWeierstrassCurveCondition_40 := by
  intro p _ W hΔ hc
  rw [padicIntIff] at hΔ hc
  obtain ⟨C, hu, h₃, h₄, h₆, h₂⟩ := outPrime_43 (W.map PadicInt.toZMod)
    (by rwa [map_c₄]) (by rwa [map_Δ])
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.r
  obtain ⟨s, hs⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.s
  obtain ⟨t, ht⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.t
  have hmapImpl : ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).map PadicInt.toZMod =
      C • W.map PadicInt.toZMod := by
    rw [← map_variableChange]
    congr 1
    ext <;> simp [VariableChange.map, hu, hr, hs, ht]
  refine ⟨_, ⟨r, s, t, rfl⟩, ?_⟩
  simp only [HasCuspAtOrigin, padicIntIff, ← map_a₃, ← map_a₄, ← map_a₆, ← map_b₂,
    hmapImpl]
  exact ⟨h₃, h₄, h₆, h₂⟩

end Corollaries.ConductorCount
