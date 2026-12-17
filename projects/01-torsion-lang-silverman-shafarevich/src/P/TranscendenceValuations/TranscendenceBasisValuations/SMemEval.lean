import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubmodulePiecewiseCondition
import P.TranscendenceValuations.DualDerivationBases.SubsetBiUnionOfMemPosLogNonneg
import P.TranscendenceValuations.ResidueMaps.TransitionMap

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65.CeilDivOneCeilDivZeroTheory
open IntermediateField ValuationHeightToolkit UniformBounds GT Set UniformBoundedness.ReductionModP.J
open Fintype (card)

section
variable {Ω R L ι : Type} [Field Ω] [Field R] [Field L]
theorem valuationIffComap (O : ValuationSubring L) {a b : L} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h)]

theorem aevalIdentity_5 (f : R →+* L) (O : ValuationSubring L) (a b : R) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases h : b = 0
  · simp [h]
  · rw [valuationIffComap _ h, valuationIffComap _ ((map_ne_zero f).2 h), ValuationSubring.mem_comap, map_div₀]

theorem valuationEqOne_29 (f : R →+* L) (O : ValuationSubring L) {a : R} (h : (O.comap f).valuation a = 1) : O.valuation (f a) = 1 := by
  have e := h.trans (map_one (O.comap f).valuation).symm
  have p := (aevalIdentity_5 f O a 1).1 e.le
  have q := (aevalIdentity_5 f O 1 a).1 e.ge
  rw [map_one, map_one] at p q
  exact le_antisymm p q

theorem comapIffValuation_22 (f : R →+* L) (O : ValuationSubring L) (J : Set ι) (x : ι → R) : subalgebraMvPolynomial J (O.comap f).valuation x ↔ subalgebraMvPolynomial J O.valuation (f ∘ x) := by
  simp only [subalgebraMvPolynomial, aevalIdentity_5, Function.comp]

theorem algebraicIndependentEqZero [Algebra Ω R] [Algebra Ω L] (f : R →ₐ[Ω] L) (O : ValuationSubring L) {g a : R} {m : ℕ} {T : Finset Ω} {H : O.ValueGroup} (H1 : 1 ≤ H)
    (hc : ∀ c ∈ T, O.valuation (algebraMap Ω L c) ≤ H) (h : (O.comap (f : R →+* L)).valuation g ≤
      UniformBounds.ht (fun c : T => algebraMap Ω R c) (O.comap (f : R →+* L)) * (O.comap (f : R →+* L)).valuation a ^ m) :
    O.valuation (f g) ≤ H * O.valuation (f a) ^ m := by
  obtain ⟨β, hβ, -, e⟩ := valuationDistinct (fun c : T => algebraMap Ω R c) (O.comap (f : R →+* L))
  rw [← e, ← map_pow, ← map_mul, aevalIdentity_5, map_mul, map_mul, map_pow, map_pow] at h
  refine h.trans (mul_le_mul' ?_ le_rfl)
  rcases hβ with rfl | ⟨c, rfl⟩
  · rw [map_one, map_one]
    exact H1
  · exact (congrArg O.valuation (f.commutes c)).trans_le (hc c c.2)

theorem valuationEqMatrix [Algebra Ω R] {n : ℕ} (D : Fin n → Derivation Ω R R) (u : Fin n → R) : aevalInProof_3 D u = evalInProof D u / ∏ j, u j := by
  rw [div_eq_inv_mul, ← Finset.prod_inv_distrib, evalInProof, ← Matrix.det_mul_row, aevalInProof_3]
  exact congrArg Matrix.det (by ext a b; simp [div_eq_inv_mul])
end

section
variable {k L σ : Type} [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → L} {D : σ → Derivation k L L}
  {O : ValuationSubring L} {π : L}

theorem valuationEqOne_2 [CharZero k] (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (isHomogeneousIdentity : subringInProof_4 z D) (o : KillKillData k O) (p : IooCarrierCondition O π) (w : σ → L) :
    BoundedByJacobianPower D O 1 (evalInProof D w / (∏ j, w j) * π) 1 := by
  rcases valuationIff k L isHomogeneousIdentity.fg σ z D isHomogeneousIdentity O o with h | ⟨u, i, d, un⟩
  · exact h _
  obtain ⟨⟨E, ringHomEqMatrix, -⟩, ch⟩ := vEqZero k L isHomogeneousIdentity.fg σ u d.1
  obtain ⟨-, m, -, -, b, -⟩ := uniformBounds k L isHomogeneousIdentity.fg σ O u i d
  refine ⟨u, m, ?_⟩
  rw [(ch z D isHomogeneousIdentity).2 E ringHomEqMatrix w, one_mul, pow_one]
  have c := (b E ringHomEqMatrix w).1
  by_cases finsuppStrictBound : ∏ j, w j = 0
  · simp [finsuppStrictBound]
  rw [← map_prod, map_mul] at c
  rw [map_mul, map_div₀, map_mul, div_mul_eq_mul_div, div_le_iff₀ (O.valuation.pos_iff.2 finsuppStrictBound), mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' le_rfl (un.2.2 π p.2.1)).trans c)

theorem starIdentity (p : IooCarrierCondition O π) {β G : L} {H : O.ValueGroup} (hβ : O.valuation β = H) (H1 : 1 ≤ H) {m c : ℕ} {P : Prop} {_ : Decidable P}
    (a : BoundedByJacobianPower D O m (G * π ^ m) (H ^ c)) (b : H = 1 → P → BoundedByJacobianPower D O m G 1) :
    BoundedByJacobianPower D O m (G * π ^ (m - m ⌈/⌉ (if P then 1 else 0 : ℕ))) (H ^ (c + m)) := by
  by_cases h : P
  · rw [if_pos h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    rcases H1.eq_or_lt with e | l
    · exact (b e.symm h).mono (one_le_pow_of_one_le' H1 _)
    have i : H⁻¹ ≤ O.valuation π := by
      rw [← hβ, ← map_inv₀]
      refine p.2.2 _ ?_
      rw [map_inv₀, hβ]
      exact inv_lt_one_of_one_lt₀ l
    have r := a.smul (g' := (π ^ m)⁻¹) (γ' := H ^ (c + m)) (by
      rw [map_inv₀, map_pow, ← inv_pow, pow_add, mul_comm]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (inv_le_of_inv_le₀ (zero_lt_one.trans l) i) m))
    rwa [mul_comm G, inv_mul_cancel_left₀ (pow_ne_zero _ p.1)] at r
  · rw [if_neg h, ceilDiv_zero, Nat.sub_zero]
    exact a.mono (pow_le_pow_right' H1 (Nat.le_add_right _ _))
end

theorem sMemEval (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) {k L τ κ I : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {z : τ ⊕ I × κ → L} {D : τ ⊕ I × κ → Derivation k L L} {O : ValuationSubring L} {π : L}
    (isHomogeneousIdentity : subringInProof_4 z D) (o : KillKillData k O) (p : IooCarrierCondition O π) {m : ℕ} {H : O.ValueGroup} (s : τ → L) (u : I → κ → L) (j g : I → L)
    (e : evalInProof D (Sum.elim s fun p => u p.1 p.2) = ∏ i, j i) (hs : ∀ a, s a ≠ 0 ∧ O.valuation (s a) ≤ H)
    (hg : ∀ i, O.valuation (g i) ≤ H * O.valuation (j i / ∏ b, u i b) ^ m) :
    BoundedByJacobianPower D O m ((∏ i, g i) * π ^ m) (H ^ (card I + card τ * m)) ∧ (H = 1 → (∀ i b, O.valuation (u i b) = 1) → BoundedByJacobianPower D O m (∏ i, g i) 1) := by
  have G : O.valuation (∏ i, g i) ≤ H ^ card I * O.valuation (∏ i, j i / ∏ b, u i b) ^ m := by
    rw [map_prod, map_prod, ← Finset.prod_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => hg i
  refine ⟨?_, fun h1 hu => ⟨Sum.elim s fun p => u p.1 p.2, ?_, ?_⟩⟩
  · obtain ⟨u', m', a⟩ := valuationEqOne_2 vEqZero valuationIff uniformBounds isHomogeneousIdentity o p (Sum.elim s fun p => u p.1 p.2)
    have S : O.valuation (∏ a, s a) ≤ H ^ card τ := by
      rw [map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod' fun a _ => (hs a).2
    have s0 : ∏ a, s a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => (hs a).1
    rw [one_mul, pow_one, e, Fintype.prod_sum_type, Fintype.prod_prod_type] at a
    simp only [Sum.elim_inl, Sum.elim_inr] at a
    rw [Finset.prod_div_distrib] at G
    generalize (∏ i, ∏ b, u i b) = B, (∏ i, j i) = A, (∏ a, s a) = C at a G S s0
    have E : A / B * π = C * (A / (C * B) * π) := by rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ s0]
    refine ⟨u', m', ?_⟩
    calc O.valuation ((∏ i, g i) * π ^ m) ≤ H ^ card I * O.valuation (A / B) ^ m * O.valuation π ^ m := by
          rw [map_mul, map_pow]
          exact mul_le_mul' G le_rfl
      _ = H ^ card I * (O.valuation C * O.valuation (A / (C * B) * π)) ^ m := by rw [mul_assoc, ← mul_pow, ← map_mul, E, map_mul]
      _ ≤ H ^ card I * (H ^ card τ * O.valuation (evalInProof D u')) ^ m := mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' S a) m)
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add, mul_assoc]
  · rintro (a | a)
    exacts [(O.valuation_le_one_iff _).1 ((hs a).2.trans_eq h1), (O.valuation_le_one_iff _).1 (hu _ _).le]
  · rw [e]
    refine G.trans_eq ?_
    simp only [h1, one_pow, map_prod, map_div₀, hu, Finset.prod_const_one, div_one]
end submoduleInProof_65.CeilDivOneCeilDivZeroTheory
