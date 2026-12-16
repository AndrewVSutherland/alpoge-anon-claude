import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.TranscendenceBasisValuations.PowMemPowLeibniz

set_option autoImplicit false
noncomputable section
namespace UniformBounds.InvZeroIsEmptyIffIsAlgebraicTheory
open Submodule Set
theorem chartAtEqFderiv : UniformBounds.SubmoduleFiniteDimensionalCondition := by
  intro Ω R _ _ _ _ _ κ _ _ y D isHomogeneousIdentity M x θ e N minpolyIdentity τ _ δ V m ρ hδ fg m0
  have o : 1 ∈ aevalIdentity_2 Ω x := subset_span (minpolyIdentity.mem (.inl rfl))
  have w1Impl : 1 ∈ submoduleInProof_53 Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => minpolyIdentity.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J hJImpl using this
    exact subset_span ⟨J, matrixEqOne_11 (D ·) (x ∘ J) (hJImpl none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (hJImpl (some b))).trans (isHomogeneousIdentity.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := specialisesElim x rfl o minpolyIdentity.top minpolyIdentity.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = ρ * (Fintype.card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i ≤ m * l - i * m * (Fintype.card κ + 1) := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le_sub_of_add_le (Nat.le.intro (k := (m + 1) * t * (Fintype.card κ + 1) + m * (3 * c * (i + t))) ?_)
    ring
  refine ⟨l, fun i => (aevalIdentity_2 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), hl ▸ Nat.le_add_right _ _, ?_, ?_,
    d ^ (3 * (ρ - 0)), finsuppAntidiagIffDegree o (pm d1 _) (((Nat.le_add_right _ _).trans (b 0 (Nat.zero_le _))).trans (Nat.sub_le _ _)), pow_ne_zero _ d0, 1, oneMemPow o _, mul_one _⟩
  · rintro i hi v hvImpl _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v hvImpl u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (oneMemPow w1Impl (i * m))) (finsuppAntidiagIffDegree o (ofRealIdentity_4 (pm d1 (3 * (ρ - i))) hu) (b i hi))
    rw [mul_one, ← mul_assoc] at this
    exact this
end UniformBounds.InvZeroIsEmptyIffIsAlgebraicTheory
