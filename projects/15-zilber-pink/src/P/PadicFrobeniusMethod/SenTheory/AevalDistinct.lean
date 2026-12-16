import P.PadicFrobeniusMethod.SenTheory.ValuationBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

section
variable [CharZero C] [IsAlgClosed C] [Algebra.IsAlgebraic K C] (B : Base K C p)
  (L : IntermediateField (intermediateFieldInProof_32 K C p) C) [FiniteDimensional (intermediateFieldInProof_32 K C p) L]
include B
theorem Base.ackMembership (σ : C ≃ₐ[intermediateFieldInProof_32 K C p] C) {r : ℝ} (r1 : r < 1) (h : ∀ y ∈ L, ‖y‖ ≤ 1 → ‖σ y - y‖ ≤ r) : ∀ y ∈ L, σ y = y := by
  obtain ⟨t, t1, ht⟩ := B.valuationBound_3 L
  obtain ⟨ϖ, finsuppStrictBound, w1Impl, w2Impl⟩ := B.isOpenMemTarget (max_lt (max_lt r1 t1) B.lt)
  simp only [max_lt_iff] at w1Impl
  have submoduleExpSym := B.aIdentity.trans w1Impl.2
  have submoduleInProof_20 := norm_pos_iff.1 submoduleExpSym
  have hMinpolyIdentity_7 : ϖ ∈ L := L.algebraMap_mem ⟨ϖ, finsuppStrictBound⟩
  have equivPerm : σ ϖ = ϖ := σ.commutes ⟨ϖ, finsuppStrictBound⟩
  have key : ∀ n : ℕ, ∀ y ∈ L, ‖y‖ ≤ 1 → ‖σ y - y‖ ≤ ‖ϖ‖ ^ n := fun n => by
    induction n with
    | zero => exact fun y a b => (h y a b).trans (r1.le.trans_eq (pow_zero _).symm)
    | succ n ih =>
      intro y a b
      obtain ⟨z, z0, z1Impl, z2Impl⟩ := ht y a b
      have d1 := h z z0 z1Impl
      have d2 := ih z z0 z1Impl
      have d3 := ih _ (div_mem (sub_mem a (pow_mem z0 p)) hMinpolyIdentity_7) ((norm_div _ _).trans_le
        (div_le_one_of_le₀ (z2Impl.trans w1Impl.1.2.le) submoduleExpSym.le))
      rw [show σ y - y = ((z + (σ z - z)) ^ p - z ^ p - (σ z - z) ^ p) + (σ z - z) ^ p +
        ϖ * (σ ((y - z ^ p) / ϖ) - (y - z ^ p) / ϖ) by rw [map_div₀, map_sub, map_pow, equivPerm, add_sub_cancel]; field_simp; ring,
        pow_succ']
      refine add_memInProof (add_memInProof ((finrankIdentity B.prime z1Impl (d1.trans r1.le)).trans (mul_le_mul w1Impl.2.le d2 (norm_nonneg _) submoduleExpSym.le)) ?_)
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left d3 submoduleExpSym.le))
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg _) (d1.trans r1.le) B.prime.two_le).trans ((sq _).trans_le
        (mul_le_mul (d1.trans w1Impl.1.1.le) d2 (norm_nonneg _) submoduleExpSym.le))
  intro y hy
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (‖y‖ + 1)⁻¹) w2Impl
  have y1Impl : ‖ϖ ^ k * y‖ ≤ 1 := by
    have := (lt_inv_mul_iff₀ (by positivity)).1 (hk.trans_eq (mul_one _).symm)
    rw [norm_mul, norm_pow]
    nlinarith [pow_pos submoduleExpSym k]
  refine mul_left_cancel₀ (pow_ne_zero k submoduleInProof_20) (by_contra fun c => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 c)) w2Impl
  exact hn.not_ge (by simpa only [map_mul, map_pow, equivPerm] using key n _ (mul_mem (pow_mem hMinpolyIdentity_7 k) hy) y1Impl)
theorem Base.aevalDistinct {r : ℝ} (r1 : r < 1) : ∃ y ∈ L, ‖y‖ ≤ 1 ∧ ∀ σ : C ≃ₐ[intermediateFieldInProof_32 K C p] C, (∃ x ∈ L, σ x ≠ x) → r < ‖σ y - y‖ := by
  classical
  have key : ∀ (S : Finset (C ≃ₐ[intermediateFieldInProof_32 K C p] C)) (r : ℝ), r < 1 →
      ∃ y ∈ L, ‖y‖ ≤ 1 ∧ ∀ σ ∈ S, (∃ x ∈ L, σ x ≠ x) → r < ‖σ y - y‖ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun r _ => ⟨1, one_mem _, norm_one.le, by simp⟩
    | insert τ S _ ih =>
      intro r r1
      obtain ⟨ϖ, finsuppStrictBound, w1Impl, w2Impl⟩ := B.isOpenMemTarget (max_lt (by linarith : (1 + r) / 2 < 1) one_pos)
      obtain ⟨w1Impl, submoduleExpSym⟩ := max_lt_iff.1 w1Impl
      have hValuationEqMax : r < ‖ϖ‖ * ‖ϖ‖ := by nlinarith [sq_nonneg (1 - ‖ϖ‖)]
      obtain ⟨y, y0Impl, y1Impl, y2⟩ := ih _ w2Impl
      by_cases c : (∃ x ∈ L, τ x ≠ x) → r < ‖τ y - y‖
      · exact ⟨y, y0Impl, y1Impl, Finset.forall_mem_insert _ _ _ |>.2 ⟨c, fun σ a b => lt_trans (by linarith) (y2 σ a b)⟩⟩
      obtain ⟨⟨x, x0, x1⟩, c⟩ := Classical.not_imp.1 c
      obtain ⟨u, u0, u1, primrecGtUnpair⟩ : ∃ u ∈ L, ‖u‖ ≤ 1 ∧ ‖ϖ‖ < ‖τ u - u‖ := by
        by_contra! a
        exact x1 (B.ackMembership L τ w2Impl a x x0)
      have e : ∀ σ : C ≃ₐ[intermediateFieldInProof_32 K C p] C, σ (y + ϖ * u) - (y + ϖ * u) = σ y - y + ϖ * (σ u - u) := fun σ => by
        rw [map_add, map_mul, show σ ϖ = ϖ from σ.commutes ⟨ϖ, finsuppStrictBound⟩]; ring
      refine ⟨y + ϖ * u, add_mem y0Impl (mul_mem (L.algebraMap_mem ⟨ϖ, finsuppStrictBound⟩) u0), add_memInProof y1Impl (mulLeMax w2Impl.le u1),
        Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ => ?_, fun σ a b => ?_⟩⟩
      · have : r < ‖ϖ * (τ u - u)‖ := hValuationEqMax.trans ((mul_lt_mul_of_pos_left primrecGtUnpair submoduleExpSym).trans_eq (norm_mul _ _).symm)
        rwa [e, add_comm, mvPolynomialEqAdjoin ((not_lt.1 c).trans_lt this)]
      · rw [e, mvPolynomialEqAdjoin (b := ϖ * (σ u - u)) ((mulLeMax le_rfl (coordLeWithZero ((B.iso (σ.restrictScalars K) u).trans_le u1) u1)).trans_lt (y2 σ a b))]
        exact lt_trans (by linarith) (y2 σ a b)
  choose τ hτ using ext L
  obtain ⟨y, y0Impl, y1Impl, y2⟩ := key (Finset.univ.image τ) r r1
  refine ⟨y, y0Impl, y1Impl, fun σ ⟨x, x0, x1⟩ => ?_⟩
  have e : ∀ z ∈ L, τ (σ.toAlgHom.comp L.val) z = σ z := fun z hz => hτ _ ⟨z, hz⟩
  rw [← e y y0Impl]
  exact y2 _ (Finset.mem_image_of_mem τ (Finset.mem_univ _)) ⟨x, x0, (e x x0).trans_ne x1⟩
end

theorem algebraMapIdentity_82 {A Ω : Type} [Field A] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] (τ : A ≃+* A) :
    ∃ σ : Ω ≃+* Ω, ∀ a, σ (algebraMap A Ω a) = algebraMap A Ω (τ a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A Ω
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := (hs.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s τ)).trans hs.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun a => (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (algebraMap A _ a)).trans ?_⟩
  simp [e]

theorem aevalDistinct {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (ν : AbsoluteValue Ω ℝ) (K : Subfield Ω) (b : Finset Ω) (r : ℝ)
    (hp : p.Prime) (sumLeMul : IsNonarchimedean ν) (lt : ν p < 1)
    (hK : ∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1))
    (iso : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) (hb : ∀ a ∈ b, IsAlgebraic K a) (r1 : r < 1) :
    ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω), ν y ≤ 1 ∧ ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) →
      (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y) := by
  let A := algebraicClosure K Ω
  letI : NormedField A := (ν.comp (algebraMap A Ω).injective).toNormedField
  haveI : IsUltrametricDist A := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => sumLeMul x y
  haveI : IsAlgClosed A := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have B : Base K A p := ⟨.subringLinearMap hp lt fun a => (hK a a.2).1,
    fun a h => ((hK a a.2).2 h).elim fun c e => ⟨⟨c, e.1⟩, e.2⟩, fun τ x => by
      obtain ⟨σ, hσ⟩ := algebraMapIdentity_82 (Ω := Ω) τ.toRingEquiv
      exact (congrArg ν (hσ x)).symm.trans (iso σ (fun a ha => (hσ (algebraMap K A ⟨a, ha⟩)).trans
        (congrArg Subtype.val (τ.commutes ⟨a, ha⟩))) x (mem_algebraicClosure_iff.1 x.2))⟩
  haveI := (b.finite_toSet.preimage (f := fun x : A => (x : Ω)) Subtype.val_injective.injOn).to_subtype
  haveI := finiteDimensional_adjoin (K := intermediateFieldInProof_32 K A p) (S := (fun x : A => (x : Ω)) ⁻¹' b) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  obtain ⟨y, y0Impl, y1Impl, y2⟩ := B.aevalDistinct (adjoin (intermediateFieldInProof_32 K A p) ((fun x : A => (x : Ω)) ⁻¹' b)) r1
  refine ⟨y, ?_, y1Impl, fun σ s1 s2 ⟨a, a1, a2⟩ => ?_⟩
  · let T := (Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω)).comap (algebraMap A Ω)
    have k : intermediateFieldInProof_32 K A p ≤ T.toIntermediateField fun x => Subfield.subset_closure (.inl (.inl x.2)) :=
      adjoin_le_iff.2 fun z ⟨j, e⟩ => Subfield.subset_closure (.inr ⟨j, congrArg Subtype.val e⟩)
    exact (adjoin_le_iff (T := T.toIntermediateField fun x => k x.2)).2 (fun z hz => Subfield.subset_closure (.inl (.inr hz))) y0Impl
  · let τ := (AlgEquiv.ofRingEquiv (f := σ) fun x : K => s1 x x.2).restrictNormal A
    have t : ∀ x : A, (τ x : Ω) = σ x := AlgEquiv.restrictNormal_commutes _ A
    have k : ∀ x ∈ intermediateFieldInProof_32 K A p, τ x = x := fun x hx => by
      induction hx using adjoin_induction with
      | mem z h => exact h.elim fun j e => Subtype.ext ((t z).trans (s2 _ j (congrArg Subtype.val e)))
      | algebraMap a => exact τ.commutes a
      | add a b _ _ x y => rw [map_add, x, y]
      | inv a _ x => rw [map_inv₀, x]
      | mul a b _ _ x y => rw [map_mul, x, y]
    rw [← t]
    exact y2 (AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun x => k x x.2) ⟨⟨a, mem_algebraicClosure_iff.2 (hb a a1)⟩,
      subset_adjoin _ _ a1, fun e => a2 ((t _).symm.trans (congrArg Subtype.val e))⟩

end
end PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
