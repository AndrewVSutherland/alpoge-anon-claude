import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AlgebraicCoordinates.SubmoduleMatrixCondition
open Module
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
open W (finrankIdentity)

theorem starStarMulEq (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {E : Subfield ℂ} (cn : Countable E) {c : ℂ} (a : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E := by
  have al : IsAlgebraic E c := (a2 E cn).2.1 c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, h, rfl⟩; exact a σ h))
  have k : ∀ b : Bool, IsAlgebraic E (cond b c 1) := fun b => by cases b; exacts [isAlgebraic_one, al]
  obtain ⟨d, σ, s1, -, ⟨L, fd, l1, l2Impl⟩, s2⟩ := (a2 E cn).2.2 Bool (fun b => cond b c 1) (fun z => one_ne_zero (congrFun z false))
    fun c₀ c => by rw [div_eq_mul_inv]; exact (k c).mul (k c₀).inv
  have hd : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i i' => s2 i i' ⟨1, one_ne_zero, funext fun b => by
    cases b <;> simp [a _ (s1 _)]⟩⟩
  have m := l2Impl false true
  rw [IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans hd) finrank_pos), IntermediateField.mem_bot] at m
  obtain ⟨y, hy⟩ := m
  rw [← hy.trans (div_one c)]
  exact y.2
theorem xMemE (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {k : Subfield ℂ} (cn : Countable k) {H : Type} [Group H] [Finite H] (ρ : (ℂ ≃ₐ[k] ℂ) →* H) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧ IsGalois k E ∧ finrank k E ∣ Nat.card H ∧
      ∀ x, (∀ σ, ρ σ = 1 → σ x = x) → x ∈ E := by
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k ℂ, ∀ x, x ∈ E ↔ ∀ σ, ρ σ = 1 → σ x = x :=
    ⟨IntermediateField.fixedField ρ.ker, IntermediateField.mem_fixedField_iff _⟩
  have st : ∀ (σ : ℂ ≃ₐ[k] ℂ) (x : E), σ x ∈ E := fun σ x => (hE _).2 fun τ h =>
    (σ.apply_symm_apply _).symm.trans (congrArg σ ((hE _).1 x.2 (σ⁻¹ * τ * σ) (by rw [map_mul, map_mul, h, mul_one, map_inv, inv_mul_cancel])))
  let r₀ : (ℂ ≃ₐ[k] ℂ) →* (E →ₐ[k] E) := ⟨⟨fun σ => (σ.toAlgHom.comp E.val).codRestrict E.toSubalgebra (st σ), AlgHom.ext fun _ => rfl⟩,
    fun _ _ => AlgHom.ext fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (ℂ ≃ₐ[k] ℂ) →* (E ≃ₐ[k] E), ∀ σ x, (r σ x : ℂ) = σ x :=
    ⟨(AlgEquiv.algHomUnitsEquiv k E).toMonoidHom.comp r₀.toHomUnits, fun _ _ => rfl⟩
  have natDegreeBound : Nat.card r.range ∣ Nat.card H := by
    rw [← Subgroup.index_ker]
    exact (Subgroup.index_dvd_of_le (H := ρ.ker) fun σ h => AlgEquiv.ext fun x => Subtype.ext ((hr σ x).trans ((hE _).1 x.2 σ h))).trans
      ((Subgroup.index_ker ρ).dvd.trans (Subgroup.card_subgroup_dvd_card _))
  have : Finite r.range := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' natDegreeBound)
  have := Fintype.ofFinite r.range
  have b : IntermediateField.fixedField r.range = ⊥ := eq_bot_iff.2 fun x h => IntermediateField.mem_bot.2 ⟨⟨x, starStarMulEq a2 cn fun σ s =>
    (hr (AlgEquiv.ofRingEquiv (f := σ) fun y => s y y.2) x).symm.trans (congrArg Subtype.val
      ((IntermediateField.mem_fixedField_iff _ _).1 h _ ⟨_, rfl⟩))⟩, rfl⟩
  have f : finrank (IntermediateField.fixedField r.range) E = Fintype.card r.range := FixedPoints.finrank_eq_card r.range E
  rw [b, IntermediateField.finrank_bot', ← Nat.card_eq_fintype_card] at f
  have fd : FiniteDimensional k E := Module.finite_of_finrank_pos (f ▸ Nat.card_pos)
  exact ⟨E, fd, IsGalois.of_fixedField_eq_bot k E (eq_bot_iff.2 fun x h => b.le fun g => h ⟨g, trivial⟩), f ▸ natDegreeBound, fun x => (hE x).2⟩
theorem algebraicNumbersCountable : (AlgebraicNumbersImpl : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem countableFinrankIdentity {κ : Type} [Finite κ] (x : κ → ℂ) : Countable (finrankIdentity x) := by
  rw [finrankIdentity, ← Subfield.closure_eq AlgebraicNumbersImpl, ← Subfield.closure_union]
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2
    (algebraicNumbersCountable.union (Set.countable_range _))) le_rfl))
theorem lamInProof_9 {κ : Type} {a b : κ → ℂ} (a0 : a ≠ 0) (b0Impl : b ≠ 0) (h : ∀ i l, a i * b l = a l * b i) : IdealIndRenameBindData a b := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 a0
  have e : b = (b i / a i) • a := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, mul_comm, h, mul_comm]
  exact ⟨_, fun z => b0Impl (by rw [e, z, zero_smul]), e⟩
theorem finrankLeNcard (n : ℕ) {L : ℕ} [NeZero L] : Finite (FlipCondition n (ZMod L))ˣ ∧ Nat.card (FlipCondition n (ZMod L))ˣ ≤ L ^ n ^ 2 := by
  have : Finite (FlipCondition n (ZMod L)) := inferInstanceAs (Finite (Fin n → Fin n → ZMod L))
  refine ⟨inferInstance, (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq ?_⟩
  show Nat.card (Fin n → Fin n → ZMod L) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, sq]

end PureShimura.AlgebraicCoordinates.SubmoduleMatrixCondition
