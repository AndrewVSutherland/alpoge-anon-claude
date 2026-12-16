import P.SiegelSubdomainBounds.SubdomainZilberPink.SubmoduleCompletion
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubgroupRingAut
import P.PureShimuraVarieties.GeneralPosition.GeneralPosition
set_option autoImplicit false
namespace SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
open Matrix Complex Set SubdomainZilberPink.ColIdentityBallData SubdomainZilberPink.IsDomainHenselianLocalRingCondition SubdomainZilberPink.PtsTailGtCondition
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie existsSurjectiveMapRingHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k l : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → Pt g → Pt g} {j : G → Pt g → ℂ} {Λ Γ : Subgroup G}
  {f f' : Pt g → ℂ} {W : Set (Pt g)}

theorem equivLeCard {A : Type} {𝒱 : Set (A → ℂ)} (h0 : 𝒱.Nonempty) (h : ∀ f ∈ 𝒱, ∀ f' ∈ 𝒱, ∀ c : ℂ, (fun x => f x + c * f' x) ∈ 𝒱)
    {P : Set A} (hP : P.Finite) : (∀ p ∈ P, ∃ f ∈ 𝒱, f p ≠ 0) → ∃ f ∈ 𝒱, ∀ p ∈ P, f p ≠ 0 := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact fun _ => h0.imp fun _ u => ⟨u, nofun⟩
  | @insert p P _ hP ih =>
    intro u
    obtain ⟨⟨f', b1Impl, b2Impl⟩, u⟩ := forall_mem_insert.1 u
    obtain ⟨f, b3Impl, b4Impl⟩ := ih u
    obtain ⟨c, hc⟩ := ((hP.insert p).image fun x => -f x / f' x).exists_notMem
    refine ⟨_, h f b3Impl f' b1Impl c, fun x hx e => ?_⟩
    by_cases z : f' x = 0
    · exact hx.elim (fun v => b2Impl (v ▸ z)) fun v => b4Impl x v (by simpa [z] using e)
    · exact hc ⟨x, hx, (div_eq_iff z).2 (neg_eq_of_add_eq_zero_right e)⟩

theorem fderivGt_3 (c : ℂ) : IsFormImpl 𝔥 a j w Λ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖ ^ 2, 0, fun _ _ _ _ => by simp⟩
theorem mulIdentity_68 (h : IsFormImpl 𝔥 a j w Λ k f) (h' : IsFormImpl 𝔥 a j w Λ l f') : IsFormImpl 𝔥 a j w Λ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, n, b⟩ := h.matrixEqFinitePlace
  obtain ⟨C', n', b'⟩ := h'.matrixEqFinitePlace
  refine ⟨h.holo.mul h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', n + n',
    fun τ t Y y => ?_⟩
  have := detPos t
  rw [norm_mul, mul_pow, mul_add, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
  exact mul_le_mul (b τ t Y y) (b' τ t Y y) (by positivity) (le_trans (by positivity) (b τ t Y y))
theorem formEqSym (h : IsFormImpl 𝔥 a j w Λ k f) (h' : IsFormImpl 𝔥 a j w Λ k f') : IsFormImpl 𝔥 a j w Λ k fun τ => f τ + f' τ := by
  obtain ⟨C, n, b⟩ := h.matrixEqFinitePlace
  obtain ⟨C', n', b'⟩ := h'.matrixEqFinitePlace
  refine ⟨h.holo.add h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, 2 * |C| + 2 * |C'|, n + n',
    fun τ t Y y => ?_⟩
  have p := (pow_pos (detPos t) (w * k)).le
  have q : 1 ≤ 1 + (Yᵀ * Y).trace := le_add_of_nonneg_right (traceNonneg Y)
  have b1Impl := (b τ t Y y).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (Nat.le_add_right n n'))
    (by positivity) (abs_nonneg _))
  have b2Impl := (b' τ t Y y).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (Nat.le_add_left n' n))
    (by positivity) (abs_nonneg _))
  have b3Impl : ‖f τ + f' τ‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * ‖f' τ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f τ‖ - ‖f' τ‖)])
  linarith [mul_le_mul_of_nonneg_right b3Impl p]
theorem emptyIffIsAlgebraic : Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) ∅ :=
  isClosedIffTop.2 ⟨empty_subset _, fun _ _ _ => ⟨_, ⟨0, fderivGt_3 1⟩, one_ne_zero, nofun⟩⟩
theorem closedForms (Y Z : Set (Pt g)) (y : Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) Y) (z : Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) Z) :
    Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) (Y ∪ Z) :=
  isClosedIffTop.2 ⟨union_subset (isClosedIffTop.1 y).1 (isClosedIffTop.1 z).1, fun x u n =>
    let ⟨_, ⟨_, b1Impl⟩, b2Impl, b3Impl⟩ := (isClosedIffTop.1 y).2 x u fun v => n (.inl v)
    let ⟨_, ⟨_, c1⟩, c2, c3Impl⟩ := (isClosedIffTop.1 z).2 x u fun v => n (.inr v)
    ⟨_, ⟨_, mulIdentity_68 b1Impl c1⟩, mul_ne_zero b2Impl c2, fun σ v => mul_eq_zero.2 (v.imp (b3Impl σ) (c3Impl σ))⟩⟩

variable (d : BaseRedAlgebraMapOnFunData 𝔥 a j w)
include d
theorem mulEqOne_60 (h : Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) W) : ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W := fun s u x v => by
  obtain ⟨T, t, rfl⟩ := h
  exact ⟨invMulCancelMulInvCancMem d s v.1, fun f b => (t b).elim fun k c => by rw [c.inv s u x v.1, v.2 f b, mul_zero]⟩
theorem isFormIdeal (n : Λ.Normal) (h : IsFormImpl 𝔥 a j w Λ k f) (γ : G) : IsFormImpl 𝔥 a j w Λ k (idealInProof a j k f γ) :=
  have b := submoduleCompletionIdeal d ⟨h.holo, h.matrixEqFinitePlace⟩ γ
  ⟨b.1, fun δ u τ t => by rw [idealEqCastGt d γ δ t, idealIdentity_35 d h (n.conj_mem δ u γ) t], b.2⟩
theorem idealSpanIdentity_5 (n : Λ.Normal) (h : Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) W) (γ : G) :
    Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) (a γ '' W) := by
  obtain ⟨h1, h2⟩ := isClosedIffTop.1 h
  refine isClosedIffTop.2 ⟨fun _ ⟨x, u, e⟩ => e ▸ invMulCancelMulInvCancMem d γ (h1 u), fun x u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, f3Impl⟩ := h2 _ (invMulCancelMulInvCancMem d γ⁻¹ u) fun v => z ⟨_, v, mulInvCancelSubgroupEq d γ u⟩
  refine ⟨_, ⟨k, isFormIdeal d n f1 γ⁻¹⟩, mt (idealEqZero_2 d _ u).1 f2, forall_mem_image.2 fun y v => ?_⟩
  rw [idealEqZero_2 d _ (invMulCancelMulInvCancMem d γ (h1 v)), isUnitNonsingInvDetIsUnit d γ (h1 v)]
  exact f3Impl y v
theorem impMvPolynomial (n : Λ.Normal) (singleMembership : Λ.FiniteIndex) (le : Λ ≤ Γ) (W : Set (Pt g)) :
    Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Γ) W ↔ Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) W ∧ inrBound a Γ W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun f u => (t.1 u).imp fun k c => ⟨c.holo, fun γ v => c.inv γ (le v), c.matrixEqFinitePlace⟩, t.2⟩,
    (inrBoundEqS d (isClosedIffTop.1 h).1).2 (mulEqOne_60 d h)⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := isClosedIffTop.1 h
  refine isClosedIffTop.2 ⟨h1, fun p u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, f3Impl⟩ := h2 p u z
  obtain ⟨F, ⟨b1Impl, b2Impl⟩, b3Impl⟩ := equivLeCard (𝒱 := {f | IsFormImpl 𝔥 a j w Λ k f ∧ ∀ x ∈ W, f x = 0}) ⟨f, f1, f3Impl⟩
    (fun f u f' v c => ⟨formEqSym u.1 (zero_add k ▸ mulIdentity_68 (fderivGt_3 c) v.1 :), fun x t => by simp [u.2 x t, v.2 x t]⟩)
    ((toFinite {c : G ⧸ Λ | c.out ∈ Γ}).image fun c => a c.out⁻¹ p) (forall_mem_image.2 fun c hc =>
      ⟨_, ⟨isFormIdeal d n f1 c.out, fun x t => (idealEqZero_2 d _ (h1 t)).2 (f3Impl _ ((inrBoundEqS d h1).1 e _ hc x t))⟩,
        fun v => f2 (mulInvCancelSubgroupEq d c.out u ▸ (idealEqZero_2 d _ (invMulCancelMulInvCancMem d _ u)).1 v)⟩)
  obtain ⟨F', c1, c2⟩ := (idealEqLog g 𝔥 G a j w d Λ F ⟨k, b1Impl⟩).2 singleMembership Γ
  refine ⟨F', c1, fun v => ?_, fun x t => (c2 x (h1 t)).2 ⟨1, one_mem _, (d.mul x (h1 t)).1.symm ▸ b2Impl x t⟩⟩
  obtain ⟨γ, v1, v2⟩ := (c2 p u).1 v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ⁻¹
  refine b3Impl _ ⟨(γ⁻¹ : G), show _ ∈ Γ from hs ▸ mul_mem (inv_mem v1) (le s.2), rfl⟩ ?_
  simp only [hs]
  rw [_root_.mul_inv_rev, inv_inv, endMulApply d _ _ u, b1Impl.inv _ (inv_mem s.2) _ (invMulCancelMulInvCancMem d γ u), v2, mul_zero]
theorem valuationIdentityNormal (Γ : Subgroup G) : HWCondition a Γ (existsSurjectiveMapRingHom 𝔥) := fun x u =>
  ⟨(d.mul x u).1, fun γ _ => ⟨invMulCancelMulInvCancMem d γ u, fun δ _ => endMulApply d δ γ u⟩⟩
theorem valuationIdentity_6 (n : Λ.Normal) (singleMembership : Λ.FiniteIndex) : UniformlyEncardCondition a Λ (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) (formsImpl 𝔥 a j w ⊤) :=
  ⟨valuationIdentityNormal d ⊤, singleMembership, emptyIffIsAlgebraic, closedForms, fun _ h => idealSpanIdentity_5 d n h, fun _ h => mulEqOne_60 d h, impMvPolynomial d n singleMembership le_top⟩
theorem inrBoundBound_2 (le : Λ ≤ Γ) (h : W ⊆ existsSurjectiveMapRingHom 𝔥) : inrBound a Γ (inrBound a Λ W) = inrBound a Γ W :=
  Subset.antisymm (fun _ ⟨γ, v, _, ⟨δ, t, τ, u, e⟩, e'⟩ => ⟨γ * δ, mul_mem v (le t), τ, u, by
    rw [endMulApply d _ _ (h u), ← e, e']⟩) fun _ ⟨γ, v, τ, u, e⟩ => ⟨γ, v, τ, ⟨1, Λ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩
theorem isSymmPowBound (le : Λ ≤ Γ) (S' : Set (Pt g)) : ArithmeticActionCondition 𝔥 a Γ S' ↔ ∃ S, ArithmeticActionCondition 𝔥 a Λ S ∧ S' = inrBound a Γ S :=
  ⟨fun ⟨𝔨, k1Impl, k2Impl, e⟩ => ⟨_, ⟨𝔨, k1Impl, k2Impl, rfl⟩, e.trans (inrBoundBound_2 d le (Top.generalPositionDominates k1Impl)).symm⟩,
    fun ⟨_, ⟨𝔨, k1Impl, k2Impl, e⟩, e'⟩ => ⟨𝔨, k1Impl, k2Impl, by rw [e', e, inrBoundBound_2 d le (Top.generalPositionDominates k1Impl)]⟩⟩
theorem domTop (dom : IsAlgClosedDenCondition) (n : Λ.Normal) (h : ArithmeticActionCondition 𝔥 a Λ W) (γ : G) : ArithmeticActionCondition 𝔥 a Λ (a γ '' W) := by
  obtain ⟨𝔨, k1Impl, k2Impl, rfl⟩ := h
  obtain ⟨lieComap, b1Impl, b2Impl⟩ := dom g 𝔥 G a j w d γ 𝔨 k1Impl
  have m := Top.generalPositionDominates k1Impl
  refine ⟨lieComap, b1Impl, b2Impl ▸ k2Impl.image _, b2Impl ▸ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
    exact ⟨_, n.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← endMulApply d _ _ (m u), ← endMulApply d _ _ (m u), inv_mul_cancel_right]⟩
  · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, n.conj_mem' s s1 γ, x, u, rfl⟩, by
      rw [← endMulApply d _ _ (m u), ← endMulApply d _ _ (m u), mul_assoc γ⁻¹, mul_inv_cancel_left]⟩

end SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
