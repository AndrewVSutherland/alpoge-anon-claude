import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.RationalPeriodLattices.FactorialIdentity
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ExistsLinearMap

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

open private WittVectorMvPolynomialCondition.valueEqZero_484 from P.EffectiveAbelianVarieties.RationalPeriodLattices.ExistsLinearMap

namespace EvenLatticeConditionCondition

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ)

noncomputable def addSubgroupInProof_72 (a : V (Fin g)) : AddSubgroup (V (Fin g)) := AddSubgroup.zmultiples a ⊔ X.addSubgroupInProof_3

noncomputable def addSubgroupInProof_38 (r : ℕ) (a : V (Fin g)) : AddSubgroup (V (Fin g)) :=
  addSubgroupInProof_34 (S := {F | ActionCondition X.Ω X.lattice (r ^ 2) F}) (fun _ h => h.differentiableIdNegGt) (addSubgroupInProof_72 X a)

variable {X}

theorem periodInProof (ad : RealConditionCondition_5) {σ : Γ} {u u' v v' : V (Fin g)} (hu : X.ArithmeticAbelianHeightsCondition_4 σ u u') (hvImpl : X.ArithmeticAbelianHeightsCondition_4 σ v v') :
    X.ArithmeticAbelianHeightsCondition_4 σ (u + v) (u' + v') := by
  have h₀ := ad _ _ _ X σ _ _ _ _ hvImpl hvImpl
  have h₁ := ad _ _ _ X σ _ _ _ _ h₀ hvImpl
  simpa using ad _ _ _ X σ _ _ _ _ hu h₁

theorem addSubgroupCarrier (un : AddSubgroupActionCondition) (ad : RealConditionCondition_5) {a : V (Fin g)} (fa : X.ArithmeticAbelianHeightsCondition_2 a) (σ : Γ) {m : V (Fin g)}
    (hm : m ∈ addSubgroupInProof_72 X a) : X.ArithmeticAbelianHeightsCondition_4 σ m m := by
  have h₀ : X.ArithmeticAbelianHeightsCondition_4 σ 0 0 := by simpa using ad _ _ _ X σ _ _ _ _ (fa σ) (fa σ)
  let T : AddSubgroup (V (Fin g)) :=
    { carrier := {u | X.ArithmeticAbelianHeightsCondition_4 σ u u}
      zero_mem' := h₀
      add_mem' := fun hu hvImpl => periodInProof ad hu hvImpl
      neg_mem' := fun hu => by simpa using ad _ _ _ X σ _ _ _ _ h₀ hu }
  have period {x} (hx : x ∈ X.addSubgroupInProof_3) : x ∈ T :=
    ((un _ _ _ X σ).1 0 0 x x h₀ (by simpa using hx)).2 (by simpa using hx)
  exact (sup_le (AddSubgroup.zmultiples_le.2 (fa σ)) fun _ => period) hm

theorem addSubgroupMembership_41 (ex : RealConditionCondition) (un : AddSubgroupActionCondition) (ad : RealConditionCondition_5) {a : V (Fin g)} (fa : X.ArithmeticAbelianHeightsCondition_2 a)
    (r₀ : r ≠ 0) (hr : Even r) {σ : Γ} {y y' : V (Fin g)} (hy : y ∈ addSubgroupInProof_38 X r a) (h : X.ArithmeticAbelianHeightsCondition_4 σ y y') :
    y' ∈ addSubgroupInProof_38 X r a := by
  intro F hF x hz
  obtain ⟨G, hG, c⟩ := X.existsLatticeAction σ⁻¹ r₀ hr hF
  obtain ⟨x', hx⟩ := ex _ _ _ X σ⁻¹ x
  have zero_iff {u u' : V (Fin g)} (h : X.ArithmeticAbelianHeightsCondition_4 σ⁻¹ u u') : F u = 0 ↔ G u' = 0 := by
    obtain ⟨κ, infinitePlaceInProof, hκ⟩ := h r r₀ hr
    rw [← (σ⁻¹ : Γ).1.map_eq_zero_iff, hκ F G hF hG c, mul_eq_zero, or_iff_right infinitePlaceInProof]
  refine (zero_iff (periodInProof ad hx ((un _ _ _ X σ).2.2 y y' h))).2 (hy G hG x' fun m hm => ?_)
  exact (zero_iff (periodInProof ad hx (addSubgroupCarrier un ad fa σ⁻¹ hm))).1 (hz m hm)

theorem valueEqZero_134 {F : V (Fin g) → ℂ} (r₀ : r ≠ 0) (hF : ActionCondition X.Ω X.lattice (r ^ 2) F) {a : V (Fin g)}
    (z : ∀ j : ℕ, F (j • a) = 0) {m : V (Fin g)} (hm : m ∈ addSubgroupInProof_72 X a) : F m = 0 := by
  have h₂ : WittVectorMvPolynomialCondition (2 * k) X.Ω (r ^ 2) F := ⟨hF.1, fun l => by
    have e : ((2 * k : ℕ) : ℝ) • weierstrassPIdentity l = (k : ℝ) • weierstrassPIdentity ((2 : ℤ) • l) := by
      rw [symEq, smul_smul]
      push_cast
      ring_nf
    rw [e]
    exact (X.formInProof hF).period _⟩
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hm
  have instMaxInProof_2 := WittVectorMvPolynomialCondition.valueEqZero_484 X.pNeEval (even_two_mul k) (mul_ne_zero two_ne_zero X.ne_zero) h₂
    (pow_ne_zero 2 r₀) z n
  have t := congrFun (hF.2 b hb) (n • a)
  rw [instMaxInProof_2, algebraicIndependentEqZero] at t
  exact (mul_eq_zero.1 t).resolve_left (valueNeZero _)

end EvenLatticeConditionCondition

theorem latticeUnfoldMap : RealConditionCondition → AddSubgroupActionCondition → RealConditionCondition_5 → EvenLatticeConditionCondition := by
  intro ex un ad g k Γ X r t a ht r₀ hr fa oneLtValuation
  obtain ⟨F₀, hF₀, z₀, hActionConditionLattice⟩ : ∃ F, ActionCondition X.Ω X.lattice (r ^ 2) F ∧ (∀ j : ℕ, F (j • a) = 0) ∧ F ≠ 0 := by
    simpa [LatticeCondition_4] using oneLtValuation
  unfold factorialInProof_11
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H₀ := EvenLatticeConditionCondition.addSubgroupInProof_38 X r a
  let H := H₀.comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (b) : (2 * r : ℝ) • b ∈ H ↔ b ∈ H₀ := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • b ∈ H₀ ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := castNeZeroClosed g (2 * (r * k)) X.Ω H
    {G | WittVectorMvPolynomialCondition _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.pNeEval
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.formInProof hF).evalIff r₀).pderivEqAeval X.pNeEval (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun b hb => mul_eq_zero_of_left (hb F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show denseInProof g (2 * (r * k)) ^ 2 ≤
      denseInProof t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold denseInProof
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (denseInProof t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (denseInProof t _ ^ 2).factorial = c at hd c₀ ⊢
  have hAddSubgroupIdentity_5 {b} (hb : b ∈ EvenLatticeConditionCondition.addSubgroupInProof_72 X a) : b ∈ H₀ := fun _ _ _ z => z b hb
  have period {b} (hb : b ∈ X.lattice) : existsEncArr b ∈ H₀ := hAddSubgroupIdentity_5 (AddSubgroup.mem_sup_right ⟨b, hb, rfl⟩)
  replace index {y} (hy : y ∈ H₀) : ∃ l, (c : ℝ) • (y - e y) = (k : ℝ) • weierstrassPIdentity l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 hy)
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, symEq, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := valueEqZero_117 (e := e) fun l => by
    obtain ⟨b, hb⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent b (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, hb⟩)))
    rw [show existsEncArr (k • b) = k • existsEncArr b from map_nsmul toFunMapAdd k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [addIdentity_8, symEq, symEq, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  have hLatticeEqBy_9 {b : ZmultiplesCarrier (Fin g)} (hb : existsEncArr b ∈ H₀) : c • b - p (c • b) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index hb
    obtain ⟨b', hb'⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
    convert X.exponent b' (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, hb'⟩) using 1
    refine PadicAlgClRingAutTheory.injectiveInProof_20 ?_
    rw [← hp, ← hb', Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul toFunMapAdd c _).trans (((congrArg _ (map_sub toFunMapAdd _ _)).trans hl).trans
      (map_nsmul toFunMapAdd k b').symm)
  have range' (x) : e x ∈ H₀ := (mem _).1 (by rw [← map_smul]; exact range _)
  have hRangeIdentity_51 (b) : existsEncArr (p b) ∈ H₀ := by rw [hp]; exact range' _
  have intermediateFieldAlgebraicNumbers {b b' : ZmultiplesCarrier (Fin g)} (σ : Γ) (hb : existsEncArr b ∈ H₀) (h : X.action σ b = b') : existsEncArr b' ∈ H₀ :=
    EvenLatticeConditionCondition.addSubgroupMembership_41 ex un ad fa r₀ hr hb ((un _ _ _ X σ).2.1 b b' h)
  have symIdentity_9 (b b' : ZmultiplesCarrier (Fin g)) : sym (existsEncArr b) (existsEncArr b') = subIsSymm b b' := by simp [sym, subIsSymm, existsEncArr, dotProduct]
  refine ⟨p, e, ⟨he.linear.imp fun A hA b => by rw [hp, hA], fun b b' => ?_, fun b => PadicAlgClRingAutTheory.injectiveInProof_20 ?_, ?_,
    fun l hl => ?_, fun σ b => ?_⟩, hp, c • a, ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← symIdentity_9, ← symIdentity_9, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine hActionConditionLattice (fEqZero X.pNeEval hF₀.1 fun b => ?_)
    simpa using hRangeIdentity_51 b F₀ hF₀ 0 fun m hm => by simpa using EvenLatticeConditionCondition.valueEqZero_134 r₀ hF₀ z₀ hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (hLatticeEqBy_9 (period hl))
  · obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • b)))
    refine ⟨c • b₀, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (hLatticeEqBy_9 (intermediateFieldAlgebraicNumbers σ (hRangeIdentity_51 _) hb₀.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb₀, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨l, hl⟩ := index (hAddSubgroupIdentity_5 (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a)))
    obtain ⟨b, hb⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
    refine SubgroupRingAutMatrixActionData.latticeIff.2 ⟨k • b, X.exponent b (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, hb⟩), ?_⟩
    rw [show existsEncArr (k • b) = k • existsEncArr b from map_nsmul toFunMapAdd k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← hl, map_nsmul,
      smul_sub, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end ExplicitAbelianVarieties.ThetaHeights
