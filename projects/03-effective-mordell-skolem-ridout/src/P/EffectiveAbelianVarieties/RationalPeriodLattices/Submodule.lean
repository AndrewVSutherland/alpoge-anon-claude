import P.EffectiveAbelianVarieties.RationalPeriodLattices.ActionF

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g k q r : ℕ} {F : V (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ}

namespace SubgroupRingAutMatrixActionData

variable (X σ q) in
def submoduleInProof_263 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ∃ F', ActionCondition_4 X.Ω X.lattice q F' ∧ ActionCondition_2 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, ActionCondition.oneNeZeroOneSmul_2 (submoduleInProof_79 _ _ _).zero_mem, fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem submoduleMembership_116 (h : F ∈ X.submoduleInProof_263 q σ) (t : ZmultiplesCarrier (Fin g)) : algebraicIndependentEqZero q (existsEncArr t) F ∈ X.submoduleInProof_263 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.nNeAddSubgroup t
  obtain ⟨t', m⟩ := relativeInequalityAtGtInl (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, latticeInProof_6 h t', actionInProof_9 N₀ e c n₀ ht m⟩

theorem submoduleMembership_87 {s : ℕ} (h : F ∈ X.submoduleInProof_263 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.submoduleInProof_263 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.evalIff r s₀ (by push_cast; field_simp), c.evalIff r s₀⟩

theorem submoduleMembership_92 (σ : Γ) (r : ℕ) (t : ZmultiplesCarrier (Fin g)) : isOfFinOrderEqValuationIdentity X.Ω r t ∈ X.submoduleInProof_263 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := submoduleMembership_87 ⟨F', h'.oneNeZeroOneSmul_2, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ := powEqSum (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ powGt_3 h.1 _, fun l hl => by rw [e, powIdentity_132, ← actionEq, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : isOfFinOrderEqValuationIdentity X.Ω (2 * s) (natDegreeEqEval b) ∈ X.submoduleInProof_263 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0), Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (submoduleMembership_116 m _)
  have m₂ := submoduleMembership_116 m₁ (((2 * s : ℕ) : ℚ)⁻¹ • (t - natDegreeEqEval b))
  rw [powEqAdd_8, Submodule.smul_mem_iff _ (SpanBoundArithmeticActionCondition.valueNeZero _), aIdentity_9 s₁, sub_add_cancel] at m₂
  convert submoduleMembership_87 m₂ s₁ r using 2 with x
  rw [isOfFinOrderEqValuationIdentity, isOfFinOrderEqValuationIdentity, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem existsLatticeAction (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice (r ^ 2) F) :
    ∃ F', ActionCondition X.Ω X.lattice (r ^ 2) F' ∧ ActionCondition_2 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := powEqSum r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.submoduleInProof_263 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (submoduleMembership_92 σ r _)
  exact ⟨F', latticeInProof_8 h h' c, c⟩

variable (X) in
theorem actionIdentity (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (submoduleInProof_79 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, ActionCondition_2 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : submoduleInProof_79 X.Ω X.lattice (r ^ 2)) : ∃ F' : submoduleInProof_79 X.Ω X.lattice (r ^ 2),
      ActionCondition_2 σ.1 (X.action σ) F.1 F'.1 := (existsLatticeAction σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : submoduleInProof_79 X.Ω X.lattice (r ^ 2)) (c : ActionCondition_2 σ.1 (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (fIdentity_6 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (actionInProof_7 F.2)⟩, fun τ σ => AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (actionF (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem dNeLattice (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, VectorCondition X.lattice r t →
      ActionCondition_2 σ.1 (X.action σ) (isOfFinOrderEqValuationIdentity X.Ω r t) (d • isOfFinOrderEqValuationIdentity X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := existsLatticeAction σ r₀ hr
    (latticeInProof (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [subIsSymm]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := actionInProof_4 (t' := a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      aIdentity_9 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := fIdentity_15 X.pNeEval r₀ h.1 fun a ha => by
    have c' := move a (lMembership_2 (m := k * r) (by rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := submoduleIff_14.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [hl, zmultiplesCarrier, dotProduct]
    rw [powEqAdd_7 X.pNeEval ha, show subIsSymm 0 (r • a) = 0 by simp [subIsSymm], mul_zero, add_zero, e, SpanBoundArithmeticActionCondition.mulEqPow] at c'
    rw [e, SpanBoundArithmeticActionCondition.mulEqPow]
    exact fIdentity_25 (latticeInProof_6 h.oneNeZeroOneSmul_2 a) (h.oneNeZeroOneSmul_2.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => valueNeZero_52 X.pNeEval r₀ 0 (fEqZero X.pNeEval
    (latticeInProof (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [subIsSymm]⟩).1 fun a => ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := relativeInequalityAtGtInl (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ submoduleInProof_19 _ := aMemSubmodule_2 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [dotProductCommEq_2, mulIdentity_53, Int.cast_neg, ← hz, mulIdentity_57, Nat.cast_mul, mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, aIdentity_9 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : algebraicIndependentEqZero (r ^ 2 : ℕ) (existsEncArr ((r : ℚ)⁻¹ • t)) (isOfFinOrderEqValuationIdentity X.Ω r 0) = isOfFinOrderEqValuationIdentity X.Ω r t := by
      rw [powEqAdd_8, aIdentity_9 r₀, add_zero, show subIsSymm 0 t = 0 by simp [subIsSymm], Rat.cast_zero, SpanBoundArithmeticActionCondition.oneIdentity,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end SubgroupRingAutMatrixActionData

end ExplicitAbelianVarieties
