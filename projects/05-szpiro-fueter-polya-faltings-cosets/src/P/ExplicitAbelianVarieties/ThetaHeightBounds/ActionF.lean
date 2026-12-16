import P.ExplicitAbelianVarieties.ThetaHeightBounds.ActionVector

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (ExplicitBoundsCarrier (Fin g))}
    {F F' F'' G G' : FinInProof (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ τ : Γ} {a a' t t' : ExplicitBoundsCarrier (Fin g)}

def ActionCondition_4 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (ExplicitBoundsCarrier (Fin g))) (q : ℕ)
    (F : FinInProof (Fin g) → ℂ) : Prop :=
  DifferentiableExpCondition Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L,
    expDifferentiable q (explicitBounds_6 (N • l)) F = F

theorem ActionCondition.oneNeZeroOneSmul_2 (h : ActionCondition Ω L q F) : ActionCondition_4 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem ActionCondition_4.smul (h : ActionCondition_4 Ω L q F) (c : ℂ) : ActionCondition_4 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem ActionCondition_4.add (h : ActionCondition_4 Ω L q F) (h' : ActionCondition_4 Ω L q G) :
    ActionCondition_4 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [expDifferentiable, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem ActionCondition_4.evalIff (h : ActionCondition_4 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : ActionCondition_4 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ powGt_3 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, expDifferentiableIdentity_5, mul_smul, actionEq, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← actionEq, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (ExplicitBoundsCarrier (Fin g) ⧸ L)}

theorem ActionCondition_2.both (c : ActionCondition_2 s u F F') (c' : ActionCondition_2 s u G G')
    (a : ExplicitBoundsCarrier (Fin g)) :
    ∃ n ≠ 0, ∀ a', MatrixAlgCondition u n a a' → s (F (explicitBounds_6 a)) = F' (explicitBounds_6 a') ∧
      s (G (explicitBounds_6 a)) = G' (explicitBounds_6 a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h =>
    ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem ActionCondition_2.add (c : ActionCondition_2 s u F F') (c' : ActionCondition_2 s u G G') :
    ActionCondition_2 s u (F + G) (F' + G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem ActionCondition_2.smul (c : ActionCondition_2 s u F F') (z : ℂ) :
    ActionCondition_2 s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem ActionCondition_2.evalIff (h : ActionCondition_2 s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    ActionCondition_2 s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [actionEq, actionEq_2, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.smulSmulMulInv.valuationLeSize c)

end

namespace SubgroupRingAutMatrixActionData

theorem actionInProof_6 (c : ActionCondition_2 σ.1 (X.action σ) F F') (c' : ActionCondition_2 σ.1
    (X.action σ) G G') :
    ActionCondition_2 σ.1 (X.action σ) (F * G) (F' * G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem addEqExp_19 (hN : ∀ l ∈ X.lattice,
    expDifferentiable q (explicitBounds_6 (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) :
      expDifferentiable q (explicitBounds_6 (t + (2 * n * N) • l)) F = expDifferentiable q
      (explicitBounds_6 t) F ∧
      expInProof_3 ((q : ℝ) * explicitBounds (explicitBounds_6 t) (explicitBounds_6 ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := zIdentity_9 ht hl
  have e : explicitBounds (explicitBounds_6 t) (explicitBounds_6 ((2 * n * N) • l)) = 2 * N * z := by
    rw [mulIdentity_53] at hz
    rw [dotProductEq_5, mulIdentity_57]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (expIdentity_9 (q * N * z) (by rw [e]; push_cast; ring)).trans expEqOne⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), expIdentity_14, smul_smul,
    mul_comm N, dotProductCommEq, e]
  rw [expIdentity_9 (t := 0) (-(q * N * z)) (by push_cast; ring), expEqOne, one_smul, addIdentity_32]

theorem latticeInProof_6 (h : ActionCondition_4 X.Ω X.lattice q F) (t : ExplicitBoundsCarrier (Fin g)) :
    ActionCondition_4 X.Ω X.lattice q (expDifferentiable q (explicitBounds_6 t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.nNeAddSubgroup t
  refine ⟨h.1.expDifferentiable X.pNeEval _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [expIdentity_14, (SubgroupRingAutMatrixActionData.addEqExp_19 e ht hl).2, one_smul,
    add_comm, ← addIdentity_32, (SubgroupRingAutMatrixActionData.addEqExp_19 e ht hl).1]

private theorem mulNeZeroMonoEq (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    expDifferentiable q (explicitBounds_6 (N • l)) F' = F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : MatrixAlgCondition (X.action σ) (2 * n * N) a a') :
      σ.1 (F (explicitBounds_6 a)) = F' (explicitBounds_6 a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := relativeInequalityAtGtInl (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.aEqAdd (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [expDifferentiable, explicitBounds, expEqOne] using congrFun
    (SubgroupRingAutMatrixActionData.addEqExp_19 hN (h.lMembership n₁ ha) hl).1 0

theorem oneNeZeroOneSmulEq (h' : ActionCondition X.Ω X.lattice q F') (c : ActionCondition_2 σ.1
    (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : MatrixAlgCondition (X.action σ) (2 * n) a a') :
      σ.1 (F (explicitBounds_6 a)) = F' (explicitBounds_6 a') :=
  mulNeZeroMonoEq one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem actionInProof_9 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    expDifferentiable q (explicitBounds_6 (N • l)) F' = F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : MatrixAlgCondition (X.action σ) (2 * n * N) t t') :
      ActionCondition_2 σ.1 (X.action σ) (expDifferentiable q (explicitBounds_6 t) F)
      (expDifferentiable q (explicitBounds_6 t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.nNeAddSubgroup a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := relativeInequalityAtGtInl (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.aEqAdd (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := lMembership_2 ha (dvd_mul_left m n)
  have ht' := lMembership_2 ht (dvd_mul_right n m)
  have p := pairingMonoEq (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).valuationLeSize q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (SubgroupRingAutMatrixActionData.addEqExp_19 hN (h.lMembership n₁ ht) hl).1, ← e, expDifferentiable,
    expDifferentiable, map_mul, ← addIdentity_32, ← addIdentity_32,
    mulNeZeroMonoEq N₀ hN c (mul_ne_zero n₀ m₀) (by
      rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [dotProductEq_5, mulIdentity_53, -nsmul_eq_mul] using Or.inl p

theorem actionInProof_4 (h' : ActionCondition X.Ω X.lattice q F') (c : ActionCondition_2 σ.1
    (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : MatrixAlgCondition (X.action σ) (2 * n) t t') :
    ActionCondition_2 σ.1 (X.action σ) (expDifferentiable q (explicitBounds_6 t) F)
      (expDifferentiable q (explicitBounds_6 t') F') :=
  actionInProof_9 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem fIdentity_25 (h' : ActionCondition_4 X.Ω X.lattice q F')
    (h'' : ActionCondition_4 X.Ω X.lattice q F'')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (c' : ActionCondition_2 σ.1 (X.action σ) F F'') :
      F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine fEqZero X.pNeEval (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.nNeAddSubgroup a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := latticeMembership (X := X) σ n₁ a'
  simp [← mulNeZeroMonoEq N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← mulNeZeroMonoEq M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem fIdentity_6 (h' : ActionCondition X.Ω X.lattice q F')
    (h'' : ActionCondition X.Ω X.lattice q F'')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (c' : ActionCondition_2 σ.1 (X.action σ) F F'') :
      F' = F'' :=
  fIdentity_25 h'.oneNeZeroOneSmul_2 h''.oneNeZeroOneSmul_2 c c'

theorem latticeInProof_8 (h : ActionCondition X.Ω X.lattice q F)
    (h' : ActionCondition_4 X.Ω X.lattice q F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') : ActionCondition X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := latticeMembership (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := actionInProof_9 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact fIdentity_25 (latticeInProof_6 h' l') h' c' c

theorem actionInProof_7 (h : ActionCondition X.Ω X.lattice q F) :
    ActionCondition_2 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.nNeAddSubgroup a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := MatrixAlgCondition.aEqAdd (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [expDifferentiable, explicitBounds, expEqOne] using congrFun
    (SubgroupRingAutMatrixActionData.addEqExp_19 (N := 1) (by
      simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem actionF (h' : ActionCondition X.Ω X.lattice q F')
    (h'' : ActionCondition X.Ω X.lattice q F'')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (c' : ActionCondition_2 τ.1 (X.action τ) F' F'') :
    ActionCondition_2 (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.nNeAddSubgroup a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := relativeInequalityAtGtInl (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← oneNeZeroOneSmulEq h'' c' n₀ (h.lMembership n₁ ha) (e.aInProof h), ← oneNeZeroOneSmulEq h' c n₀ ha h]
  rfl

end SubgroupRingAutMatrixActionData

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g k q r : ℕ} {F : FinInProof (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)}
    {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ}

namespace SubgroupRingAutMatrixActionData

variable (X σ q) in
def submoduleInProof_263 : Submodule ℂ (FinInProof (Fin g) → ℂ) where
  carrier := {F | ∃ F', ActionCondition_4 X.Ω X.lattice q F' ∧ ActionCondition_2 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, ActionCondition.oneNeZeroOneSmul_2 (submoduleInProof_79 _ _ _).zero_mem, fun _ =>
    ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem submoduleMembership_115 (h : F ∈ X.submoduleInProof_263 q σ) (t : ExplicitBoundsCarrier (Fin g)) :
    expDifferentiable q (explicitBounds_6 t) F ∈ X.submoduleInProof_263 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.nNeAddSubgroup t
  obtain ⟨t', m⟩ := relativeInequalityAtGtInl (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, latticeInProof_6 h t', actionInProof_9 N₀ e c n₀ ht m⟩

private theorem submoduleMembership_87 {s : ℕ} (h : F ∈ X.submoduleInProof_263 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.submoduleInProof_263 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.evalIff r s₀ (by push_cast; field_simp), c.evalIff r s₀⟩

theorem submoduleMembership_92 (σ : Γ) (r : ℕ) (t : ExplicitBoundsCarrier (Fin g)) :
    isOfFinOrderEqValuationIdentity X.Ω r t ∈ X.submoduleInProof_263 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := submoduleMembership_87 ⟨F', h'.oneNeZeroOneSmul_2, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ :=
    powEqSum (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ powGt_3 h.1 _, fun l hl => by
      rw [e, expDifferentiableIdentity_5, ← actionEq, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : isOfFinOrderEqValuationIdentity X.Ω (2 * s) (explicitBounds_9 b) ∈ X.submoduleInProof_263 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0),
        Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (SubgroupRingAutMatrixActionData.submoduleMembership_115 m _)
  have m₂ := SubgroupRingAutMatrixActionData.submoduleMembership_115 m₁
    (((2 * s : ℕ) : ℚ)⁻¹ • (t - explicitBounds_9 b))
  rw [expDifferentiableEqExp_2, Submodule.smul_mem_iff _ (expNeZero _), aIdentity_9 s₁,
    sub_add_cancel] at m₂
  convert submoduleMembership_87 m₂ s₁ r using 2 with x
  rw [isOfFinOrderEqValuationIdentity, isOfFinOrderEqValuationIdentity, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem existsLatticeAction (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice
    (r ^ 2) F) :
    ∃ F', ActionCondition X.Ω X.lattice (r ^ 2) F' ∧ ActionCondition_2 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := powEqSum r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.submoduleInProof_263 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (submoduleMembership_92 σ r _)
  exact ⟨F', latticeInProof_8 h h' c, c⟩

variable (X) in
theorem actionIdentity (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (submoduleInProof_79 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, ActionCondition_2 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F,
        ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : submoduleInProof_79 X.Ω X.lattice (r ^ 2)) : ∃ F' : submoduleInProof_79 X.Ω X.lattice (r ^ 2),
      ActionCondition_2 σ.1 (X.action σ) F.1 F'.1 :=
        (existsLatticeAction σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : submoduleInProof_79 X.Ω X.lattice (r ^ 2)) (c : ActionCondition_2 σ.1
    (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (fIdentity_6 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (actionInProof_7 F.2)⟩, fun τ σ =>
      AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (actionF (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem dNeLattice (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) :
      ∃ d : ℂ, d ≠ 0 ∧ ∀ t, VectorCondition X.lattice r t →
      ActionCondition_2 σ.1 (X.action σ) (isOfFinOrderEqValuationIdentity X.Ω r t) (d • isOfFinOrderEqValuationIdentity X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := existsLatticeAction σ r₀ hr
    (latticeInProof (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [explicitBounds_7]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := actionInProof_4 (t' :=
    a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      aIdentity_9 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := fIdentity_15 X.pNeEval r₀ h.1 fun a ha => by
    have c' := move a (lMembership_2 (m := k * r) (by
      rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := submoduleIff_14.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
      simp [hl, zmultiplesCarrier, dotProduct]
    rw [expDifferentiableEqExp_4 X.pNeEval ha, show explicitBounds_7 0 (r • a) = 0 by
      simp [explicitBounds_7], mul_zero, add_zero, e, expEqPow] at c'
    rw [e, expEqPow]
    exact fIdentity_25 (latticeInProof_6 h.oneNeZeroOneSmul_2 a)
      (h.oneNeZeroOneSmul_2.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => valueNeZero_52 X.pNeEval r₀ 0 (fEqZero X.pNeEval
    (latticeInProof (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [explicitBounds_7]⟩).1 fun a =>
      ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := relativeInequalityAtGtInl (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ submoduleInProof_55 _ :=
      aMemSubmodule_2 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [dotProductCommEq_2, mulIdentity_53, Int.cast_neg, ← hz, mulIdentity_57, Nat.cast_mul,
        mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, aIdentity_9 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 ((r : ℚ)⁻¹ • t))
      (isOfFinOrderEqValuationIdentity X.Ω r 0) = isOfFinOrderEqValuationIdentity X.Ω r t := by
      rw [expDifferentiableEqExp_2, aIdentity_9 r₀, add_zero, show explicitBounds_7 0 t = 0 by
        simp [explicitBounds_7], Rat.cast_zero, expEqOne,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end SubgroupRingAutMatrixActionData

end ExplicitAbelianVarieties

end
