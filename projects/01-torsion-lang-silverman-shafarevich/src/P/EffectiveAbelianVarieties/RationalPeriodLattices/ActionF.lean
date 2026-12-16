import P.EffectiveAbelianVarieties.RationalPeriodLattices.VectorLattice

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (ZmultiplesCarrier (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ τ : Γ} {a a' t t' : ZmultiplesCarrier (Fin g)}

def ActionCondition_4 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (ZmultiplesCarrier (Fin g))) (q : ℕ) (F : V (Fin g) → ℂ) : Prop :=
  OpensDifferentiableAtToMulData Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L, algebraicIndependentEqZero q (existsEncArr (N • l)) F = F

theorem ActionCondition.oneNeZeroOneSmul_2 (h : ActionCondition Ω L q F) : ActionCondition_4 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem ActionCondition_4.smul (h : ActionCondition_4 Ω L q F) (c : ℂ) : ActionCondition_4 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem ActionCondition_4.add (h : ActionCondition_4 Ω L q F) (h' : ActionCondition_4 Ω L q G) : ActionCondition_4 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [algebraicIndependentEqZero, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem ActionCondition_4.evalIff (h : ActionCondition_4 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : ActionCondition_4 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ powGt_3 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, powIdentity_132, mul_smul, actionEq, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← actionEq, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ L)}

theorem ActionCondition_2.both (c : ActionCondition_2 s u F F') (c' : ActionCondition_2 s u G G') (a : ZmultiplesCarrier (Fin g)) :
    ∃ n ≠ 0, ∀ a', MatrixAlgCondition u n a a' → s (F (existsEncArr a)) = F' (existsEncArr a') ∧ s (G (existsEncArr a)) = G' (existsEncArr a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h => ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem ActionCondition_2.add (c : ActionCondition_2 s u F F') (c' : ActionCondition_2 s u G G') :
    ActionCondition_2 s u (F + G) (F' + G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem ActionCondition_2.smul (c : ActionCondition_2 s u F F') (z : ℂ) : ActionCondition_2 s u (z • F) (s z • F') :=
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

theorem actionInProof_6 (c : ActionCondition_2 σ.1 (X.action σ) F F') (c' : ActionCondition_2 σ.1 (X.action σ) G G') :
    ActionCondition_2 σ.1 (X.action σ) (F * G) (F' * G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem addEqSym_10 (hN : ∀ l ∈ X.lattice, algebraicIndependentEqZero q (existsEncArr (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) : algebraicIndependentEqZero q (existsEncArr (t + (2 * n * N) • l)) F = algebraicIndependentEqZero q (existsEncArr t) F ∧
      ex ((q : ℝ) * sym (existsEncArr t) (existsEncArr ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := zIdentity_9 ht hl
  have e : sym (existsEncArr t) (existsEncArr ((2 * n * N) • l)) = 2 * N * z := by
    rw [mulIdentity_53] at hz
    rw [symIdentity_9, mulIdentity_57]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (q * N * z) (by rw [e]; push_cast; ring)).trans SpanBoundArithmeticActionCondition.oneIdentity⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), symIdentity_6, smul_smul, mul_comm N, SpanBoundArithmeticActionCondition.symIdentity_4, e]
  rw [SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (-(q * N * z)) (by push_cast; ring), SpanBoundArithmeticActionCondition.oneIdentity, one_smul, addIdentity_32]

theorem latticeInProof_6 (h : ActionCondition_4 X.Ω X.lattice q F) (t : ZmultiplesCarrier (Fin g)) :
    ActionCondition_4 X.Ω X.lattice q (algebraicIndependentEqZero q (existsEncArr t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.nNeAddSubgroup t
  refine ⟨h.1.algebraicIndependentEqZero X.pNeEval _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [symIdentity_6, (addEqSym_10 e ht hl).2, one_smul, add_comm, ← addIdentity_32, (addEqSym_10 e ht hl).1]

theorem mulNeZeroMonoEq (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, algebraicIndependentEqZero q (existsEncArr (N • l)) F' = F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : MatrixAlgCondition (X.action σ) (2 * n * N) a a') : σ.1 (F (existsEncArr a)) = F' (existsEncArr a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := relativeInequalityAtGtInl (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.aEqAdd (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [algebraicIndependentEqZero, sym, SpanBoundArithmeticActionCondition.oneIdentity] using congrFun (addEqSym_10 hN (h.lMembership n₁ ha) hl).1 0

theorem oneNeZeroOneSmulEq (h' : ActionCondition X.Ω X.lattice q F') (c : ActionCondition_2 σ.1 (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : MatrixAlgCondition (X.action σ) (2 * n) a a') : σ.1 (F (existsEncArr a)) = F' (existsEncArr a') :=
  mulNeZeroMonoEq one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem actionInProof_9 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, algebraicIndependentEqZero q (existsEncArr (N • l)) F' = F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : MatrixAlgCondition (X.action σ) (2 * n * N) t t') : ActionCondition_2 σ.1 (X.action σ) (algebraicIndependentEqZero q (existsEncArr t) F) (algebraicIndependentEqZero q (existsEncArr t') F') := by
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
  rw [← (addEqSym_10 hN (h.lMembership n₁ ht) hl).1, ← e, algebraicIndependentEqZero, algebraicIndependentEqZero, map_mul, ← addIdentity_32, ← addIdentity_32,
    mulNeZeroMonoEq N₀ hN c (mul_ne_zero n₀ m₀) (by rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [symIdentity_9, mulIdentity_53, -nsmul_eq_mul] using Or.inl p

theorem actionInProof_4 (h' : ActionCondition X.Ω X.lattice q F') (c : ActionCondition_2 σ.1 (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : MatrixAlgCondition (X.action σ) (2 * n) t t') :
    ActionCondition_2 σ.1 (X.action σ) (algebraicIndependentEqZero q (existsEncArr t) F) (algebraicIndependentEqZero q (existsEncArr t') F') :=
  actionInProof_9 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem fIdentity_25 (h' : ActionCondition_4 X.Ω X.lattice q F') (h'' : ActionCondition_4 X.Ω X.lattice q F'')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (c' : ActionCondition_2 σ.1 (X.action σ) F F'') : F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine fEqZero X.pNeEval (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.nNeAddSubgroup a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := latticeMembership (X := X) σ n₁ a'
  simp [← mulNeZeroMonoEq N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← mulNeZeroMonoEq M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem fIdentity_6 (h' : ActionCondition X.Ω X.lattice q F') (h'' : ActionCondition X.Ω X.lattice q F'')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (c' : ActionCondition_2 σ.1 (X.action σ) F F'') : F' = F'' :=
  fIdentity_25 h'.oneNeZeroOneSmul_2 h''.oneNeZeroOneSmul_2 c c'

theorem latticeInProof_8 (h : ActionCondition X.Ω X.lattice q F) (h' : ActionCondition_4 X.Ω X.lattice q F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') : ActionCondition X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := latticeMembership (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := actionInProof_9 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact fIdentity_25 (latticeInProof_6 h' l') h' c' c

theorem actionInProof_7 (h : ActionCondition X.Ω X.lattice q F) : ActionCondition_2 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.nNeAddSubgroup a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := MatrixAlgCondition.aEqAdd (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [algebraicIndependentEqZero, sym, SpanBoundArithmeticActionCondition.oneIdentity] using congrFun (addEqSym_10 (N := 1) (by simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem actionF (h' : ActionCondition X.Ω X.lattice q F') (h'' : ActionCondition X.Ω X.lattice q F'')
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
