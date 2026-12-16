import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.ComplexTori.AddSubgroupIntermediateField

namespace subgroupInProof_3.J

open Matrix AlgebraicNumberSetting ComplexTori ComplexTori.T ChartsAndUniformization ThetaCharacteristics.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : snocLast}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem mNeAddSubgroup_2 {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ addSubgroupInProof g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem existsAddSubgroupSym (s : subringMvPolynomial Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), subringMvPolynomial Ω' ∧
    OpensDifferentiableAtToMulData Ω' 1 F ∧ (∀ l ∈ addSubgroupInProof g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, AddSubgroupIntermediateField_3 Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := existsAddSubgroupAddSubgroup s σ
  obtain ⟨a, a1, a2⟩ := denseIsRat.exists_mem_open (isOpen_ne_fun s.differentiableAtGtTop.continuousInProof
    (continuous_const (y := 0))) (Function.ne_iff.1 s.intermediateFieldNeZero_2)
  obtain ⟨m, m0, hm⟩ := mNeAddSubgroup_2 a1
  have finsuppAntidiagIffDegree : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ addSubgroupInProof g → (k * n) • a ∈ addSubgroupInProof g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, primrecGtUnpair⟩, wittVector⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (primrecGtUnpair a (by rw [mul_comm]; exact finsuppAntidiagIffDegree _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, gLePow⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (xIdentity_66 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (gLePow c (finsuppAntidiagIffDegree n hm)) (wittVector c hm))
  have e1 := (v3 ((4 * m) • c) (finsuppAntidiagIffDegree n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := symEqK (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, SpanBoundArithmeticActionCondition.symIdentity] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, SpanBoundArithmeticActionCondition.symIdentity_3, hi]
      push_cast
      ring), SpanBoundArithmeticActionCondition.oneIdentity, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have modelInProof_6 : ∀ {a}, n • a ∈ addSubgroupInProof g → (n * (m * (4 * m))) • a ∈ addSubgroupInProof g := fun e => by
    rw [mul_comm]
    exact finsuppAntidiagIffDegree _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (modelInProof_6 ha)).1, fun b hb =>
    (v3 a (modelInProof_6 ha)).2 b (modelInProof_6 hb)⟩⟩
  obtain ⟨l, b1Impl, y, b2Impl, e⟩ := v2 x hx
  exact ⟨l, b1Impl, _, nsmul_mem b2Impl (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem mulIdentity_1098 (s : subringMvPolynomial Ω) (p : ∀ l ∈ addSubgroupInProof g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : AddSubgroupIntermediateField_3 Ω σ F n U) {b} (hb : b ∈ addSubgroupInProof g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ addSubgroupInProof g → algebraicIndependentEqZero 1 b F x = ε * F x := by
  obtain ⟨u1, primrecGtUnpair, wittVector⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := primrecGtUnpair b hb
  obtain ⟨k, rfl⟩ := ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, a4Impl, e⟩ := primrecGtUnpair _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (xIdentity_66 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.intermediateFieldIdentity_2 k) a)
  rw [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (wittVector a a3).1,
    (wittVector _ (nsmul_mem a1 n)).2 a a3, (wittVector _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have prodEqMul := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (weierstrassPIdentity k) = β, U a = y, n • l₂ = l₃ at c1 m prodEqMul ⊢
  obtain ⟨i, hi⟩ := symEqK m a4Impl
  obtain ⟨j, hj⟩ := symEqK m prodEqMul
  obtain ⟨o, ho⟩ := symEqK prodEqMul a4Impl
  rw [algebraicIndependentEqZero, add_add_add_comm, ← smul_add, p _ (add_mem a4Impl prodEqMul), p _ a4Impl, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul]
  congr 1
  refine SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, SpanBoundArithmeticActionCondition.symIdentity_8, SpanBoundArithmeticActionCondition.symIdentity_7, SpanBoundArithmeticActionCondition.symIdentity,
    SpanBoundArithmeticActionCondition.symIdentity_3, hi, hj, ho, SpanBoundArithmeticActionCondition.symIdentity_4 (a := l₃) (b := y)]
  push_cast
  ring

theorem existsIntermediateField_2 (h : subringMvPolynomial Ω) (σ : RingAut ℂ) : ∃ Ω' F, subringMvPolynomial Ω' ∧ mvPowerSeries_2 Ω' (submoduleInProof_19 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g), (∀ l ∈ submoduleInProof_19 _, U l ∈ submoduleInProof_19 _) ∧ ∀ a, N • a ∈ submoduleInProof_19 _ →
      σ (intermediateFieldInProof Ω (existsEncArr a)) = F (existsEncArr (U a)) ∧
        ∀ b, N • b ∈ submoduleInProof_19 _ → σ (ex (subIsSymm a b : ℚ)) = ex (subIsSymm (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, x2Impl⟩, k⟩ := existsAddSubgroupSym h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := mNeAddSubgroup_2 x1
    refine ⟨algebraicIndependentEqZero 1 (existsEncArr b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := mulIdentity_1098 h p m0 hU (addSubgroupIffSubmodule.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ x2Impl]
    · refine Continuous.ext_on denseIsRat (h1.algebraicIndependentEqZero s _).continuousInProof (h1.smul _).continuousInProof
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := mNeAddSubgroup_2 hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := mulIdentity_1098 h p (by positivity) hU (addSubgroupIffSubmodule.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ x2Impl]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, primrecGtUnpair⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := submoduleMembership_37 u1
    have e : ∀ a b : ZmultiplesCarrier (Fin g), ((subIsSymm a b : ℚ) : ℂ) = (sym (existsEncArr a) (existsEncArr b) : ℝ) := fun a b => by
      simp [sym, subIsSymm, existsEncArr, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (primrecGtUnpair _ (addSubgroupIffSubmodule_2.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (primrecGtUnpair _ (addSubgroupIffSubmodule_2.2 ha)).2 _ (addSubgroupIffSubmodule_2.2 hb)]⟩⟩

theorem injectiveRingHom_2 {c E θ} {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g))} (h : AlgebraicNumbersMatrixIntermediate e Ω c E θ)
    (hc : c ≠ 0) (k : IsOpenIsConnectedCondition E θ Φ)
    (u : ∃ m, ∀ g : DualCondition M, PrimeAlgebraicNumbersCondition_5 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicNumbersAddMonoidEndData E θ Φ := by
  refine ⟨fun r hr => EvenSubmoduleCardZmultiplesData.keyMvPolynomial e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.polynomialMvPolynomial] using intermediateFieldGt_2 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable AlgebraicNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := algebraicNumbersIdentity_3 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, f3Impl⟩ := existsIntermediateField_2 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (f3Impl N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.polynomialMvPolynomial, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end subgroupInProof_3.J
