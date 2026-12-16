import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Trans
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.FoundationsLemmas

namespace ExplicitAbelianVarieties.UniformlyEncardCondition

open ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ComplexTori.T

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : UniformlyEncardCondition g k C Γ)

private theorem kerGt {F : V (Fin g) → ℂ} (h : X.AddSubmonoidModelCondition F) :
    ActionCondition X.Ω (X.map.comp (addMonoidHomMk g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, mapsToIdentity⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, symEq_2, smulFstSmulSndEq, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (mapsToIdentity _ hl) (16 • a), algebraicIndependentEqZero, algebraicIndependentEqZero, smul_add, symIdentity_23, symIdentity_18]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure MeasureMassUnivIntegrableData (Y : SubgroupRingAutMatrixActionData g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (existsEncArr a) = 0
  hActionIff : ∀ σ (a a' : ZmultiplesCarrier (Fin g)), Y.action σ a = a' ↔ X.action σ (X.map (existsEncArr a)) = X.map (existsEncArr a')

theorem xIdentity_21 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, existsEncArr a = x :=
  xIdentity_17 n₀ (addSubgroupIff.2 (X.integral _ h))

theorem existsMassInt : ∃ Y, X.MeasureMassUnivIntegrableData Y := by
  let π := X.map.comp (addMonoidHomMk g)
  have up (l) (hl : l ∈ submoduleInProof_19 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) : ∃ n : ℕ, n ≠ 0 ∧ X.map (n • existsEncArr a) = 0 ∧ X.map (n • existsEncArr b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨n, n₀, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    have e {c} {m : ℕ} (h : m • c ∈ submoduleInProof_19 (Fin g)) : X.map ((k * m) • existsEncArr c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], valueEqZero_119 (e hm) (dvd_mul_right _ _),
      valueEqZero_119 (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.xIdentity_21 n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ := ThetaConstants.repEqZero.existsAddMonoidEnd ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action) (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : ZmultiplesCarrier (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have atTopAlgebraMap {σ n a a'} (h : MatrixAlgCondition (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • existsEncArr a)) = X.map ((n : ℝ)⁻¹ • existsEncArr a') := by
    simpa [π, addMonoidHomMk, actionEq_2] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.pNeEval, X.ne_zero, fun a h => PadicAlgClRingAutTheory.submoduleIff_7.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := atTopAlgebraMap h
    replace h' := atTopAlgebraMap h'
    rw [← aIdentity_8 n₀ (existsEncArr a), ← mul_smul] at ha
    rw [← aIdentity_8 n₀ (existsEncArr b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← symIdentity_11, ← symIdentity_11, ← aIdentity_8 n₀ (existsEncArr a),
      ← aIdentity_8 n₀ (existsEncArr b), ← aIdentity_8 n₀ (existsEncArr a'), ← aIdentity_8 n₀ (existsEncArr b')]
    generalize (_ : ℝ) • existsEncArr a = x, (_ : ℝ) • existsEncArr b = y, (_ : ℝ) • existsEncArr a' = x', (_ : ℝ) • existsEncArr b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) : X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := symEqZ (show X.map (U x - x') = 0 by rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((iffMapNsmulMapZero (hU y hb).1 _).2 hb)
    obtain ⟨v, hvImpl⟩ := symEqZ ((iffMapNsmulMapZero h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, SpanBoundArithmeticActionCondition.symIdentity_8] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, SpanBoundArithmeticActionCondition.symIdentity_7, symIdentity_23, symIdentity_18] at e hu hvImpl ⊢
    refine ((congrArg (fun t => σ.1 (ex t)) (by push_cast; ring)).trans e).trans (SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu, ← hvImpl]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.existsEvalIdentity σ 0
    refine ⟨16, by norm_num, _, fun z => ?_, _, X.kerGt (evalIdentity_36 0), X.kerGt hF, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 (X.pNeEval.valueNeZero_10 (m := 2) (by decide) (by decide) 0)
      have e : mvPolynomialEqAeval (0 : toLexInProof (Fin g) (16 * k)) = 0 := by ext <;> simp [mvPolynomialEqAeval]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • mvPolynomialEqAeval b)
      rw [aIdentity_8 (by norm_num), evalIdentity_10, e, if_pos (show DetIdentityCondition _ _ from fun l _ => ⟨0, by simp [sym]⟩),
        SpanBoundArithmeticActionCondition.depEqAlgHom] at this
      exact hb (by simp [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, aIdentity_8 N₀] using c N _ _ N₀ (by rwa [sq, mul_smul, aIdentity_8 N₀]) (atTopAlgebraMap h)

noncomputable def evalIff {t : ℕ} (t₀ : t ≠ 0) : UniformlyEncardCondition g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  pNeEval := X.pNeEval
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (aIdentity_8 t₀ a)⟩
  integral a h := X.integral a (by rw [← aIdentity_8 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (aIdentity_8 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← aIdentity_8 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U => Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)), (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : SubgroupRingAutMatrixActionData g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.MeasureMassUnivIntegrableData Y)
include h

theorem MeasureMassUnivIntegrableData.latticeIffEvalIff {F : V (Fin g) → ℂ} : ActionCondition Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.evalIff t₀).AddSubmonoidModelCondition F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : algebraicIndependentEqZero ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      algebraicIndependentEqZero 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [algebraicIndependentEqZero, algebraicIndependentEqZero, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3]
    congr 2
    push_cast
    ring
  rw [ActionCondition, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using powGt_3 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (aIdentity_8 t₀ _))).trans ((h.mem_iff l).1 hl))) _)⟩
  · have := powGt_3 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a => congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.xIdentity_21 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : existsEncArr b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← aIdentity_8 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem MeasureMassUnivIntegrableData.evalIffGtMul {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    (form : ∀ i, ActionCondition Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (genInProof : ∀ F, ActionCondition Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, ActionCondition_2 σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.evalIff t₀).IsThetaGenEvalIdentityActionData fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.latticeIffEvalIff t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (iffMapNsmulMapZero e _).2 ha
    obtain ⟨x, hx⟩ := X.xIdentity_21 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.xIdentity_21 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : V (Fin g)} {x} (hx : existsEncArr x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = existsEncArr (n • x) := by
      rw [actionEq, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, actionEq, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : MatrixAlgCondition (Y.action σ) n (n • x) (n • x') := by
      rw [MatrixAlgCondition, smul_comm, smul_comm _ n, aIdentity_9 n₀, aIdentity_9 n₀, h.hActionIff, hx, hx']
      exact e
    obtain ⟨y, hy⟩ := Y.relativeInequalityAtGtInl σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.aEqAdd (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.zIdentity_9 hl (move.lMembership n₀ mem)
    beta_reduce
    rw [value hx, value hx', SubgroupRingAutMatrixActionData.oneNeZeroOneSmulEq (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (existsEncArr (n • x')), algebraicIndependentEqZero, addIdentity_32, symIdentity_9, mulIdentity_53, ← mulIdentity_57, hz,
      SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), SpanBoundArithmeticActionCondition.oneIdentity, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (genInProof _ ((h.latticeIffEvalIff t₀).2 (evalIdentity_36 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.evalIff t₀).evalIdentity_10 b) ▸ this

end ExplicitAbelianVarieties.UniformlyEncardCondition
