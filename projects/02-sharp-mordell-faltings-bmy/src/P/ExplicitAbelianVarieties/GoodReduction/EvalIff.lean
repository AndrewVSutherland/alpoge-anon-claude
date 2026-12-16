import P.ExplicitAbelianVarieties.ThetaHeightBounds.ActionF
import P.ExplicitAbelianVarieties.GoodReduction.ExistsIsThetaCastSmulEqNsmul
import P.ExplicitAbelianVarieties.GoodReduction.IntegralAt
import P.ExplicitAbelianVarieties.GoodReduction.ExistsDim

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.RingAutContinuousTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.UniformlyEncardCondition

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : UniformlyEncardCondition g k C Γ)

private theorem kerGt {F : FinInProof (Fin g) → ℂ} (h : X.AddSubmonoidModelCondition F) :
    ActionCondition X.Ω (X.map.comp (addMonoidHomMk_2 g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, mapsToIdentity⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, explicitBoundsIdentity_4, smulFstSmulSndEq_2,
      smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (mapsToIdentity _ hl) (16 • a), expDifferentiable, expDifferentiable, smul_add,
    mulIdentity_255, mulIdentity_189]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure MeasureMassUnivIntegrableData (Y : SubgroupRingAutMatrixActionData g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (explicitBounds_6 a) = 0
  hActionIff : ∀ σ (a a' : ExplicitBoundsCarrier (Fin g)), Y.action σ a = a' ↔
    X.action σ (X.map (explicitBounds_6 a)) = X.map (explicitBounds_6 a')

theorem xIdentity_21 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, explicitBounds_6 a = x :=
  xIdentity_52 n₀ (addSubgroupIff_4.2 (X.integral _ h))

theorem existsMassInt : ∃ Y, X.MeasureMassUnivIntegrableData Y := by
  let π := X.map.comp (addMonoidHomMk_2 g)
  have up (l) (hl : l ∈ submoduleInProof_55 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := submoduleIff_10.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) :
    ∃ n : ℕ, n ≠ 0 ∧ X.map (n • explicitBounds_6 a) = 0 ∧ X.map (n • explicitBounds_6 b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := mNeSubmodule a
    obtain ⟨n, n₀, hn⟩ := mNeSubmodule b
    have e {c} {m : ℕ} (h : m • c ∈ submoduleInProof_55 (Fin g)) :
      X.map ((k * m) • explicitBounds_6 c) = 0 := by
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
  obtain ⟨Φ, hΦ⟩ :=
    IsAlgClosedValuationPrimesCondition.existsAddMonoidEnd_2 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action)
    (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : ExplicitBoundsCarrier (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have atTopAlgebraMap {σ n a a'} (h : MatrixAlgCondition (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • explicitBounds_6 a)) = X.map ((n : ℝ)⁻¹ • explicitBounds_6 a') := by
    simpa [π, addMonoidHomMk_2, actionEq_2] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.pNeEval, X.ne_zero, fun a h =>
    submoduleIff_10.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := atTopAlgebraMap h
    replace h' := atTopAlgebraMap h'
    rw [← aIdentity_8 n₀ (explicitBounds_6 a), ← mul_smul] at ha
    rw [← aIdentity_8 n₀ (explicitBounds_6 b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← dotProductEq_3,
      ← dotProductEq_3, ← aIdentity_8 n₀ (explicitBounds_6 a),
      ← aIdentity_8 n₀ (explicitBounds_6 b), ← aIdentity_8 n₀ (explicitBounds_6 a'),
        ← aIdentity_8 n₀ (explicitBounds_6 b')]
    generalize (_ : ℝ) • explicitBounds_6 a = x, (_ : ℝ) • explicitBounds_6 b = y,
      (_ : ℝ) • explicitBounds_6 a' = x', (_ : ℝ) • explicitBounds_6 b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) :
      X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := UniformlyEncardCondition.existsSingleFstSum (show X.map (U x - x') = 0 by
      rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((iffMapNsmulMapZero (hU y hb).1 _).2 hb)
    obtain ⟨v, hvImpl⟩ := UniformlyEncardCondition.existsSingleFstSum ((iffMapNsmulMapZero h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, explicitBoundsIdentity_3] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, explicitBoundsIdentity_5, mulIdentity_255,
      mulIdentity_189] at e hu hvImpl ⊢
    refine ((congrArg (fun t => σ.1 (expInProof_3 t)) (by
      push_cast; ring)).trans e).trans (expIdentity_9 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu,
      ← hvImpl]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.existsEvalIdentity σ 0
    refine ⟨16, by
      norm_num, _, fun z => ?_, _, X.kerGt (evalIdentity_36 0), X.kerGt hF, fun a =>
        ?_⟩
    · obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (X.pNeEval.subalgebraOpensNeZero (m := 2) (by decide) (by decide) 0)
      have e : explicitBounds_4 (0 : FactorialCarrier (Fin g) (16 * k)) = 0 := by
        ext <;> simp [explicitBounds_4]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • explicitBounds_4 b)
      rw [aIdentity_8 (by norm_num), evalIdentity_10, e, ite_eq_left (show DetIdentityCondition _ _ from fun l _ =>
        ⟨0, by
        simp [explicitBounds]⟩),
        expDifferentiableEqF] at this
      exact hb (by simp [subalgebraOpens_2, expDifferentiable, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, aIdentity_8 N₀] using c N _ _ N₀ (by
      rwa [sq, mul_smul, aIdentity_8 N₀]) (atTopAlgebraMap h)

noncomputable def evalIff {t : ℕ} (t₀ : t ≠ 0) : UniformlyEncardCondition g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  pNeEval := X.pNeEval
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (aIdentity_8 t₀ a)⟩
  integral a h :=
    X.integral a (by
      rw [← aIdentity_8 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (aIdentity_8 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← aIdentity_8 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U =>
      Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)),
        (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : SubgroupRingAutMatrixActionData g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.MeasureMassUnivIntegrableData Y)
include h

theorem MeasureMassUnivIntegrableData.latticeIffEvalIff {F : FinInProof (Fin g) → ℂ} :
    ActionCondition Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.evalIff t₀).AddSubmonoidModelCondition F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : expDifferentiable ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      expDifferentiable 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [expDifferentiable, expDifferentiable, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      explicitBoundsIdentity, explicitBoundsIdentity_2]
    congr 2
    push_cast
    ring
  rw [ActionCondition, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using powGt_3 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (aIdentity_8 t₀ _))).trans ((h.mem_iff l).1 hl)))
        _)⟩
  · have := powGt_3 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a =>
      congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.xIdentity_21 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : explicitBounds_6 b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← aIdentity_8 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem MeasureMassUnivIntegrableData.evalIffGtMul {ι : Type} {ψ : ι → FinInProof (Fin g) → ℂ}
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
    have value {a : FinInProof (Fin g)} {x} (hx : explicitBounds_6 x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = explicitBounds_6 (n • x) := by
      rw [actionEq, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, actionEq, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : MatrixAlgCondition (Y.action σ) n (n • x) (n • x') := by
      rw [MatrixAlgCondition, smul_comm, smul_comm _ n, aIdentity_9 n₀, aIdentity_9 n₀, h.hActionIff, hx,
        hx']
      exact e
    obtain ⟨y, hy⟩ := Y.relativeInequalityAtGtInl σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.aEqAdd (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.zIdentity_9 hl (move.lMembership n₀ mem)
    beta_reduce
    rw [value hx, value hx', SubgroupRingAutMatrixActionData.oneNeZeroOneSmulEq (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (explicitBounds_6 (n • x')), expDifferentiable, addIdentity_32,
        dotProductEq_5, mulIdentity_53, ← mulIdentity_57, hz,
      expIdentity_9 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), expEqOne, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (genInProof _ ((h.latticeIffEvalIff t₀).2 (evalIdentity_36 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.evalIff t₀).evalIdentity_10 b) ▸ this

end ExplicitAbelianVarieties.UniformlyEncardCondition

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry Matrix

variable {K : intermediateFieldInProof_5} [NumberField K] {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k : ℕ}
    {ι : Type} {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier))) (subgroupRingAut_2 (e '' K))}

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.actionEqY_3 (cover : F.ChartMvPolynomialChartAtSourceData X) {σ : subgroupRingAut_2 (e '' K)}
    {s : explicitBoundsDimCondition K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : AlgebraMapCarrier_2 A, n • P = 0 →
      s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, AdditiveOverSpecCarrier.toFunAdditive A e rfl P = y :=
    pIdentity_6 (A := IsAlgClosedValuationPrimesCondition.grpProper A)
      (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl n₀ hy
  refine AdditiveOverSpecCarrier.ext ?_
  conv_rhs => rw [← h P (injectiveInProof_10 (IsAlgClosedValuationPrimesCondition.grpProper A) e rfl
    ((map_nsmul (AdditiveOverSpecCarrier.toFunAdditive A e rfl) n P).trans
      (hy.trans (map_zero (AdditiveOverSpecCarrier.toFunAdditive A e rfl)).symm)))]
  rw [cover.2]
  change specInProof_5 (σ.1 : ℂ →+* ℂ) ≫ specInProof_5 e ≫ P.specInProof_2 = specInProof_5 e ≫ specInProof_5
    (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ P.specInProof_2
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specInProof_5 · ≫ P.specInProof_2) (RingHom.ext hs)

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.existsAlgebraMapAlgebraicNumbers [Fintype ι] (cover : F.ChartMvPolynomialChartAtSourceData X) {ψ : ι →
    FinInProof (Fin g) → ℂ}
    (s : X.IsThetaGenEvalIdentityActionData ψ) :
      ∃ (B : OverSpecGrpData K) (c : MatrixLinearIndependentCondition B.X ι) (u : FinInProof (Fin g) →+ AdditiveOverSpecCarrier B
      (e.comp (algebraMap K AlgebraicClosureCarrier))),
      IsomorphicImpl A B ∧ Function.Surjective u ∧ ∀ a,
        c.AevalIdentityCondition (u a).specInProof_2 (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.existsIsThetaCastSmulEqNsmul
  have isAlgebraicAdjoin (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ :=
      powMemK 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.subsingletonElimInProof
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).mulSmulAIdentityEq n₀ (fun y =>
        cover.actionEqY_3 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) isAlgebraicAdjoin
  obtain ⟨B, c, u, hu⟩ := tor.existsAlgebraMapAlgebraicNumbers K fun σ hσ =>
    h.existsToRingHomPre s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : topologicalKrullDimUnbotD ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrankIdentity_6 tor).trans (by simp)
  obtain ⟨F'⟩ := ((algebraMapAlgebraicNumbers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.existsExpAlgebraMap tor (w := F'.exp) ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (explicitBounds_3 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom,
      linearUnit.isomorphicInProof_2 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := existsRingAut e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.iffSpecIdentityCategory (g := γ) hσ (hQ'.trans ha') _).2 (h.symIdentity_5 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (AdditiveOverSpecCarrier.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specInProof_5 (σ : ℂ →+* ℂ) ≫ specInProof_5 e ≫ Q.specInProof_2 = specInProof_5 e ≫ specInProof_5
      (γ.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ Q.specInProof_2
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specInProof_5 · ≫ Q.specInProof_2) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).iffChartSmulApply.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem coverLaw : NumberFieldAlgebraicNumbersCondition_8 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := existsDim_3 A e
  obtain ⟨Y, law⟩ := X.existsMassInt
  have fix {σ : subgroupRingAut_2 (e '' K)} {s : explicitBoundsDimCondition K} (hs : ∀ z,
    σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : AlgebraMapCarrier_2 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) :
        Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.hActionIff σ a a).2 (cover.actionEqY_3 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← actionEq, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ =>
    (pIdentity_5 (nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety
      (IsAlgClosedValuationPrimesCondition.grpProper A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := existsAlgebraicClosure e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : explicitBoundsDimCondition K :=
      ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow
        (Int.natCast_dvd_natCast.1
        ((SubalgebraValuationCondition.iffAboveAlgebraicClosure ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form genInProof fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, gEqInl, co⟩ :=
    AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.existsAlgebraMapAlgebraicNumbers (F := F) (X := X.evalIff t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [smulFstSmulSndEq_2, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.evalIffGtMul t₀ form genInProof fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, gEqInl.comp fun a => ⟨_, aIdentity_8 t₀ a⟩,
    fun a => ?_⟩
  change c.AevalIdentityCondition (u (t • a)).specInProof_2 _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), aIdentity_8 s₀] using co (t • a)

end ExplicitAbelianVarieties

end
