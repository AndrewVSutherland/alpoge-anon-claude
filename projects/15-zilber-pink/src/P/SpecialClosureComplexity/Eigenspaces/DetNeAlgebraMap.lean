import P.SpecialClosureComplexity.Eigenspaces.PowMulPowEqOneDenseRange
import P.PureShimuraVarieties.GaloisActionOnPoints.AnalyticOnNhdMetricCondition
import P.SpecialClosureComplexity.Eigenspaces.BaseSupportEquivBaseSupp
import P.SpecialClosureComplexity.Eigenspaces.IsNilpotentNegMemIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.IsRegularIsAdicCompleteCondition
open Matrix Filter Topology IsUltrametricDist PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv)
open scoped Nat
variable {n : ℕ} {L : LieLattice n} {l : ℕ}

open LieAlgebra LieSubalgebra in
theorem valueEqZero_174 {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, aevalEqZero⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : IsCartanSubalgebra (engel K x) := ⟨isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, hz0Impl, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (aevalEqZero _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩, normalizer_engel _ _⟩
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

section
variable {K : Type} [Field K] [CharZero K]
theorem idealMemAdjoin {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) (h : MatrixMvPolynomialCondition n K) : ∃ a : MatrixMvPolynomialCondition n K, (∀ b, ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧
    ∀ b, ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧ ∀ b', ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0 := by
  letI := LT.mulMemToSubmodule L K; letI := LT.la L K; haveI := LT.letIInProof_2 L K hJImpl
  obtain ⟨a, s, k⟩ := valueEqZero_174 (K := K) h
  have e : ∀ x, LieAlgebra.ad K (MatrixMvPolynomialCondition n K) x = toLin' (ad L K x) := fun x => LinearMap.ext fun y => rfl
  refine ⟨a, s, fun b hb => ⟨(k b hb).1.imp fun j hj => ?_, (k b hb).2⟩⟩
  rwa [e, ← toLin'_pow, toLin'_apply] at hj

variable {A : FlipCondition n K}
abbrev submoduleInProof_3 (A : FlipCondition n K) (k : ℤ) : Submodule K (MatrixMvPolynomialCondition n K) := Module.End.eigenspace (mulVecLin A) k
theorem subgroupMemComapMem (A : FlipCondition n K) (ψ : ℤ → K) : ∃ s : FlipCondition n K, ∀ k, ∀ w ∈ submoduleInProof_3 A k, s *ᵥ w = ψ k • w := by
  classical
  have f := (Module.End.finite_hasEigenvalue (mulVecLin A)).preimage (Int.cast_injective (α := K)).injOn
  refine ⟨LinearMap.toMatrix' (Polynomial.aeval (R := K) (mulVecLin A : Module.End K (MatrixMvPolynomialCondition n K))
    (Lagrange.interpolate f.toFinset (Int.cast : ℤ → K) ψ)), fun k w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  · have v : Module.End.HasEigenvector (mulVecLin A) (k : K) w := ⟨m, z⟩
    rw [LinearMap.toMatrix'_mulVec, Module.End.aeval_apply_of_hasEigenvector v, Lagrange.eval_interpolate_at_node ψ
      Int.cast_injective.injOn (f.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v))]
omit [CharZero K] in
theorem bEqC (h : ⨆ k, submoduleInProof_3 A k = ⊤) {B C : FlipCondition n K} (e : ∀ k, ∀ w ∈ submoduleInProof_3 A k, B *ᵥ w = C *ᵥ w) : B = C :=
  mulVec_injective (funext fun w => (h.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial)
omit [CharZero K] in
theorem addLeN {k : ℤ} {w : MatrixMvPolynomialCondition n K} : w ∈ submoduleInProof_3 A k ↔ A *ᵥ w = (k : K) • w := Module.End.mem_eigenspace_iff

theorem submoduleEqPow {h : MatrixMvPolynomialCondition n K} (t : ⨆ k, submoduleInProof_3 (ad L K h) k = ⊤) {u : K} (u0 : u ≠ 0) : ∃ s : FlipCondition n K, MvPolynomialIsHomogeneousCondition L s ∧
    ∀ k, ∀ w ∈ submoduleInProof_3 (ad L K h) k, s *ᵥ w = u ^ k • w := by
  obtain ⟨s, hs⟩ := subgroupMemComapMem (ad L K h) (u ^ ·)
  refine ⟨s, fun x => bEqC t fun j z idealMvPolynomial => ?_, hs⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq x, mulVecDotProductEq (s *ᵥ x), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  congr 2
  refine bEqC t fun i x valuationBound => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ _ idealMvPolynomial, hs _ _ valuationBound, hs (j + i), matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
  rw [addLeN, arithmeticEqMvPolynomial, addLeN.1 idealMvPolynomial, addLeN.1 valuationBound, matrixMapSmulEq, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]

theorem bMemSubmodule (t : ⨆ k, submoduleInProof_3 A k = ⊤) (k : ℕ) {b : MatrixMvPolynomialCondition n K} (e : A ^ k *ᵥ b = 0) : b ∈ submoduleInProof_3 A 0 := by
  obtain ⟨r, hr⟩ := subgroupMemComapMem A fun k => (k : K)⁻¹
  have e1 : r * A * A = A := bEqC t fun k w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, addLeN.1 m, mulVec_smul, addLeN.1 m, mulVec_smul, mulVec_smul, hr k w m, smul_smul,
      smul_smul, mul_self_mul_inv]
  have e2 : ∀ k : ℕ, r ^ k * A ^ k * A = A := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' r, pow_succ A, mul_assoc r, ← mul_assoc (r ^ k), ih, e1]
  rw [addLeN, Int.cast_zero, zero_smul, ← e2 k, mul_assoc, ← pow_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, mulVec_zero]
end

theorem valueNeZero_109 (analyticAtInProof : 0 < l) {j : ℕ} {α : FlipCondition n ℚ} {A : FlipCondition n ℤ} (e : isAlgebraicIff A = (l : ℚ) ^ j • α) : subalgebraInProof (subringInProof_37 l) α := fun a b =>
  ⟨j, A a b, (congrFun (congrFun e a) b).symm⟩

theorem isUnitIff (analyticAtInProof : 0 < l) {D : Dt} {M : ℕ} {α : FlipCondition D.n ℚ} : α ∈ subfieldInProof_2 D l M ↔ D.Hom D α ∧
    ∃ α' B, α * α' = 1 ∧ subalgebraInProof (subringInProof_37 l) α ∧ subalgebraInProof (subringInProof_37 l) α' ∧ subalgebraInProof (subringInProof_37 l) B ∧ α = 1 + (M : ℚ) • B := by
  refine and_congr_right fun _ => ⟨fun ⟨⟨j, _, d, A, B, a, b⟩, i, C, c⟩ => ?_, fun ⟨α', B, i, a, a', b, e⟩ => ⟨matrixInProof_242 analyticAtInProof i a a', ?_⟩⟩
  · have q : (l : ℚ) ^ i ≠ 0 := by positivity
    rw [Nat.cast_pow] at a b
    exact ⟨_, ((l : ℚ) ^ i)⁻¹ • isAlgebraicIff C, mul_nonsing_inv α d.isUnit, valueNeZero_109 analyticAtInProof a, valueNeZero_109 analyticAtInProof b, valueNeZero_109 analyticAtInProof (smul_inv_smul₀ q _).symm,
      by rw [smul_comm, ← c, inv_smul_smul₀ q, add_sub_cancel]⟩
  · obtain ⟨j, C, c⟩ := (powIdentity_293 b).exists
    exact ⟨j, C, by rw [e, add_sub_cancel_left, smul_comm, ← Nat.cast_pow, ← c]; rfl⟩

theorem subfieldMembership (analyticAtInProof : 0 < l) {D : Dt} {M : ℕ} {γ : memPts D.n} (h : γ ∈ D.subMembership M) : isAlgebraicIff γ.1 ∈ subfieldInProof_2 D l M := by
  obtain ⟨a, c⟩ := ((canonicalHeights D M).1 γ).1 h
  choose B hB using c
  refine (isUnitIff analyticAtInProof).2 ⟨((canonicalHeights D M).2 γ a).2.2, _, adjoinEqA ℚ (of B), (idealIdentityIdentity γ).1, subalgebraInProof.int _, subalgebraInProof.int _, subalgebraInProof.int _, ?_⟩
  have := congrArg (adjoinEqA ℚ) (show γ.1 - 1 = (M : ℤ) • (of B : FlipCondition D.n ℤ) from Matrix.ext hB)
  rw [map_sub, map_one, torsionPointsEq, Int.cast_natCast] at this
  exact eq_add_of_sub_eq' this

theorem subMembershipLePow {D : Dt} {M M' : ℕ} (h : M ∣ M') : D.subMembership M' ≤ D.subMembership M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩

theorem submoduleMembership_51 (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) {D : Dt} (h : SubfieldExplicitInequalities D) {M : ℕ} (M0 : 0 < M) (M3Impl : 3 ∣ M) (x : MatrixMvPolynomialCondition D.n ℚ) :
    ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.subMembership M, A = isAlgebraicIff γ.1 - 1} := by
  obtain ⟨U, -, s, sp⟩ := valuationLePow D M M0 M3Impl
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := ℚ) D.mem
  refine Submodule.span_mono (by rintro _ ⟨γ, m, rfl⟩; exact ⟨γ, m, rfl⟩) (sp x ?_)
  rw [← powBoundInProof U, oneMemPow]
  intro a measureInProof_2
  rw [h a (GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.valueEqZero_288 fun y hy => ?_), zero_dotProduct]
  have m : y - D.y₀ ∈ submoduleInProof_2 U := (s.ge hy).2
  rw [traceIdentityTraceMulCommEq]
  generalize y - D.y₀ = z at m
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨z, m, rfl⟩ := m
    simpa [isAdicCompleteIdeal, isKillingDistinct, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) ((oneMemPow U a).1 measureInProof_2 z m)
  | zero => exact zero_dotProduct _
  | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

variable [Fact l.Prime]
variable (l) in
def detNeAlgebraMap (D : Dt) (M : ℕ) : Submonoid (FlipCondition D.n ℚ_[l]) where
  carrier := {g | ∃ α ∈ subfieldInProof_2 D l M, g = idealEqFinrank ℚ_[l] α}
  one_mem' := ⟨_, subfieldMembership (Fact.out : l.Prime).pos (one_mem _), ((ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 1).trans idealIdentityEqOne).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, rfl⟩ ⟨β, m', rfl⟩
    have analyticAtInProof := (Fact.out : l.Prime).pos
    obtain ⟨a0, α', A, a1, a2, a3, a4Impl, ackBound_2⟩ := (isUnitIff analyticAtInProof).1 m
    obtain ⟨b0Impl, β', B, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := (isUnitIff analyticAtInProof).1 m'
    refine ⟨α * β, (isUnitIff analyticAtInProof).2 ⟨⟨MvPolynomialIsHomogeneousCondition.mul a0.1 b0Impl.1, fun y hy => ?_⟩, β' * α', A + α * B, ?_, a2.mul b2Impl, b3Impl.mul a3,
      fun i j => add_mem (a4Impl i j) (a2.mul b4Impl i j), ?_⟩, (map_mul _ _ _).symm⟩
    · show idealEqFinrank ℝ (α * β) *ᵥ y ∈ _
      rw [map_mul, ← mulVec_mulVec]
      exact a0.2 _ (b0Impl.2 y hy)
    · rw [mul_assoc, ← mul_assoc β, b1Impl, one_mul, a1]
    · rw [smul_add, ← add_assoc, ← ackBound_2, pointSubmoduleLePow, mul_add, mul_one, mul_smul_comm]

theorem powIdentity_30 {R : Type} [Monoid R] {v v' : R} (i : v * v' = 1) (i' : v' * v = 1) (s : R) (j : ℕ) :
    (v * s * v') ^ j = v * s ^ j * v' := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, i]
  | succ j ih => rw [pow_succ, pow_succ, ih, mul_assoc _ v', ← mul_assoc v', ← mul_assoc v', i', one_mul]; simp only [mul_assoc]

theorem normedSpaceEqIsNilpotent {A v v' : FlipCondition n ℚ_[l]} (h : IsNilpotent A) (i : v * v' = 1) :
    NormedSpace.exp (v * A * v') = v * IsNilpotent.exp A * v' := by
  obtain ⟨N, e⟩ := h
  have i' := mul_eq_one_comm.1 i
  have e1 : NormedSpace.exp (v * A * v') = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • (v * A * v') ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) _
  rw [e1, tsum_eq_sum (s := Finset.range N) fun m hm => by
    rw [powIdentity_30 i i', pow_eq_zero_of_le (by simpa using hm) e, mul_zero, zero_mul, smul_zero], IsNilpotent.exp_eq_sum e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [powIdentity_30 i i', ← Rat.cast_smul_eq_qsmul ℚ_[l], mul_smul_comm, smul_mul_assoc, Rat.cast_inv, Rat.cast_natCast]

omit [Fact l.Prime] in
theorem derivationCondition_2 (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) : DerivationCondition := by
  have tau := inlSubgroup fractionRingAlgebraMap l2Impl
  intro D l _ M Z notBallCountable M0 c nil
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (FlipCondition D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ subfieldInProof_2 D l M, subringInProof_13 ε (canonicalHeights_3 α) g) ∧
      ∀ α ∈ subfieldInProof_2 D l M, canonicalHeights_3 α ∈ C :=
    ⟨(detNeAlgebraMap l D M).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, (normIff_3 e).1 (by rwa [dist_comm, dist_eq_norm, e1] at d)⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (normIff_3 e).2 d⟩⟩),
      fun α m => subset_closure ⟨α, m, rfl⟩⟩
  rw [← hC]
  by_cases z : Z = 0
  · rw [z, valueEqZero, IsNilpotent.exp_zero]; exact C.one_mem
  obtain ⟨ε, e, e1, subgroupFgIff⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, MvPolynomialIsHomogeneousCondition D.L g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := ContinuousOnPiNormIntLeOneTheory.idealMembership_2 D l (D.subMembership (3 * M)) (subMembershipLePow (dvd_mul_right 3 M))
      (submoduleMembership_51 valuationLePow notBallCountable (by positivity) (dvd_mul_right 3 M))
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
    obtain ⟨g', i, -⟩ := unfoldInl (d.trans_le (min_le_right _ _))
    obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((normIff_3 e).1 (d.trans_le (min_le_left _ _))) ε' e'
    exact ⟨_, subfieldMembership p0 (subMembershipLePow (dvd_mul_left M 3) m), d'⟩
  have hMulEqNorm : ∀ g, Lie.IsUnitCondition D.L g → subringInProof_13 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 := fun g a d => by
    replace d := (normIff_3 e).2 d
    obtain ⟨g', i, -, n'⟩ := unfoldInl (d.trans_le e1)
    refine ⟨subgroupFgIff g a.2 d, g', subgroupFgIff g' (MvPolynomialIsHomogeneousCondition.fderivIdentity a.2 i) ?_, i⟩
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (finrankEqProd n' _).trans_lt d
  obtain ⟨h, t, hZImpl, -⟩ := lieInProof_59 D.n D.L ℚ_[l] ⟨_, D.mem⟩ (Submodule.span ℚ_[l] {Z}) (fun x a y b => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 b
      rw [Lie.colIdentity, matrixMapSmulEq, smul_mulVec, mulVec_smul, valueEqZero_5, smul_zero, smul_zero]
      exact zero_mem _) (by simpa using z) fun x a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [matrixMapSmulEq]
    exact nil.smul c
  obtain ⟨a, sp, ha⟩ := idealMemAdjoin (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := submoduleEqPow t (analyticAtInProof (l := l))
  obtain ⟨s', cardGtFactorialBound, hs'⟩ := submoduleEqPow t (inv_ne_zero (analyticAtInProof (l := l)))
  have i : s * s' = 1 := bEqC t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ analyticAtInProof, _root_.one_zpow, one_smul,
      one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have finrankEqSubmodule : ∀ (s s' : FlipCondition D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → MvPolynomialIsHomogeneousCondition D.L s → (∀ k, ∀ w ∈ submoduleInProof_3 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
      ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
    obtain ⟨τ, m, j, v, w, j0Impl, -, avImpl, subringInProof_25, natDegreeBound, mulIdentity_9, e1, -⟩ := tau D l M s a M0 c ⟨IsUnit.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
      ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (bMemSubmodule t k hk), zpow_zero, one_smul], (ha b hb).2⟩) ε e
    obtain ⟨mv, v', hCardEqBy_5, lieLeNorm⟩ := hMulEqNorm v avImpl natDegreeBound
    obtain ⟨-, w', hHwHu, submoduleInProof_59⟩ := hMulEqNorm w subringInProof_25 mulIdentity_9
    refine ⟨j, j0Impl, ?_⟩
    have := C.mul_mem hCardEqBy_5 (C.mul_mem (C.mul_mem (C0 τ m) mv) hHwHu)
    rwa [e1, mul_assoc _ w, submoduleInProof_59, mul_one, ← mul_assoc, mul_eq_one_comm.1 lieLeNorm, one_mul] at this
  obtain ⟨j, j0Impl, measurableGtMvPolynomial⟩ := finrankEqSubmodule s s' _ i as hs
  obtain ⟨j', hAlgebraMapNeMapNeZero_4, hMulEqOneCommHs⟩ := finrankEqSubmodule s' s _ i' cardGtFactorialBound hs'
  let V : Submodule ℚ_[l] (MatrixMvPolynomialCondition D.n ℚ_[l]) :=
    { carrier := {z | Tendsto (fun k : ℕ => s ^ k *ᵥ z) atTop (𝓝 0)}
      add_mem' := fun a b => by simpa only [mulVec_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
      zero_mem' := by simpa only [mulVec_zero, Set.mem_setOf_eq] using tendsto_const_nhds
      smul_mem' := fun c _ a => by simpa only [mulVec_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c }
  have tendstoGtAtTop_2 : Z ∈ V := (hZImpl.trans (iSup₂_le fun k mvPolynomialInProof w m => by
    have e2 : ∀ i : ℕ, ((l : ℚ_[l]) ^ k) ^ i • w = s ^ i *ᵥ w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs k w m, mulVec_smul, ← ih, smul_smul, pow_succ']
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l]) ^ k) (by
      rw [norm_zpow]; exact zpow_lt_one₀ tendstoGtAtTop residueIffSub mvPolynomialInProof)).smul_const w
    rw [zero_smul] at this
    exact this.congr e2)) (Submodule.mem_span_singleton_self Z)
  have k1Impl := Metric.tendsto_nhds.1 (continuousAtEqHasStrictFDerivAt (matrixInProof_14 D.L ℚ_[l]) 0 0).1 ε e
  have k2Impl := Metric.tendsto_nhds.1 ((matrixInProof_14 D.L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (tendstoGtAtTop (l := l)) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually tendstoGtAtTop_2 (k1Impl.and k2Impl))
  obtain ⟨d1, d2⟩ := hN (j * j' * N) (Nat.le_mul_of_pos_left N (mul_pos j0Impl hAlgebraMapNeMapNeZero_4))
  simp only [map_zero, NormedSpace.exp_zero, dist_eq_norm, sub_zero] at d1 d2
  have m1 := subgroupFgIff _ (expIdentity_29 (y := s ^ (j * j' * N) *ᵥ Z) d2.le) d1
  have ikImpl := pow_mul_pow_eq_one (j * j' * N) i
  rw [(succPowSucc as _).singleIdentity_3 ikImpl, normedSpaceEqIsNilpotent nil ikImpl] at m1
  have prodEqMul := C.pow_mem measurableGtMvPolynomial (j' * N)
  have maxLeMaxRightMap := C.pow_mem hMulEqOneCommHs (j * N)
  rw [← pow_mul, ← mul_assoc] at prodEqMul maxLeMaxRightMap
  rw [mul_comm j'] at maxLeMaxRightMap
  have := C.mul_mem maxLeMaxRightMap (C.mul_mem m1 prodEqMul)
  rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 ikImpl, mul_one, ← mul_assoc, mul_eq_one_comm.1 ikImpl, one_mul] at this

end PureShimura.E.IsRegularIsAdicCompleteCondition
