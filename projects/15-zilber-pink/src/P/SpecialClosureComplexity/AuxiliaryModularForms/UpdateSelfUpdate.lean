import P.SpecialClosureComplexity.AuxiliaryModularForms.SmulPowDirectSum

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
open Matrix Filter Topology PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition PureShimura.Z.subringInProof
open PureShimura.E (subfieldInProof_2 subringInProof_13 canonicalHeights_3)
open PureShimura.SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open PureShimura.H (valuationStrictBound)
open PureShimura.W (IsStarProjectionCondition)
variable {n l M N : ℕ} {D : Dt} {α β : FlipCondition D.n ℚ}

theorem tracePos {H H' a : FlipCondition n ℝ} (p : H.PosDef) (i : H * H' = 1) (e : (a * (H' * aᵀ * H)).trace = 0) : a = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : FlipCondition n ℝ, H = Bᵀ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have i1Impl : B * H' * Bᵀ = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  have i2Impl : H' * Bᵀ * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 i
  have s : H'ᵀ = H' := left_inv_eq_right_inv (a := Bᵀ * B) (by
    rw [← transpose_one, ← i, transpose_mul, transpose_mul, transpose_transpose]) i
  have : B * a * (H' * Bᵀ) = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc,
      ← mul_assoc (H' * Bᵀ), ← mul_assoc (H' * Bᵀ), i2Impl, one_mul, mul_assoc, trace_mul_comm, ← e]
    simp only [mul_assoc])
  rw [← one_mul a, ← mul_one a, ← i2Impl, mul_assoc _ B, ← mul_assoc a, ← mul_assoc B, ← mul_assoc B, this, zero_mul, mul_zero]
theorem valueEqZero_1246 (S : Submonoid (FlipCondition D.n ℚ)) (i : ∀ α ∈ S, D.subsemiringDep D α) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (S : Set (FlipCondition D.n ℚ)))
    (m : α ∈ Submodule.span ℚ (S : Set (FlipCondition D.n ℚ))) (e : ∀ β ∈ S, (α * β).trace = 0) : α = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (FlipCondition D.n ℚ), ∀ a, a ∈ A ↔ a ∈ Submodule.span ℚ (S : Set (FlipCondition D.n ℚ)) :=
    ⟨Algebra.adjoin ℚ S, fun a => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]⟩
  have k := nonsing_inv_mul _ (detNeZero (R := ℚ) D.mem).isUnit
  have m' : (isKillingDistinct D.L ℚ)⁻¹ * αᵀ * isKillingDistinct D.L ℚ ∈ A := by
    clear e
    induction m using Submodule.span_induction with
    | zero => simpa using zero_mem A
    | add a b _ _ p q => simpa only [transpose_add, mul_add, add_mul] using add_mem p q
    | smul c a _ p => simpa only [transpose_smul, mul_smul_comm, smul_mul_assoc] using A.smul_mem p c
    | mem a p =>
      have u : (isKillingDistinct D.L ℚ)⁻¹ * aᵀ * isKillingDistinct D.L ℚ * a = 1 := by rw [mul_assoc _ aᵀ, mul_assoc, mulIdentity_509 (i a p), k]
      obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (LinearMap.mulLeft ℚ
        (⟨a, (hA a).2 (Submodule.subset_span p)⟩ : A)) from fun x y z => Subtype.ext
          (((isUnit_iff_isUnit_det a).2 (isUnitDet_4 (i a p))).mul_left_cancel (congrArg Subtype.val z))) 1
      rw [left_inv_eq_right_inv u (congrArg Subtype.val hb)]
      exact b.2
  obtain ⟨A', a1, a2⟩ : ∃ A' : Subalgebra ℝ (FlipCondition D.n ℝ), (∀ a ∈ A, idealEqFinrank ℝ a ∈ A') ∧ ∀ b ∈ A', (idealEqFinrank ℝ α * b).trace = 0 := by
    refine ⟨Algebra.adjoin ℝ (A.toSubmonoid.map (idealEqFinrank ℝ)), fun a p => Algebra.subset_adjoin ⟨a, p, rfl⟩, fun b p => ?_⟩
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at p
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (idealEqFinrank ℝ α)))).2 ?_ p
    rintro _ ⟨a, q, rfl⟩
    have : (α * a).trace = 0 := (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ α))).2
      e ((hA a).1 q)
    exact (congrArg Matrix.trace (map_mul (idealEqFinrank ℝ) α a)).symm.trans ((map_sum (Rat.castHom ℝ) _ _).symm.trans
      ((congrArg _ this).trans (map_zero _)))
  have t : matrixInProof_21 D.L D.y₀ ∈ A' := add_mem (one_mem _) (A'.smul_mem (pow_mem (show ad D.L ℝ D.y₀ ∈ A' by
    rw [matrixIdentity_13]
    exact (submoduleIff (U := ⊤) (W := A'.toSubmodule.comap (matrixInProof_14 D.L ℝ))).2 (fun x _ => show matrixInProof_14 D.L ℝ (isAdicCompleteIdeal x) ∈ A' by
      rw [← matrixIdentity_13, matrixIdentity_12]; exact a1 _ ((hA _).2 (s x))) yMemSubmodule) 2) 2)
  have e1 := a2 _ (mul_mem (mul_mem t (a1 _ m')) t)
  have k1Impl := congrArg (idealEqFinrank ℝ) (mul_eq_one_comm.1 k)
  rw [map_mul, map_mul, mapMatrixIdentity_6] at e1
  rw [map_mul, map_one, mapMatrixIdentity_6] at k1Impl
  refine Matrix.map_injective (f := Rat.castHom ℝ) Rat.cast_injective ((tracePos (H := -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L D.y₀))
    (H' := -(matrixInProof_21 D.L D.y₀ * idealEqFinrank ℝ (isKillingDistinct D.L ℚ)⁻¹)) (a := idealEqFinrank ℝ α) D.mem.2 (by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc (matrixInProof_21 D.L D.y₀), matrixEqOne_6 D.mem.1, one_mul, k1Impl]) ?_).trans (map_zero (idealEqFinrank ℝ)).symm)
  rw [neg_mul, neg_mul_neg, ← e1]
  simp only [mul_assoc]
  rfl

variable [Fact l.Prime]
theorem subsemiringDep_8 (h : α ∈ subfieldInProof_2 D l M) : D.subsemiringDep D α := subsemiringDep_7 h.2.1.choose_spec.2.1.isUnit h.1.1 h.1.2
theorem mulIdentity_96 (h : α ∈ subfieldInProof_2 D l M) (h' : β ∈ subfieldInProof_2 D l M) : α * β ∈ subfieldInProof_2 D l M := by
  obtain ⟨γ, m, e⟩ := (detNeAlgebraMap l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective (f := Rat.castHom ℚ_[l]) Rat.cast_injective ((map_mul (idealEqFinrank ℚ_[l]) α β).trans e)]
theorem subalgebraSubring_5 (h : α ∈ subfieldInProof_2 D l M) : subalgebraInProof (subringInProof_37 l) α := let ⟨_, _, _, _, a, _⟩ := (isUnitIff (Fact.out : l.Prime).pos).1 h; a
theorem arithmeticActionEqPow (h : α ∈ subfieldInProof_2 D l M) : α⁻¹ ∈ subfieldInProof_2 D l M := by
  obtain ⟨-, α', B, i, a, a', b, e⟩ := (isUnitIff (Fact.out : l.Prime).pos).1 h
  obtain rfl := inv_eq_right_inv i
  refine (isUnitIff (Fact.out : l.Prime).pos).2 ⟨(subsemiringDep_3 (subsemiringDep_8 h)).2.2, α, -(B * α⁻¹), mul_eq_one_comm.1 i, a', a,
    fun p q => neg_mem (b.mul a' p q), ?_⟩
  generalize α⁻¹ = α' at i
  rw [e, add_mul, one_mul, smul_mul_assoc] at i
  rw [smul_neg, ← i, add_neg_cancel_right]
theorem existsMulMemCastMul {A : FlipCondition n ℚ} (h : subalgebraInProof (subringInProof_37 l) A) {c : ℚ} (m : c ∈ subringInProof_37 l) (d : ‖(c : ℚ_[l])‖ * ‖idealEqFinrank ℚ_[l] A‖ ≤ 1) : ∃ B, isAlgebraicIff B = c • A := by
  choose B hB using fun i j => xEqZ (mul_mem m (h i j)) (by
    rw [Rat.cast_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((normLeHouse (norm_nonneg _)).1 le_rfl i j) (norm_nonneg _)).trans d)
  exact ⟨of B, Matrix.ext fun i j => (hB i j).symm⟩
theorem canonicalHeights_37 (c : M.Coprime l) (h : α ∈ subfieldInProof_2 D l M) {j : ℕ} (d : ‖idealEqFinrank ℚ_[l] α - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j) :
    ∃ γ ∈ D.subMembership (M * l ^ j), algebraMapIffMul γ = α := by
  obtain ⟨-, -, B, -, -, -, b, e⟩ := (isUnitIff (Fact.out : l.Prime).pos).1 h
  have q0 : (l : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rw [e, map_add, map_one, add_sub_cancel_left, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul] at d
  obtain ⟨S, hS⟩ := existsMulMemCastMul b (c := ((l : ℚ) ^ j)⁻¹) ⟨j, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩ (by
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow]; exact (inv_mul_le_one₀ (pow_pos tendstoGtAtTop j)).2 d)
  exact ratLog (subsemiringDep_8 h) ⟨S, hS⟩ (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, Nat.cast_pow, mul_smul, smul_inv_smul₀ q0]; exact e)
theorem lamInProof_76 {A : Set (FlipCondition D.n ℚ)} {R : ℝ} (h : ∀ α ∈ A, α ∈ subfieldInProof_2 D l M ∧ ‖idealEqFinrank ℚ_[l] α‖ ≤ R) : lamInProof_5 (l := l) A := by
  obtain ⟨j, a, b⟩ := ((evalEqZero_8 (l := l) R one_pos).and (evalEqZero_8 (l := l) (‖idealEqFinrank ℚ_[l] (isKillingDistinct D.L ℚ)⁻¹‖ * R * ‖idealEqFinrank ℚ_[l] (isKillingDistinct D.L ℚ)‖)
    one_pos)).exists
  refine ⟨j, fun α m => ?_⟩
  obtain ⟨u, r⟩ := h α m
  have k : ∀ {A : FlipCondition D.n ℚ} {R : ℝ}, subalgebraInProof (subringInProof_37 l) A → ‖idealEqFinrank ℚ_[l] A‖ ≤ R → ‖(l : ℚ_[l])‖ ^ j * R < 1 →
      ∃ B, isAlgebraicIff B = ((l ^ j : ℕ) : ℚ) • A := fun p q s => existsMulMemCastMul p (natCast_mem _ _) (by
    rw [Rat.cast_natCast, Nat.cast_pow, norm_pow]; exact (mul_le_mul_of_nonneg_left q (by positivity)).trans s.le)
  obtain ⟨B, hB⟩ := k (subalgebraSubring_5 u) r a
  obtain ⟨B', hB'⟩ := k (subalgebraSubring_5 (arithmeticActionEqPow u)) (by
    rw [inv_eq_left_inv (A := α) (B := (isKillingDistinct D.L ℚ)⁻¹ * αᵀ * isKillingDistinct D.L ℚ) (by
      rw [mul_assoc _ αᵀ, mul_assoc, mulIdentity_509 (subsemiringDep_8 u), nonsing_inv_mul _ (detNeZero D.mem).isUnit]), map_mul, map_mul]
    have intermediateFieldFrame := (norm_nonneg _).trans r
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((normLeHouse intermediateFieldFrame).2 fun i j => (normLeHouse intermediateFieldFrame).1 r j i) (norm_nonneg _))) (norm_nonneg _))) b
  exact ⟨pow_pos (Fact.out : l.Prime).pos j, (isUnitDet_4 (subsemiringDep_8 u)).ne_zero, B, B', hB, hB'⟩

theorem lamInProof_45 (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (ta : PrimeCoprimeCondition_2) (bu : NormedFieldSubmonoidCondition) (id : ContainsSpecialLinearCardCondition) (s : IsStarProjectionCondition D) (M0 : 0 < M) (c : M.Coprime l) {j : ℕ}
    (M3Impl : 3 ∣ M * l ^ j) {𝒲} (cl : AdelicGaloisAction.submoduleResidueField D (M * l ^ j) 𝒲) (ne : 𝒲.Nonempty) (toExtInProof : 𝒲 ≠ D.X) :
    lamInProof_5 (l := l) {α ∈ subfieldInProof_2 D l M | valuationStrictBound D α '' 𝒲 ⊆ 𝒲} := by
  have p0 := (Fact.out : l.Prime).pos
  have inlInr_2 : 0 < M * l ^ j := by positivity
  have lv : ∀ γ ∈ D.subMembership (M * l ^ j), algebraMapIffMul γ ∈ subfieldInProof_2 D l M ∧ valuationStrictBound D (algebraMapIffMul γ) '' 𝒲 ⊆ 𝒲 := fun γ g =>
    ⟨subfieldMembership p0 (AdelicGaloisAction.subMembershipLePow (dvd_mul_right _ _) g), Set.image_subset_iff.2 fun y m => cl.2.le ⟨γ, g, y, m, arithmeticActionIdentity_13 γ y⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Submonoid (FlipCondition D.n ℚ), ∀ α, α ∈ S ↔ α ∈ subfieldInProof_2 D l M ∧ valuationStrictBound D α '' 𝒲 ⊆ 𝒲 :=
    ⟨⟨⟨{α ∈ subfieldInProof_2 D l M | valuationStrictBound D α '' 𝒲 ⊆ 𝒲}, fun a b => ⟨mulIdentity_96 a.1 b.1, Set.image_subset_iff.2 fun y m =>
      a.2 ⟨_, b.2 ⟨y, m, rfl⟩, (mulIdentity_18 _ _ y).symm⟩⟩⟩, Set.mem_of_eq_of_mem idealIdentityEqOne.symm (lv 1 (one_mem _))⟩, fun _ => Iff.rfl⟩
  have sp := submoduleMembership_51 valuationLePow (notBallCountable s) inlInr_2 M3Impl
  obtain ⟨R, hR⟩ := bu ℚ_[l] D.n (S.map (idealEqFinrank ℚ_[l])) (fun a m e => Matrix.ext fun p q =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun₂ (valueEqZero_1246 S (fun α m => subsemiringDep_8 ((hS α).1 m).1) (fun x =>
        Submodule.span_le.2 (by
          rintro _ ⟨γ, g, rfl⟩
          exact sub_mem (Submodule.subset_span ((hS _).2 (lv γ g))) (Submodule.subset_span (one_mem S))) (sp x)) (α := a.map φ) (by
        clear e
        induction m using Submodule.span_induction generalizing φ with
        | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_zero φ) (zero_mem _)
        | add a b _ _ u v => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_add φ _ _) (add_mem (u φ) (v φ))
        | smul c a _ u => exact u (φ ∘ₗ LinearMap.mulLeft ℚ c)
        | mem a u =>
          obtain ⟨α, u, rfl⟩ := u
          exact Set.mem_of_eq_of_mem (Matrix.ext fun p q => (congrArg φ (Rat.smul_one_eq_cast ℚ_[l] _).symm).trans
            ((map_smul φ _ _).trans (mul_comm _ _))) (Submodule.smul_mem _ (φ 1) (Submodule.subset_span u))) fun β m => by
        refine Eq.trans ?_ ((congrArg φ (e _ ⟨β, m, rfl⟩)).trans (map_zero φ))
        simp only [Matrix.trace, diag, mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (mul_comm _ _).trans ((map_smul φ _ _).symm.trans
          (congrArg φ ((Rat.smul_def _ _).trans (mul_comm _ _))))) p q) (by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (FlipCondition D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ S, ‖idealEqFinrank ℚ_[l] α - g‖ < ε) ∧
        idealEqFinrank ℚ_[l] α ∈ C := ⟨(S.map (idealEqFinrank ℚ_[l])).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, by rwa [dist_comm, dist_eq_norm, ← e1] at d⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩), subset_closure ⟨α, m, rfl⟩⟩
    obtain ⟨ε, e, e1, subgroupFgIff⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, MvPolynomialIsHomogeneousCondition D.L g → ‖g - 1‖ < ε → g ∈ C := by
      obtain ⟨ε, e, H⟩ := E.ContinuousOnPiNormIntLeOneTheory.idealMembership_2 D l _ (AdelicGaloisAction.subMembershipLePow M3Impl) sp
      refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
      obtain ⟨g', i, -⟩ := unfoldInl (d.trans_le (min_le_right _ _))
      obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((normIff_3 e).1 (d.trans_le (min_le_left _ _))) ε' e'
      exact ⟨_, (hS _).2 (lv γ m), (normIff_3 e').2 d'⟩
    have hMulEqNorm : ∀ g, Lie.IsUnitCondition D.L g → subringInProof_13 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 ∧ ‖g'‖ ≤ 1 := fun g a d => by
      replace d := (normIff_3 e).2 d
      obtain ⟨g', i, -, n'⟩ := unfoldInl (d.trans_le e1)
      refine ⟨subgroupFgIff g a.2 d, g', subgroupFgIff g' (MvPolynomialIsHomogeneousCondition.fderivIdentity a.2 i) ?_, i, n'⟩
      rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
      exact (finrankEqProd n' _).trans_lt d
    have hInjectiveIdentity_3 := subsemiringDep_8 ((hS α).1 m).1
    obtain ⟨E, h, σ, k, k', R, subalgebraInProof_4, t, hAevalTowerC, fx, ackBound_6, ikImpl, cm, eq, hR⟩ := mulEqSubring D.mem (g := idealEqFinrank ℚ_[l] α) (g' := idealEqFinrank ℚ_[l] α⁻¹)
      (mapMatrixInProof_3 _ hInjectiveIdentity_3.2.2.1) (by rw [← map_mul, mul_nonsing_inv _ (isUnitDet_4 hInjectiveIdentity_3), map_one])
    obtain ⟨ν, hValuePos_28, hIsCompactClosedBallFlipCondition⟩ := tendstoStrictBound (isCompact_closedBall (0 : FlipCondition D.n ℚ_[l]) R) ikImpl fun m =>
      ⟨mem_closedBall_zero_iff.2 (hR m).1, mem_closedBall_zero_iff.2 (hR m).2⟩
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 hIsCompactClosedBallFlipCondition ε e).exists
    have hNeInProof_2 := hValuePos_28 i
    generalize ν i = ν at hi hNeInProof_2
    have m1 : σ ^ ν ∈ C := by
      have := C.mul_mem (C.pow_mem (C.pow_mem C0 E) ν) (subgroupFgIff _ (succPowSucc ackBound_6 ν) (by rwa [dist_eq_norm] at hi))
      rwa [eq, cm.mul_pow, mul_assoc, pow_mul_pow_eq_one ν (mul_eq_one_comm.1 ikImpl), mul_one] at this
    obtain ⟨a, sq, ha⟩ := idealMemAdjoin (K := ℚ_[l]) D.mem h
    obtain ⟨τ, extRat, J, v, w, J0Impl, el, avImpl, subringInProof_25, natDegreeBound, mulIdentity_9, e2, padicIntDistinct⟩ := ta D l M (σ ^ ν) a M0 c ⟨hAevalTowerC.1.pow ν, succPowSucc hAevalTowerC.2 ν⟩ sq
      (fun b hb => ⟨by
        obtain ⟨r, hr⟩ := (ha b hb).1
        clear hi hNeInProof_2 m1
        induction ν with
        | zero => rw [pow_zero, one_mulVec]
        | succ ν ih => rw [pow_succ, ← mulVec_mulVec, fx b (bMemSubmodule t r hr), ih], (ha b hb).2⟩) ε e
    obtain ⟨existsMatrixPts, v', hCardEqBy_5, lieLeNorm, -⟩ := hMulEqNorm v avImpl natDegreeBound
    obtain ⟨toSubmoduleInProof_3, w', -, submoduleInProof_59, minAnalyticAt⟩ := hMulEqNorm w subringInProof_25 mulIdentity_9
    have e3Impl : idealEqFinrank ℚ_[l] τ = v * ((σ ^ ν) ^ J * w) * v' := by rw [← mul_assoc v, ← e2, mul_assoc, lieLeNorm, mul_one]; rfl
    have q0 : 0 < ‖idealEqFinrank ℚ_[l] τ⁻¹‖ + 1 := by positivity
    obtain ⟨β, depInProof_7, d⟩ := (hC _).1 (e3Impl ▸ C.mul_mem (C.mul_mem existsMatrixPts (C.mul_mem (C.pow_mem m1 J) toSubmoduleInProof_3)) hCardEqBy_5 : idealEqFinrank ℚ_[l] τ ∈ C) _
      (div_pos (pow_pos (tendstoGtAtTop (l := l)) j) q0)
    have powIdentity_61 := isUnitDet_4 (subsemiringDep_8 extRat)
    obtain ⟨γ, g, e4⟩ := canonicalHeights_37 c (mulIdentity_96 ((hS β).1 depInProof_7).1 (arithmeticActionEqPow extRat)) (j := j) (by
      rw [show idealEqFinrank ℚ_[l] (β * τ⁻¹) - 1 = (idealEqFinrank ℚ_[l] β - idealEqFinrank ℚ_[l] τ) * idealEqFinrank ℚ_[l] τ⁻¹ by
        rw [sub_mul, ← map_mul, ← map_mul, mul_nonsing_inv _ powIdentity_61, map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀ q0).1 d.le)))
    obtain ⟨r, submoduleSubsetSpan, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (by_contra fun o => toExtInProof (id D _ 𝒲 τ s inlInr_2 M3Impl cl ne (subsemiringDep_8 extRat) el o
      (Set.image_subset_iff.2 fun y u => cl.2.le ⟨γ⁻¹, inv_mem g, _, ((hS β).1 depInProof_7).2 ⟨y, u, rfl⟩, by
        rw [← nonsing_inv_mul_cancel_right τ β powIdentity_61, ← e4, mulIdentity_18, arithmeticActionIdentity_13, AdelicGaloisAction.arithmeticActionIdentity_2]; rfl⟩)))
    have e5 : ((σ ^ ν) ^ J) ^ r = w' ^ r := by
      have := congrArg (fun x => v' * idealEqFinrank ℚ_[l] x * v) hr
      simp only [map_pow, map_one, e3Impl, powIdentity_30 lieLeNorm (mul_eq_one_comm.1 lieLeNorm), (Commute.pow_left padicIntDistinct J).mul_pow] at this
      rw [mul_one, mul_assoc, mul_assoc _ v', mul_eq_one_comm.1 lieLeNorm, mul_one, ← mul_assoc, mul_eq_one_comm.1 lieLeNorm, one_mul] at this
      exact left_inv_eq_right_inv this (pow_mul_pow_eq_one r submoduleInProof_59)
    refine traceLePow_4 (e := E * (ν * J * r)) (by positivity) (R := R) fun m => ?_
    rw [pow_mul, eq, cm.mul_pow, (cm.pow_pow _ _).mul_pow, pow_mul σ, pow_mul σ, e5, ← pow_mul, ← pow_mul]
    refine (nlImpl ?_ _).trans (hR _).2
    induction r * m with
    | zero => exact matrixEqN
    | succ r ih => rw [pow_succ]; exact (finrankEqProd minAnalyticAt _).trans ih)
  exact lamInProof_76 (R := max R 0) fun α m => ⟨m.1, (normLeHouse (le_max_right _ _)).2 fun p q =>
    (hR _ ⟨α, (hS α).2 m, rfl⟩ p q).trans (le_max_left _ _)⟩
omit [Fact l.Prime] in
theorem updateSelfUpdate (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (ta : PrimeCoprimeCondition_2) (bu : NormedFieldSubmonoidCondition) (id : ContainsSpecialLinearCardCondition) : SubgroupZModLamCondition := fun D l _ M ε s M3Impl c d _ j 𝒲 cl ne toExtInProof =>
  (lamInProof_45 valuationLePow ta bu id s (by omega) c (d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))) cl ne toExtInProof).imp
    fun _ h α m => h α ⟨m.1.1, m.2⟩

end PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
