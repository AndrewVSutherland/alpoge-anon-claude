import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SpecialClosureComplexity.Eigenspaces.PowMulPowEqOneDenseRange

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.A
open Matrix Filter Topology IsUltrametricDist PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module
open NormedSpace (exp)
open SpecialClosureComplexity (MvPolynomialCardCondition_2 adjoinFiniteDimensional inlEqMvPolynomial adjugateMatrix submoduleInProof_23)
open scoped Nat
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n}

theorem isAlgebraicFieldIntermediateField {m : ℕ} (h : m ≠ 0) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ 1 := by
  have h1 : ¬ l ^ m ∣ m ! := fun d =>
    (padicValNat_factorial_lt_of_ne_zero l h).not_ge ((padicValNat_dvd_iff_le m.factorial_ne_zero).1 d)
  have h2 : ‖(l : ℚ_[l])‖ ^ m < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast natDegreeBound (l := l) (z := (m ! : ℕ)) (j := m) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (pow_pos tendstoGtAtTop m) h2), mul_one]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] [IsUltrametricDist 𝔸]
theorem aevalIdentity_185 [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ r, exp δ = 1 + δ + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖δ‖ ^ 2 ∧
    ∀ 𝒜 : NonUnitalSubalgebra ℚ_[l] 𝔸, IsClosed (𝒜 : Set 𝔸) → δ ∈ 𝒜 → r ∈ 𝒜 := by
  have p0 := tendstoGtAtTop (l := l)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) δ
  refine ⟨∑' m : ℕ, (((m + 2)! : ℚ_[l]))⁻¹ • δ ^ (m + 2), ?_, ?_, fun 𝒜 c m => tsum_mem c fun i => SMulMemClass.smul_mem _ ?_⟩
  · rw [e, ← (summableGtNorm h).of_norm.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  · rw [← le_div_iff₀ (by positivity)]
    refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
    rw [le_div_iff₀ (by positivity), norm_smul]
    have h1 : ‖δ ^ (m + 2)‖ ≤ ‖(l : ℚ_[l])‖ ^ m * ‖δ‖ ^ 2 := (norm_pow_le' δ (by omega)).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_of_le_one p0.le residueIffSub.le two_ne_zero)) m)
        (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (isAlgebraicFieldIntermediateField (l := l) (m := m + 2) (by omega)) (sq_nonneg ‖δ‖)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)).trans
      (le_of_eq_of_le ?_ (h2.trans_eq (one_mul _)))
    ring
  · induction i with
    | zero => rw [zero_add, pow_two]; exact mul_mem m m
    | succ i ih => rw [add_right_comm, pow_succ]; exact mul_mem ih m

theorem normBoundInProof_154 {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) : ‖(l : ℚ_[l])‖ * ‖X - (δ - 1)‖ ≤ ‖δ - 1‖ ^ 2 := by
  have p0 := tendstoGtAtTop (l := l)
  have p1 := residueIffSub (l := l)
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  rw [← a0] at h ⊢
  have h' : ‖a 0‖ ≤ ‖(l : ℚ_[l])‖ := h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  refine le_of_tendsto' ((hX.sub_const (a 0)).norm.const_mul _) fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have b1Impl : ‖a k‖ ≤ ‖a 0‖ := by
      have := norm_add_le_max (a k - a 0) (a 0)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (le_of_mul_le_mul_left (ih.trans (by nlinarith [norm_nonneg (a 0)])) p0) le_rfl)
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖a 0‖ := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans b1Impl
    obtain ⟨c, d, e⟩ := powLeExp_5 (n1.trans (h'.trans p1.le)) l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj, ← Nat.cast_smul_eq_nsmul ℚ_[l], mul_smul_comm, smul_comm,
      ← smul_add, pow_succ, mul_smul] at e
    have e' : (l : ℚ_[l]) • (a (k + 1) - a 0) = (l : ℚ_[l]) • (a k - a 0) + c * a k := by
      rw [smul_sub, smul_right_injective 𝔸 (pow_ne_zero k (analyticAtInProof (l := l))) e, smul_sub]; abel
    rw [← norm_smul, e']
    refine (norm_add_le_max _ _).trans (max_le (by rwa [norm_smul]) ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (d.trans n1) b1Impl (norm_nonneg _) (norm_nonneg _)
end

theorem normIff {g : FlipCondition n ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : MvPolynomialCardCondition_2 r g ↔ ‖g‖ ≤ r := (normLeHouse h).symm
theorem normBoundInProof_12 (A : FlipCondition n ℚ_[l]) (x : MatrixMvPolynomialCondition n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  show ‖∑ j, A i j * x j‖ ≤ _ from norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul ((normLeHouse (norm_nonneg A)).1 le_rfl i j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
theorem normBoundInProof_3 {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ 1) (x : MatrixMvPolynomialCondition n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (normBoundInProof_12 A x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem addGt_3 (x : MatrixMvPolynomialCondition n ℚ_[l]) : ‖ad L ℚ_[l] x‖ ≤ ‖x‖ := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
  (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (nz (L.c i))).trans (norm_le_pi_norm x i))
theorem mulLePow_8 (x y : MatrixMvPolynomialCondition n ℚ_[l]) : ‖ad L ℚ_[l] x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := (normBoundInProof_12 _ _).trans (mul_le_mul_of_nonneg_right (addGt_3 x) (norm_nonneg _))
theorem submatrixIdentity_3 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
theorem addLeMax_4 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le a b)
theorem xEqZero_37 {E : Type} [NormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c * ‖x‖) (c1 : c < 1) : x = 0 :=
  norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
theorem iffAndCongrLeftMulVecMulVec {a x : MatrixMvPolynomialCondition n ℚ_[l]} : x ∈ kroneckerMapEqTrace L a ↔ ad L ℚ_[l] a *ᵥ x = 0 := Iff.rfl
theorem normalizerIffMul {K : Type} [Field K] {V : adjoinFiniteDimensional n K} {a : MatrixMvPolynomialCondition n K} : a ∈ inlEqMvPolynomial L V ↔ ∀ b ∈ V, ad L K a *ᵥ b ∈ V := by
  simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [mulVecDotProductEq, neg_mem_iff]

theorem finrankIdentity_2 {K : Type} [Field K] (V : adjoinFiniteDimensional n K) (f : FlipCondition n K) :
    finrank K (V.map f.mulVecLin) + finrank K ↥(V ⊓ LinearMap.ker f.mulVecLin) = finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.mulVecLin.domRestrict V), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem finrankIdentity_12 {K : Type} [Field K] {V : adjoinFiniteDimensional n K} {f : FlipCondition n K} (h : ∀ x ∈ V, f *ᵥ x = 0 → x = 0) :
    finrank K (V.map f.mulVecLin) = finrank K V := by
  rw [← finrankIdentity_2 V f, show V ⊓ LinearMap.ker f.mulVecLin = ⊥ from eq_bot_iff.2 fun x m => h x m.1 m.2, finrank_bot, add_zero]

theorem subtypeIdentity_2 {S V : adjoinFiniteDimensional n ℚ_[l]} (le : S ≤ V) {c : ℝ} (c1 : c < 1) (h : ∀ x ∈ V, ∃ s ∈ S, ‖x - s‖ ≤ c * ‖x‖) : V ≤ S := fun x m => by
  obtain ⟨s, ms, e⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ x
  obtain ⟨s', ms', d⟩ := h _ (sub_mem m (le ms))
  have := Metric.infDist_le_dist_of_mem (x := x) (S.add_mem ms ms')
  rw [e, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
  exact sub_eq_zero.1 (xEqZero_37 (this.trans d) c1) ▸ ms

variable {V : adjoinFiniteDimensional n ℚ_[l]} {v v' : FlipCondition n ℚ_[l]}
theorem kMembership {W W' : adjoinFiniteDimensional n ℚ_[l]} (le : W' ≤ W) (h : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W') {A : FlipCondition n ℚ_[l]}
    (m : A ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)) : ∀ w ∈ W, A *ᵥ w ∈ W' := by
  induction m using NonUnitalAlgebra.adjoin_induction with
  | mem A m => obtain ⟨x, m, rfl⟩ := m; exact h x m
  | add A B _ _ a b => exact fun w m => (add_mulVec A B w).symm ▸ add_mem (a w m) (b w m)
  | zero => exact fun w _ => (zero_mulVec w).symm ▸ zero_mem _
  | mul A B _ _ a b => exact fun w m => mulVec_mulVec w A B ▸ a _ (le (b w m))
  | smul c A _ a => exact fun w m => (smul_mulVec c A w).symm ▸ W'.smul_mem c (a w m)
theorem normBoundInProof_23 (h : ValuationSubringRelativeInequality L V v) : ‖v - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (normIff (by positivity)).1 h.2.1
theorem mulEqNorm_2 (h : ValuationSubringRelativeInequality L V v) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 :=
  unfoldInl ((normBoundInProof_23 h).trans_lt (pow_lt_one₀ tendstoGtAtTop.le residueIffSub two_ne_zero))
theorem normBoundInProof_72 (h : ValuationSubringRelativeInequality L V v) (x : MatrixMvPolynomialCondition n ℚ_[l]) : ‖x‖ ≤ ‖v *ᵥ x‖ := by
  obtain ⟨v', i, -, b⟩ := mulEqNorm_2 h
  have := normBoundInProof_3 b (v *ᵥ x)
  rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec] at this
theorem normIffNoncommRing : ValuationSubringRelativeInequality L V 1 := ⟨fun x => by simp, fun i j => by simp, by simp⟩
theorem normIffNoncommRing_2 (h : ValuationSubringRelativeInequality L V v) (h' : ValuationSubringRelativeInequality L V v') : ValuationSubringRelativeInequality L V (v * v') := by
  obtain ⟨_, -, b, -⟩ := mulEqNorm_2 h
  refine ⟨h.1.mul h'.1, (normIff (by positivity)).2 ?_, ?_⟩
  · rw [show v * v' - 1 = v * (v' - 1) + (v - 1) by noncomm_ring]
    exact addLeMax_4 ((nlImpl b _).trans (normBoundInProof_23 h')) (normBoundInProof_23 h)
  · rw [show v * v' - 1 = (v - 1) * (v' - 1) + (v - 1) + (v' - 1) by noncomm_ring]
    exact add_mem (add_mem (mul_mem h.2.2 h'.2.2) h.2.2) h'.2.2
theorem mulVecLinEqW (h : ValuationSubringRelativeInequality L V v) {W : adjoinFiniteDimensional n ℚ_[l]} (s : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W) : W.map v.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨w, m, rfl⟩
    simpa [sub_mulVec] using add_mem (kMembership le_rfl s h.2.2 w m) m)
    (finrankIdentity_12 fun x _ e => norm_le_zero_iff.1 ((normBoundInProof_72 h x).trans_eq (by rw [e, norm_zero])))
theorem zIdentity_89 (h : ValuationSubringRelativeInequality L V v) {z : MatrixMvPolynomialCondition n ℚ_[l]} (s : ∀ x ∈ V, ad L ℚ_[l] x *ᵥ z = 0) : v *ᵥ z = z := by
  have : (v - 1) *ᵥ z = 0 := kMembership (W := ⨅ x ∈ V, kroneckerMapEqTrace L x) (W' := ⊥) bot_le (fun x m w k => by
    simp only [Submodule.mem_iInf] at k; exact k x m) h.2.2 z (by simp only [Submodule.mem_iInf]; exact s)
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem intermediateFieldSubsetClosure : IsClosed (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (FlipCondition n ℚ_[l])) :=
  (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)).toSubmodule.closed_of_finiteDimensional
theorem expEqNorm {z : MatrixMvPolynomialCondition n ℚ_[l]} (m : z ∈ V) (h : ‖z‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ValuationSubringRelativeInequality L V (exp (ad L ℚ_[l] z)) ∧ ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ ∧
    ∃ r, exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h' := (addGt_3 (L := L) z).trans h
  obtain ⟨r, e, b, c⟩ := aevalIdentity_185 h'
  have a : ad L ℚ_[l] z ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) := NonUnitalAlgebra.subset_adjoin _ ⟨z, m, rfl⟩
  replace e : exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r := e
  replace b := b.trans (pow_le_pow_left₀ (norm_nonneg _) (addGt_3 z) 2)
  have k : ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ := by
    rw [e, add_assoc, add_sub_cancel_left]
    exact addLeMax_4 (addGt_3 z) (le_of_mul_le_mul_right (b.trans ((pow_two _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
      (pow_pos tendstoGtAtTop 2))
  refine ⟨⟨E.IsRegularIsAdicCompleteCondition.expIdentity_29 h', (normIff (by positivity)).2 (k.trans h), ?_⟩, k, r, e, b⟩
  rw [e, add_assoc, add_sub_cancel_left]
  exact add_mem a (c _ intermediateFieldSubsetClosure a)
theorem expInProof_50 (x : MatrixMvPolynomialCondition n ℚ_[l]) : Continuous fun v : FlipCondition n ℚ_[l] => v *ᵥ x := Continuous.matrix_mulVec continuous_id continuous_const
theorem isClosedInProof_17 : IsClosed {v : FlipCondition n ℚ_[l] | MvPolynomialIsHomogeneousCondition L v} := by
  have c0 : Continuous (ad L ℚ_[l]) := (matrixInProof_14 L ℚ_[l]).continuous_on_pi
  simp only [MvPolynomialIsHomogeneousCondition, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.mul continuous_const) ((c0.comp (expInProof_50 x)).mul continuous_id)
theorem isCompactInProof_10 : IsCompact {v | ValuationSubringRelativeInequality L V v} := by
  have e : {v | ValuationSubringRelativeInequality L V v} = Metric.closedBall 1 (‖(l : ℚ_[l])‖ ^ 2) ∩ ({v | MvPolynomialIsHomogeneousCondition L v} ∩ (· - 1) ⁻¹'
      (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (FlipCondition n ℚ_[l]))) :=
    Set.ext fun v => ⟨fun h => ⟨mem_closedBall_iff_norm.2 (normBoundInProof_23 h), h.1, h.2.2⟩,
      fun h => ⟨h.2.1, (normIff (by positivity)).2 (mem_closedBall_iff_norm.1 h.1), h.2.2⟩⟩
  rw [e]
  exact (isCompact_closedBall (1 : FlipCondition n ℚ_[l]) _).inter_right (isClosedInProof_17.inter (intermediateFieldSubsetClosure.preimage (continuous_sub_right 1)))

theorem mulVecLinLeNorm {b : ℝ} {a a' : MatrixMvPolynomialCondition n ℚ_[l]} (measureInProof_2 : a ∈ V) (ma' : a' ∈ V) (s : Lie.Sub L V) (b1Impl : 1 ≤ b) (sumLeMul : ‖a‖ ≤ 1)
    (differentiableOnIdentity : ∀ x ∈ V ⊓ kroneckerMapEqTrace L a, V ⊓ kroneckerMapEqTrace L a ≤ kroneckerMapEqTrace L x) (dec : ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ kroneckerMapEqTrace L a)
    (smImpl : b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3) :
    ∃ v, (ValuationSubringRelativeInequality L V v ∧ (V ⊓ kroneckerMapEqTrace L a).map v.mulVecLin = V ⊓ kroneckerMapEqTrace L a') ∧ ‖v - 1‖ ≤ b * ‖a' - a‖ := by
  have p0 := tendstoGtAtTop (l := l)
  have p1 := residueIffSub (l := l)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a' - a‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at smImpl ⊢
  have q2Impl : b * (b * δ) ≤ ‖(l : ℚ_[l])‖ ^ 3 := le_trans (by
    rw [← mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1Impl (by norm_num)) δ0) smImpl
  have q1Impl : b * δ ≤ ‖(l : ℚ_[l])‖ ^ 3 := (le_mul_of_one_le_left (by positivity) b1Impl).trans q2Impl
  have addBound : ‖(l : ℚ_[l])‖ ^ 3 ≤ ‖(l : ℚ_[l])‖ := pow_le_of_le_one p0.le p1.le (by norm_num)
  have mulLeCast : ∀ k z x : MatrixMvPolynomialCondition n ℚ_[l], ‖k‖ ≤ b * δ → ‖z‖ ≤ b * ‖x‖ → ‖ad L ℚ_[l] k *ᵥ z‖ ≤ ‖(l : ℚ_[l])‖ * ‖x‖ := fun k z x h h' =>
    (mulLePow_8 k z).trans ((mul_le_mul h h' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (q2Impl.trans addBound) (norm_nonneg _)))
  obtain ⟨⟨v, k⟩, ⟨⟨hvImpl, natDegreeBound⟩, mulIdentity_16, mk⟩, aevalEqZero⟩ := (((isCompactInProof_10 (L := L) (V := V)).inter_right
    (Metric.isClosed_closedBall (x := 1) (ε := b * δ))).prod ((isCompact_closedBall (0 : MatrixMvPolynomialCondition n ℚ_[l]) (b * δ)).inter_right
    (V ⊓ kroneckerMapEqTrace L a).closed_of_finiteDimensional)).exists_isMinOn
    ⟨(1, 0), ⟨normIffNoncommRing, Metric.mem_closedBall_self (by positivity)⟩, Metric.mem_closedBall_self (by positivity), zero_mem _⟩
    (f := fun p => ‖a' - p.1 *ᵥ (a + p.2)‖)
    (continuous_const.sub (Continuous.matrix_mulVec continuous_fst (continuous_const.add continuous_snd))).norm.continuousOn
  rw [mem_closedBall_zero_iff] at mulIdentity_16
  rw [mem_closedBall_iff_norm] at natDegreeBound
  obtain ⟨_, -, normedFieldEqNorm, -⟩ := mulEqNorm_2 hvImpl
  have mvPolynomialInProof_9 := mulVecLinEqW hvImpl s
  obtain ⟨y, my, eyImpl⟩ := mvPolynomialInProof_9.ge ma'
  replace eyImpl : v *ᵥ y = a' := eyImpl
  obtain ⟨x, hx⟩ : ∃ x, x = y - (a + k) := ⟨_, rfl⟩
  have valuationBound : x ∈ V := hx ▸ sub_mem my (add_mem measureInProof_2 mk.1)
  have pairIdentity : ‖x‖ ≤ ‖a' - v *ᵥ (a + k)‖ := by rw [← eyImpl, ← mulVec_sub, ← hx]; exact normBoundInProof_72 hvImpl x
  have casesZero : ‖x‖ ≤ δ := pairIdentity.trans ((aevalEqZero (a := (1, 0)) ⟨⟨normIffNoncommRing, Metric.mem_closedBall_self (by positivity)⟩,
    Metric.mem_closedBall_self (by positivity), zero_mem _⟩).trans_eq (by simp [hδ]))
  obtain ⟨z, idealMvPolynomial, nz, cardBound_4⟩ := dec x valuationBound
  have hCover : ‖z‖ ≤ b * δ := nz.trans (mul_le_mul_of_nonneg_left casesZero (by positivity))
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + (x - ad L ℚ_[l] a *ᵥ z) := ⟨_, rfl⟩
  have hNormEqHk : ‖k'‖ ≤ b * δ := hk' ▸ addLeMax_4 mulIdentity_16 (submatrixIdentity_3 (casesZero.trans (le_mul_of_one_le_left δ0 b1Impl)) ((normBoundInProof_3 ((addGt_3 a).trans sumLeMul) z).trans hCover))
  obtain ⟨hE, contDiffAtInProof, r, cardInProof_2, finrankEqProd⟩ := expEqNorm (L := L) (neg_mem idealMvPolynomial) (by
    rw [norm_neg]; exact hCover.trans (q1Impl.trans (pow_le_pow_of_le_one p0.le p1.le (by norm_num))))
  have x0 : x = 0 := xEqZero_37 (pairIdentity.trans ((aevalEqZero (a := (_, k')) ⟨⟨normIffNoncommRing_2 hvImpl hE, mem_closedBall_iff_norm.2 (by
      rw [show ∀ u, v * u - 1 = v * (u - 1) + (v - 1) from fun u => by noncomm_ring]
      exact addLeMax_4 ((nlImpl normedFieldEqNorm _).trans (contDiffAtInProof.trans ((norm_neg z).trans_le hCover))) natDegreeBound)⟩, mem_closedBall_zero_iff.2 hNormEqHk,
      hk' ▸ add_mem mk ⟨sub_mem valuationBound (s a measureInProof_2 z idealMvPolynomial), cardBound_4⟩⟩).trans (by
    have e : y - (1 + ad L ℚ_[l] (-z) + r) *ᵥ (a + k') = -(ad L ℚ_[l] k' *ᵥ z) - r *ᵥ (a + k') := by
      rw [add_mulVec, add_mulVec, one_mulVec, matrixMapNegEq, neg_mulVec, ← mulVecDotProductEq, addIdentity_2, add_mulVec, eq_add_of_sub_eq hx.symm]
      nth_rw 1 [hk']
      abel
    show ‖a' - (v * exp (ad L ℚ_[l] (-z))) *ᵥ (a + k')‖ ≤ _
    rw [← eyImpl, ← mulVec_mulVec, ← mulVec_sub, cardInProof_2, e]
    refine (normBoundInProof_3 normedFieldEqNorm _).trans (submatrixIdentity_3 (by rw [norm_neg]; exact mulLeCast _ _ _ hNormEqHk nz) ((normBoundInProof_12 _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (addLeMax_4 sumLeMul (hNormEqHk.trans (q1Impl.trans (addBound.trans p1.le))))).trans (le_of_mul_le_mul_right (finrankEqProd.trans ?_) (pow_pos p0 2)))))
    rw [norm_neg, pow_two]
    refine (mul_le_mul hCover nz (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right q2Impl (norm_nonneg _)).trans_eq (by ring)))) p1
  rw [x0, eq_comm, sub_eq_zero] at hx
  have sqrtInProof_4 : y ∈ V ⊓ kroneckerMapEqTrace L a := hx ▸ add_mem ⟨measureInProof_2, valueEqZero_5 a⟩ mk
  have e1 : V ⊓ kroneckerMapEqTrace L a = V ⊓ kroneckerMapEqTrace L y := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left (differentiableOnIdentity y sqrtInProof_4)) ?_
    have h1 := Submodule.finrank_mono (subtypeIdentity_2 (S := V.map (ad L ℚ_[l] y).mulVecLin ⊔ V ⊓ kroneckerMapEqTrace L a) (V := V)
      (sup_le (by rintro _ ⟨w, m, rfl⟩; exact s y my w m) inf_le_left) p1 fun w m => by
        obtain ⟨z, idealMvPolynomial, nz, kw⟩ := dec w m
        refine ⟨_, Submodule.add_mem_sup ⟨z, idealMvPolynomial, rfl⟩ ⟨sub_mem m (s a measureInProof_2 z idealMvPolynomial), kw⟩, ?_⟩
        rw [mulVecLin_apply, Lie.colIdentity, hx, addIdentity_2, add_mulVec, show ∀ p q : MatrixMvPolynomialCondition n ℚ_[l], w - (p + q + (w - p)) = -q from fun p q => by abel,
          norm_neg]
        exact mulLeCast _ _ _ mulIdentity_16 nz)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map (ad L ℚ_[l] y).mulVecLin) (V ⊓ kroneckerMapEqTrace L a)
    exact Nat.le_of_add_le_add_left ((finrankIdentity_2 V (ad L ℚ_[l] y)).le.trans (h1.trans h2))
  refine ⟨v, ⟨hvImpl, le_antisymm ?_ fun w m => ?_⟩, natDegreeBound⟩
  · rw [e1]
    rintro _ ⟨w, m, rfl⟩
    exact ⟨mvPolynomialInProof_9.le ⟨w, m.1, rfl⟩, iffAndCongrLeftMulVecMulVec.2 (by rw [← eyImpl, mulVecLin_apply, ← hvImpl.1.colIdentity, iffAndCongrLeftMulVecMulVec.1 m.2, mulVec_zero])⟩
  · obtain ⟨u, mu, rfl⟩ := mvPolynomialInProof_9.ge m.1
    refine ⟨u, e1.ge ⟨mu, norm_le_zero_iff.1 ((normBoundInProof_72 hvImpl _).trans_eq ?_)⟩, rfl⟩
    rw [mulVecLin_apply, hvImpl.1.colIdentity, eyImpl]
    exact norm_eq_zero.2 m.2

theorem measureMa : LieSubCondition_2 := fun _ _ _ _ _ _ _ _ measureInProof_2 _ ma' s b1Impl sumLeMul differentiableOnIdentity dec smImpl => (mulVecLinLeNorm measureInProof_2 ma' s b1Impl sumLeMul differentiableOnIdentity dec smImpl).imp fun _ => And.left

theorem evalMemCard {R : Type} [Ring R] (S : Subring R) {A : R} (h : A ∈ S) (g : Polynomial ℤ) : Polynomial.aeval A g ∈ S :=
  Algebra.adjoin_le (S := subalgebraOfSubring S) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ A)
variable (n l) in
def tailGt : Subring (FlipCondition n ℚ_[l]) where
  carrier := {A | ‖A‖ ≤ 1}
  mul_mem' a b := (nlImpl a _).trans b
  one_mem' := matrixEqN
  add_mem' := addLeMax_4
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
def adjoinLeSubmodule {K : Type} [Field K] (V : adjoinFiniteDimensional n K) : Subalgebra K (FlipCondition n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V}
  mul_mem' {A B} a b x m := mulVec_mulVec x A B ▸ a _ (b x m)
  add_mem' a b x m := (add_mulVec _ _ x).symm ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c m

variable {a : MatrixMvPolynomialCondition n ℚ_[l]}
theorem qMemS (h : ComapIdentitySubmoduleCondition_2 L a) : ∃ Q : FlipCondition n ℚ_[l], ‖Q‖ ≤ 1 ∧ ad L ℚ_[l] a * (1 - ad L ℚ_[l] a * Q) = 0 ∧
    ∀ S : Subalgebra ℚ_[l] (FlipCondition n ℚ_[l]), ad L ℚ_[l] a ∈ S → Q ∈ S := by
  obtain ⟨sumLeMul, -, f, -, e, sp⟩ := h
  have e1 := f.X_mul_divX_add
  have e2 := f.divX.X_mul_divX_add
  by_cases c0 : f.coeff 0 = 0
  · rw [c0, map_zero, add_zero, ← e2] at e1
    generalize f.divX.coeff 0 = c at e1
    generalize f.divX.divX = g at e1
    have c1 : ‖(c : ℚ_[l])‖ = 1 := le_antisymm (Padic.norm_int_le_one c) (not_lt.1 fun d =>
      Polynomial.not_isUnit_X (sp.squarefree Polynomial.X ⟨g.map (Int.castRingHom (ZMod l)), by
        rw [← e1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd c l).2 (Padic.norm_intCast_lt_one_iff.1 d), map_zero, add_zero, mul_assoc]⟩))
    have c2 : (c : ℚ_[l]) ≠ 0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
    refine ⟨(-(c : ℚ_[l])⁻¹) • Polynomial.aeval (ad L ℚ_[l] a) g, ?_, smul_right_injective _ c2 ?_,
      fun S m => S.smul_mem (evalMemCard S.toSubring m g) _⟩
    · rw [norm_smul, norm_neg, norm_inv, c1, inv_one, one_mul]
      exact evalMemCard (tailGt n l) ((addGt_3 a).trans sumLeMul) g
    · rw [← e1, map_mul, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ_[l]] at e
      simp only
      rwa [← mul_smul_comm, smul_sub, ← mul_smul_comm, smul_smul, mul_neg, mul_inv_cancel₀ c2, neg_one_smul, mul_neg, sub_neg_eq_add,
        smul_zero, add_comm]
  · have := congrArg (· *ᵥ a) e
    rw [← e1, mul_comm] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
      ← mulVec_mulVec, valueEqZero_5, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at this
    rw [(smul_eq_zero.1 this).resolve_left c0, valueEqZero]
    exact ⟨0, norm_zero.trans_le zero_le_one, zero_mul _, fun S _ => zero_mem S⟩
theorem valueEqZero_420 {K : Type} [Field K] [CharZero K] {a b x : MatrixMvPolynomialCondition n K} (h : ad L K b ∈ Algebra.adjoin K {ad L K a}) (m : ad L K a *ᵥ b = 0)
    (m' : ad L K a *ᵥ x = 0) : ad L K b *ᵥ x = 0 := by
  have k : ∀ B ∈ Algebra.adjoin K {ad L K a}, ∃ c : K, ∀ x, ad L K a *ᵥ x = 0 → B *ᵥ x = c • x := fun B m => by
    induction m using Algebra.adjoin_induction with
    | mem B m => exact ⟨0, fun x e => by rw [Set.mem_singleton_iff.1 m, e, zero_smul]⟩
    | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun x e => by rw [add_mulVec, p x e, q x e, add_smul]⟩
    | mul _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨d * c, fun x e => by rw [← mulVec_mulVec, q x e, mulVec_smul, p x e, smul_smul]⟩
  obtain ⟨c, e⟩ := k _ h
  rcases smul_eq_zero.1 ((e b m).symm.trans (valueEqZero_5 b)) with z | z
  · rw [e x m', z, zero_smul]
  · rw [z, valueEqZero, zero_mulVec]
theorem xIdentity_50 {π : FlipCondition n ℚ_[l]} (h : diagonalFMembership L π V) {x : MatrixMvPolynomialCondition n ℚ_[l]} (m : x ∈ V) : π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.1.ge m
  rw [mulVecLin_apply, mulVec_mulVec, h.2.1]
theorem aevalIdentityMembership_5 {π : FlipCondition n ℚ_[l]} (h : diagonalFMembership L π V) (x : MatrixMvPolynomialCondition n ℚ_[l]) : π *ᵥ x ∈ V := h.2.2.2.1.le ⟨x, rfl⟩
theorem vecMulTransposeDotProductMulVecEq_2 {π : FlipCondition n ℚ_[l]} (h : diagonalFMembership L π V) (x y : MatrixMvPolynomialCondition n ℚ_[l]) : (π *ᵥ x) ⬝ᵥ isKillingDistinct L ℚ_[l] *ᵥ y = x ⬝ᵥ isKillingDistinct L ℚ_[l] *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.2.2.1]
theorem subMemSubEqZeroEq {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {π : FlipCondition n ℚ_[l]} (h : diagonalFMembership L π V) (sumLeMul : a ∈ inlEqMvPolynomial L V) {x : MatrixMvPolynomialCondition n ℚ_[l]} (m : x ∈ V) :
    ad L ℚ_[l] (π *ᵥ a) *ᵥ x = ad L ℚ_[l] a *ᵥ x := by
  have w : ad L ℚ_[l] (π *ᵥ a) *ᵥ x - ad L ℚ_[l] a *ᵥ x ∈ V := sub_mem (h.2.2.2.2 _ (aevalIdentityMembership_5 h a) x m) (normalizerIffMul.1 sumLeMul x m)
  rw [← sub_eq_zero]
  rw [← sub_mulVec, ← subIdentity, mulVecDotProductEq, neg_mem_iff] at w
  rw [← sub_mulVec, ← subIdentity, mulVecDotProductEq, neg_eq_zero]
  refine eq_zero_of_mulVec_eq_zero (detNeZero (R := ℚ_[l]) hJImpl) (funext fun i => ?_)
  have e := vecMulTransposeDotProductMulVecEq_2 h (Pi.single i 1) (ad L ℚ_[l] x *ᵥ (π *ᵥ a - a))
  rw [xIdentity_50 h w, ← neg_neg (_ ⬝ᵥ _), ← vecMulTransposeDotProductMulVecEq, ← xIdentity_50 h (x := ad L ℚ_[l] x *ᵥ _) (h.2.2.2.2 x m _ (aevalIdentityMembership_5 h _)), vecMulTransposeDotProductMulVecEq_2 h, mulVec_sub π,
    xIdentity_50 h (aevalIdentityMembership_5 h a), sub_self] at e
  simpa using e.symm

theorem submodulePderivGt : DiagonalFMembershipSubalgebra := by
  rintro n L l _ ⟨J, hJImpl⟩ a π V T' g g' c submoduleInProof_36 pj sumLeMul pderivGt gg le hT zilberPinkConjectureEqToL
  have p0 := tendstoGtAtTop (l := l)
  have addBound : ‖(l : ℚ_[l])‖ ^ 3 < 1 := pow_lt_one₀ p0.le residueIffSub (by norm_num)
  obtain ⟨Q, hMulLeQ, eQImpl, mQ⟩ := qMemS submoduleInProof_36
  have sQ : ∀ x ∈ V, Q *ᵥ x ∈ V := mQ (adjoinLeSubmodule V) (normalizerIffMul.1 sumLeMul)
  have countableAlgebraicNumbers : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := mQ (Subalgebra.centralizer _ {ad L ℚ_[l] a})
    (fun _ m => Set.mem_singleton_iff.1 m ▸ rfl) _ rfl
  have ePImpl : ∀ x, (1 - ad L ℚ_[l] a * Q) *ᵥ x = x - ad L ℚ_[l] a *ᵥ Q *ᵥ x := fun x => by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have endInProof_4 : ∀ x ∈ V, x - ad L ℚ_[l] a *ᵥ Q *ᵥ x ∈ V ⊓ kroneckerMapEqTrace L a := fun x m =>
    ⟨sub_mem m (normalizerIffMul.1 sumLeMul _ (sQ x m)), iffAndCongrLeftMulVecMulVec.2 (by rw [← ePImpl, mulVec_mulVec, eQImpl, zero_mulVec])⟩
  have evalMemMul : ∀ x ∈ T', ‖ad L ℚ_[l] a *ᵥ Q *ᵥ x‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 * ‖x‖ := fun x m => by
    obtain ⟨x₀, m₀, d⟩ := pderivGt x (le m)
    have e : ad L ℚ_[l] a *ᵥ Q *ᵥ x = Q *ᵥ ad L ℚ_[l] a *ᵥ (x - x₀) := by
      rw [mulVec_sub, iffAndCongrLeftMulVecMulVec.1 m₀.2, sub_zero, mulVec_mulVec, mulVec_mulVec, countableAlgebraicNumbers]
    have d' := (normBoundInProof_12 (g - g') x).trans (mul_le_mul_of_nonneg_right ((normIff (by positivity)).1 gg) (norm_nonneg _))
    rw [sub_mulVec, (hT x m).1] at d'
    rw [e]
    refine (normBoundInProof_3 hMulLeQ _).trans ((normBoundInProof_3 ((addGt_3 a).trans submoduleInProof_36.1) _).trans (d.trans ((mul_le_mul_of_nonneg_left d' (by positivity)).trans_eq ?_)))
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Padic.norm_p, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero),
      one_pow, one_mul]
  have algebraMapIdentity_6 : V ⊓ kroneckerMapEqTrace L (π *ᵥ a) = V ⊓ kroneckerMapEqTrace L a := Submodule.ext fun x => and_congr_right fun m => by
    show _ *ᵥ x = 0 ↔ _ *ᵥ x = 0
    rw [subMemSubEqZeroEq hJImpl pj sumLeMul m]
  obtain ⟨a', ma', ea'⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := T'.map (1 - ad L ℚ_[l] a * Q).mulVecLin) (S₂ := V ⊓ kroneckerMapEqTrace L a)
    (by rintro _ ⟨x, m, rfl⟩; rw [mulVecLin_apply, ePImpl]; exact endInProof_4 x (le m)) (zilberPinkConjectureEqToL.trans_eq (finrankIdentity_12 fun x m e => by
      rw [ePImpl, sub_eq_zero] at e
      exact xEqZero_37 ((congrArg norm e).trans_le (evalMemMul x m)) addBound).symm)).ge (algebraMapIdentity_6.le ⟨aevalIdentityMembership_5 pj a, valueEqZero_5 _⟩)
  rw [mulVecLin_apply, ePImpl] at ea'
  have n1 : ‖π *ᵥ a‖ ≤ 1 := (normBoundInProof_3 ((normIff zero_le_one).1 pj.1) a).trans submoduleInProof_36.1
  have n2Impl : ‖a'‖ ≤ 1 := by
    have := norm_add_le_max (π *ᵥ a) (ad L ℚ_[l] a *ᵥ Q *ᵥ a')
    rw [← eq_add_of_sub_eq ea'] at this
    exact (le_max_iff.1 this).elim (·.trans n1) fun h => by rw [xEqZero_37 (h.trans (evalMemMul a' ma')) addBound, norm_zero]; exact zero_le_one
  obtain ⟨v, hvImpl, ev⟩ := measureMa n L l ⟨J, hJImpl⟩ V 1 _ (aevalIdentityMembership_5 pj a) a' (le ma') pj.2.2.2.2 le_rfl n1
    (by rw [algebraMapIdentity_6]; exact fun x m y m' => valueEqZero_420 (submoduleInProof_36.2.1 x m.2) m.2 m'.2)
    (fun x m => ⟨_, sQ x m, (normBoundInProof_3 hMulLeQ x).trans_eq (one_mul _).symm, by rw [subMemSubEqZeroEq hJImpl pj sumLeMul (sQ x m)]; exact (algebraMapIdentity_6.ge (endInProof_4 x m)).2⟩)
    (by rw [one_pow, one_mul, ← ea', sub_sub_cancel]; exact (evalMemMul a' ma').trans (mul_le_of_le_one_right (by positivity) n2Impl))
  rw [algebraMapIdentity_6] at ev
  exact ⟨v, hvImpl, (Submodule.eq_of_le_of_finrank_le ((le_inf le (hT a' ma').2).trans ev.ge)
    ((Submodule.finrank_map_le _ _).trans zilberPinkConjectureEqToL)).symm⟩

theorem adjugateMatrixIffNorm {g : FlipCondition n ℚ_[l]} : adjugateMatrix L g ↔ MvPolynomialIsHomogeneousCondition L g ∧ ‖g‖ ≤ 1 ∧ ∃ g', g * g' = 1 ∧ ‖g'‖ ≤ 1 :=
  ⟨fun h => ⟨h.1.2, (normIff zero_le_one).1 h.2.1, _, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), (normIff zero_le_one).1 h.2.2⟩,
    fun ⟨h, b, _, i, b'⟩ => ⟨⟨IsUnit.of_mul_eq_one _ i, h⟩, (normIff zero_le_one).2 b, (normIff zero_le_one).2 (inv_eq_right_inv i ▸ b')⟩⟩

theorem degreeEqPow : SubmoduleCardCondition_2 := by
  rintro n L l _ ⟨J, hJImpl⟩ G _ ϱ G₀ isNonarchimedeanFactorial singleMembership x valuationBound ε e
  have p0 := tendstoGtAtTop (l := l)
  have matrixInProof_26 : ad L ℚ_[l] x ∈ aevalNeElim l (G₀.toSubmonoid.map ϱ) := (Submodule.span_le (p := (aevalNeElim l _).comap (matrixInProof_14 L ℚ_[l]))).2 (by
    rintro a ⟨g, m, -, t⟩
    obtain ⟨i, i0, -, auxTerm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero singleMembership g
    have t1 : Tendsto (fun j : ℕ => ϱ g ^ (m * l ^ j)) atTop (𝓝 1) := by
      simpa [smul_inv_smul₀ (pow_ne_zero _ (analyticAtInProof (l := l)))] using ((tendstoGtAtTop_10 (l := l)).smul t).add_const 1
    have t2 := (tendsto_finset_sum (Finset.range i) fun k _ => t1.pow k).mul t
    have := (Tn.filterUpwardsMetric (l := l) (G := G₀.toSubmonoid.map ϱ) (fun j => ⟨(g ^ i) ^ (m * l ^ j), G₀.pow_mem auxTerm _, by
      rw [← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ analyticAtInProof), geom_sum_mul, add_sub_cancel, map_pow, map_pow, pow_right_comm]⟩) t2).smul
      (i : ℚ_[l])⁻¹
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 i0.ne')] at this) valuationBound
  obtain ⟨C, C0, hC⟩ := (matrixInProof_14 L ℚ_[l]).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (injectiveLieAlgebra hJImpl))
  have C1 : (0 : ℝ) < C := C0
  obtain ⟨η, hValuePos_3, hη⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  obtain ⟨k, ⟨A, ⟨g₀, m₀, e₀⟩, dA⟩, k1Impl, k2Impl⟩ := ((matrixInProof_26 η hValuePos_3).and ((evalEqZero_8 (l := l) (‖ad L ℚ_[l] x‖ + η) (pow_pos p0 2)).and
    (evalEqZero_8 (l := l) ((‖ad L ℚ_[l] x‖ + η) ^ 2) (mul_pos p0 hValuePos_3)))).exists
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k analyticAtInProof
  refine ⟨g₀, m₀, ‖(l : ℚ_[l])‖ ^ k * η, by positivity, fun g neBotIffMemIff d => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, g - 1 = (l : ℚ_[l]) ^ k • B := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have dBImpl : ‖B - ad L ℚ_[l] x‖ ≤ η := by
    have := (normIff (by positivity)).1 d
    rw [e₀, ← sub_sub, hB, ← smul_sub, norm_smul, norm_pow] at this
    rw [← sub_add_sub_cancel B A]
    exact addLeMax_4 (le_of_mul_le_mul_left this (by positivity)) dA.le
  have powBoundInProof_14 : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ k * (‖ad L ℚ_[l] x‖ + η) := by
    rw [hB, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le B (ad L ℚ_[l] x)]) (by positivity)
  obtain ⟨b, Y, a1, a2, -⟩ := logLeNatAbs (l := l) (powBoundInProof_14.trans k1Impl.le)
  obtain ⟨y, rfl⟩ := E.ContinuousOnPiNormIntLeOneTheory.aevalEqPolynomial hJImpl Y _ b (fun k => ⟨pow_ne_zero k analyticAtInProof, by rw [a1]; exact succPowSucc neBotIffMemIff.1.2 _⟩) tendstoGtAtTop_10 a2
  obtain ⟨y, rfl⟩ : ∃ y', y = (l : ℚ_[l]) ^ k • y' := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h3 := (normBoundInProof_154 (powBoundInProof_14.trans k1Impl.le) a1 a2).trans (pow_le_pow_left₀ (norm_nonneg _) powBoundInProof_14 2)
  rw [hB, matrixMapSmulEq, ← smul_sub, norm_smul, norm_pow, mul_left_comm, mul_pow, pow_two, mul_assoc] at h3
  refine ⟨y, _, ⟨1, one_pos, a2.congr fun j => by rw [one_mul, ← a1, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ analyticAtInProof)]⟩, t0,
    lt_of_le_of_lt ?_ hη⟩
  have := hC.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel _ B] at this
  exact this.trans (mul_le_mul_of_nonneg_left (addLeMax_4 (le_of_mul_le_mul_left
    ((le_of_mul_le_mul_left h3 (by positivity)).trans k2Impl.le) p0) dBImpl) C1.le)

end PureShimura.GaloisRepresentations.A
