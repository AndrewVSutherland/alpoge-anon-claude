import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import P.ExplicitAbelianVarieties.ThetaFunctions.Matrix

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

theorem hasSumInProof_3 {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b,
    f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem valueEqZero_1424 {α d : Type} [Fintype d] {κ : α → d →
    ℤ} (i : Function.Injective κ) {B : α → ℂ}
    (h : ∀ u : d → ℝ, HasSum (fun a => B a * expInProof_3 (2 * ∑ s, κ a s * u s)) 0) (a : α) :
      B a = 0 := by
  classical
  have s : Summable fun a => ‖B a‖ := by simpa [expEqOne] using (h 0).summable.norm
  have S : Summable fun a => B a • UnitAddTorus.mFourier (κ a) :=
    .of_norm (by simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using s)
  have z : ∑' a, B a • UnitAddTorus.mFourier (κ a) = 0 := by
    ext x
    choose u hu using fun s => QuotientAddGroup.mk_surjective (x s)
    obtain rfl : x = fun s => (u s : UnitAddCircle) := funext fun s => (hu s).symm
    refine (ContinuousMap.hasSum_apply S.hasSum _).unique ?_
    refine hasSumInProof_3 (h u) fun a => ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      fourier_coe_apply,
      Complex.ofReal_sum, Finset.mul_sum, expIdentity_31]
    refine congrArg _ (Finset.prod_congr rfl fun s _ => ?_)
    rw [expInProof_3]
    congr 1
    push_cast
    ring
  obtain ⟨L, hL⟩ : ∃ L : C(UnitAddTorus d, ℂ) →L[ℂ] _, ∀ k, L (UnitAddTorus.mFourier k) =
    UnitAddTorus.mFourierLp 2 k := ⟨_, fun _ => rfl⟩
  have := (innerSL ℂ (UnitAddTorus.mFourierLp 2 (κ a))).hasSum (L.hasSum (z ▸ S.hasSum))
  simp only [map_smul, hL, map_zero, innerSL_apply_apply,
    orthonormal_iff_ite.1 UnitAddTorus.orthonormal_mFourier,
    i.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  refine (hasSum_ite_eq a (B a)).unique (hasSumInProof_3 this fun b => ?_)
  by_cases e : b = a
  · simp [e]
  · simp [e, Ne.symm e]

theorem prodGt_68 {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j,
    HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine hasSumInProof_3 this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem sumGt_64 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : IsSymmPosDefCondition Ω) (b : FactorialCarrier (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => expInProof_3 (1 / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      expInProof_3 ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2))
        (expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 b))) := by
  obtain ⟨c, c₀, hc⟩ := sumBound_14 h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (expGt_3.mul_left _) fun l =>
    normLeExp_2 (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by
      simpa using (half_pos c₀).le) (z := explicitBounds_3 Ω (explicitBounds_6 (explicitBounds_9 b)))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine hasSumInProof_3
    (s.hasSum.mul_left (expInProof_3 (explicitBounds_5 (explicitBounds_6 (explicitBounds_9 b)).1 ⬝ᵥ explicitBounds_3
    Ω (explicitBounds_6 (explicitBounds_9 b))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), expInProof_3 t ^ k = expInProof_3 (k * t) := fun t k => by
    rw [expInProof_3, expInProof_3, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← expIdentity_4, ← expIdentity_4]
  congr 1
  have e₁ : explicitBounds_5 (explicitBounds_6 (explicitBounds_9 b)).1 = (r : ℂ)⁻¹ • fun i =>
    (b.1 i : ℂ) := funext fun i => by
    simp [explicitBounds_5, explicitBounds_6, explicitBounds_9, div_eq_inv_mul]
  have e₂ : explicitBounds_5 (explicitBounds_6 (explicitBounds_9 b)).2 = (r : ℂ)⁻¹ • fun i =>
    (b.2 i : ℂ) := funext fun i => by
    simp [explicitBounds_5, explicitBounds_6, explicitBounds_9, div_eq_inv_mul]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [explicitBounds_3, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul,
    dotProductMulVecDotProductCommEq h.1 u w, two_smul]
  field_simp
  ring

theorem sumGt_67 {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : IsSymmPosDefCondition Ω) (m : Fin l → FactorialCarrier (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M * expInProof_3 ((∑ i, ∑ i',
      M i i' * Ω i i') / r ^ 2))
      (∏ j, expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 (m j)))) := by
  refine hasSumInProof_3 ((prodGt_68 fun j =>
    sumGt_64 z h (m j)).tsum_fiberwise (explicitBoundsCompletionCondition m)) fun M => ?_
  have e : explicitBoundsCompletionCondition m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l =>
    Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | explicitBoundsCompletionCondition m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq,
      iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, explicitBoundsCompletionCondition m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun i => explicitBoundsCompletionCondition m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j,
    (expInProof_3 (1 / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    expInProof_3 ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') /
      r ^ 2))) e).symm
  rw [piFinsetIcc_3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f k => ?_
  rw [← (Finset.mem_filter.1 k).2, Finset.prod_mul_distrib, ← expIdentity_31, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih =>
      rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (expNeZero _), ih]
  · congr 2
    simp only [explicitBoundsCompletionCondition, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem sumIff_8 {g r l : ℕ} (z : r ≠ 0) (x : (Fin l → FactorialCarrier (Fin g) r) →
    ℂ) :
    (∀ Ω, IsSymmPosDefCondition Ω → ∑ m, x m * ∏ j,
      expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 (m j))) = 0) ↔
      ∀ M, ∑ m, x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M = 0 := by
  have H : ∀ Ω, IsSymmPosDefCondition Ω → HasSum (fun M : Fin g → Fin g → ℤ =>
    (∑ m, x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M) *
      expInProof_3 ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j,
        expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 (m j)))) := fun Ω h => by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (sumGt_67 z h m).mul_left (x m)
  refine ⟨fun a M => ?_, fun a Ω h => (H Ω h).unique (by
    simpa only [a, zero_mul] using hasSum_zero)⟩
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine (mul_eq_zero.1 (valueEqZero_1424 (κ := Function.uncurry) (B := fun M =>
    (∑ m, x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M) *
    expInProof_3 ((∑ i, M i i * Complex.I) / r ^ 2)) Function.uncurry_injective (fun u =>
      ?_) M)).resolve_right (expNeZero _)
  let Ω : Matrix (Fin g) (Fin g) ℂ := .of fun i i' =>
    (if i = i' then Complex.I else 0) + (r ^ 2 * (u (i, i') + u (i', i)) : ℝ)
  have h : IsSymmPosDefCondition Ω := by
    refine ⟨IsSymm.ext fun i j => by simp [Ω, eq_comm, add_comm], ?_⟩
    have : Ω.map Complex.im = 1 := by
      ext i j
      simp only [Ω, map_apply, of_apply, Complex.add_im, Complex.ofReal_im, one_apply]
      split_ifs <;> simp
    rw [this]
    exact PosDef.one
  convert a Ω h ▸ H Ω h using 2 with M
  by_cases y : ∀ i i', M i i' = M i' i
  · rw [mul_assoc, ← expIdentity_4]
    congr 2
    have : ∑ i, ∑ i', (M i i' : ℂ) * u (i', i) = ∑ i, ∑ i', (M i i' : ℂ) * u (i, i') := by
      rw [Finset.sum_comm]
      simp only [y _ _]
    simp only [Ω, of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ,
      ite_true, Fintype.sum_prod_type, Function.uncurry_apply_pair, Complex.ofReal_add,
        Complex.ofReal_mul,
      mul_left_comm _ ((r ^ 2 : ℝ) : ℂ), ← Finset.mul_sum, this]
    push_cast
    generalize ∑ x, (M x x : ℂ) * Complex.I = t
    field_simp
    ring
  · have : ∀ m : Fin l → FactorialCarrier (Fin g) r, piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M = 0 := fun m =>
      Finset.sum_eq_zero fun f k => absurd (fun i i' => by
        rw [← (Finset.mem_filter.1 k).2]
        exact Finset.sum_congr rfl fun j _ => mul_comm ..) y
    simp only [this, mul_zero, Finset.sum_const_zero, zero_mul]

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem matrixIdentity_646 (Ω : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (Ω + t • 1).map Complex.im = Ω.map Complex.im + t.im • 1 := by
  ext i j
  by_cases e : i = j <;> simp [e, one_apply]

theorem isSymmOneSmul_3 (s : IsSymmPosDefCondition Ω) {t : ℂ} (k : 0 ≤ t.im) :
    IsSymmPosDefCondition (Ω + t • 1) :=
  ⟨s.1.add (isSymm_one.smul t), by
    rw [matrixIdentity_646]; exact s.2.add_posSemidef (PosSemidef.one.smul k)⟩

theorem DiffContOnClMetricCondition.mul {N N' : ℕ} {h h' : Matrix (Fin g) (Fin g) ℂ →
    ℂ} (a : DiffContOnClMetricCondition r N h) (b : DiffContOnClMetricCondition r N' h') :
    DiffContOnClMetricCondition r (N + N') (h * h') := fun Ω s => by
  obtain ⟨φ, p, q⟩ := a Ω s
  obtain ⟨φ', p', q'⟩ := b Ω s
  exact ⟨_, p.smul p', fun t k => by rw [Pi.mul_apply, q t k, q' t k, smul_eq_mul, pow_add]; ring⟩

theorem sumGt_41 (z : r ≠ 0) {l N : ℕ} {x : (Fin l → FactorialCarrier (Fin g) r) → ℂ}
    (h : ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat < N → ∑ m,
      x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M = 0) :
    DiffContOnClMetricCondition r N fun Ω => ∑ m, x m * ∏ j, expExplicitBounds r Ω (m j) := fun Ω s => by
  have H : ∀ Ω, IsSymmPosDefCondition Ω → HasSum (fun M : Fin g → Fin g → ℤ =>
    (∑ m, x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M) *
      expInProof_3 ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, expExplicitBounds r Ω (m j)) :=
        fun Ω h => by
    simpa only [Finset.sum_mul, mul_assoc, expExplicitBounds] using
      hasSum_sum (s := Finset.univ) fun m _ => (sumGt_67 z h m).mul_left (x m)
  have S := (H Ω s).summable.norm
  have h' : ∀ M : Fin g → Fin g → ℤ, ∑ i, M i i < N → ∑ m,
    x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M = 0 :=
    fun M k => by
      by_cases o : 0 ≤ ∑ i, M i i
      · exact h M (by omega)
      refine Finset.sum_eq_zero fun m _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f e =>
        absurd ?_ o)
      rw [← (Finset.mem_filter.1 e).2]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  replace H := fun (t : ℂ) (k : 0 ≤ t.im) => H _ (isSymmOneSmul_3 s k)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_add, mul_ite,
    mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_div, expIdentity_4,
    ← mul_assoc, ← Finset.sum_mul] at H
  set A := fun M : Fin g → Fin g → ℤ => (∑ m, x m * piFinsetIcc_3 m (expInProof_3 (1 / r ^ 2)) M) *
    expInProof_3 ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2) with hA
  have le : ∀ M, ∀ q ∈ Metric.closedBall (0 : ℂ) 1, ‖A M * q ^ (∑ i, M i i - N).toNat‖ ≤ ‖A M‖ :=
    fun M q k => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by simpa using k))
  refine ⟨fun q => ∑' M, A M * q ^ (∑ i, M i i - N).toNat, .mk_ball
    (Complex.differentiableOn_tsum_of_summable_norm S (fun M => by fun_prop) Metric.isOpen_ball
      fun M q k => le M q (Metric.ball_subset_closedBall k))
    (continuousOn_tsum (fun M => by fun_prop) S le), fun t k => ?_⟩
  beta_reduce
  rw [← (H t k).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun M => ?_
  by_cases o : ∑ i, M i i < N
  · simp only [hA, h' M o, zero_mul, mul_zero]
  rw [mul_left_comm, ← pow_add, ← zpow_natCast (expInProof_3 _),
    show ((N + (∑ i, M i i - N).toNat : ℕ) : ℤ) = ∑ i, M i i by
    omega]
  refine congrArg (A M * ·) ?_
  rw [expInProof_3, expInProof_3, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem DiffContOnClMetricCondition.filterLeDist_2 (z : r ≠ 0) {K N : ℕ} (k : K ≠ 0) {h : Matrix (Fin g) (Fin g) ℂ →
    ℂ} (a : DiffContOnClMetricCondition r N h) {B : ℝ}
    (b : ∀ Ω, ExplicitBoundsCompletionCondition (2 * K) Ω → ‖h Ω‖ ≤ B) (s : ExplicitBoundsCompletionCondition K Ω) :
      ‖h Ω‖ ≤ Real.exp (-(N / (K * r ^ 2))) * B := by
  have K0 : (0 : ℝ) < K := by positivity
  have tendstoGtAtTop : (0 : ℝ) < r := by positivity
  have r1 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ.im = 1 / (2 * K) := ⟨⟨0, _⟩, rfl⟩
  have lb : ∀ t : ℝ, ExplicitBoundsCompletionCondition (2 * K) (Ω + (-τ) • 1 + (t : ℂ) • 1) := fun t => by
    have e : ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ (2 * K : ℕ) * x ⬝ᵥ
        (Ω + (-τ) • 1 + (t : ℂ) • 1).map Complex.im *ᵥ x := fun x => by
      have := s.2 x
      rw [matrixIdentity_646, matrixIdentity_646, Complex.neg_im, hτ, Complex.ofReal_im]
      simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      push_cast
      field_simp
      linarith
    have y := (s.1.1.add (isSymm_one.smul (-τ))).add (isSymm_one.smul (t : ℂ))
    refine ⟨⟨y, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (y.map _)) fun x o => ?_⟩, e⟩
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ (e x)) (Nat.cast_nonneg _)
    exact (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne'
      (mt dotProduct_self_eq_zero.1 o)
  obtain ⟨φ, p, q⟩ :=
    a _ (by simpa using (lb 0).1 : ExplicitBounds.ThetaFunctions.IsSymmPosDefCondition (Ω + (-τ) • 1))
  have n : ‖expInProof_3 (τ / r ^ 2)‖ ≤ Real.exp (-(1 / (K * r ^ 2))) := by
    rw [expIdentity_25, Real.exp_le_exp, neg_le_neg_iff, ← Nat.cast_pow (α := ℂ),
      Complex.div_natCast_im, hτ]
    push_cast
    field_simp
    exact Real.two_le_pi
  have := q τ (by rw [hτ]; positivity)
  rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
  rw [this, norm_mul, norm_pow]
  refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) n N).trans_eq ?_) ?_ (norm_nonneg _) (by
    positivity)
  · rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball p (fun w m => ?_) ?_
  · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at m
    obtain ⟨u, rfl⟩ := (Complex.norm_eq_one_iff _).1 m
    have e : expInProof_3 ((u / Real.pi * r ^ 2 : ℝ) / r ^ 2) = Complex.exp (u * Complex.I) := by
      have : (Real.pi : ℂ) ≠ 0 := by simp
      rw [expInProof_3]
      congr 1
      push_cast
      field_simp
    have := b _ (lb (u / Real.pi * r ^ 2))
    rwa [q _ (by rw [Complex.ofReal_im]), e, norm_mul, norm_pow, m, one_pow, one_mul] at this
  · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact n.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end
