import P.MumfordTateHeights.ThetaValueBounds.AffineHeightEqLogHeight

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds.I
open Matrix Complex OptimalSubvarieties.ThetaGaloisOrbits
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof SubringCondition_5 mulMemOfReal)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} {g r : ℕ}

theorem neIffSubring (a1 : ThetaFunctions.submoduleMatrix_10) (ackBound_3 : ThetaFunctions.CardBallCondition) : MatrixIntermediateFieldCondition_7 := fun ι _ _ E J θ g T ⟨s, _, q⟩ P => by
  by_contra! h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 T.ne
  have k : ∀ y, subringInProof_7 E y θ ≠ 0 := fun y e => hb (by simpa [subringInProof_7, inrNeZero] using congrFun e (b - y))
  refine (ackBound_3 ι E J _ _ ((a1 ι E J).2.1 P θ T.differentiableAtGtTop) ((a1 ι E J).2.1 (-P) θ T.differentiableAtGtTop) fun x => ?_).elim (k _) (k _)
  have := q (x + P) (-(x + -P)) b (-b)
  rw [show (1 / 2 : ℝ) • (x + P + -(x + -P) + b + -b) = P by module, T.even, T.even] at this
  simp only [subringInProof_7, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [subringInProof_7, subringInProof_7, mul_mul_mul_comm, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero _ two_ne_zero))).resolve_right hb)).resolve_right hb, mul_zero]

theorem subgroupEquivNeg (T : intermediateFieldInProof E J θ) (y p : ι → ℝ) : subringInProof_7 E (-y) θ (-p) = subringInProof_7 E y θ p := by
  rw [subringInProof_7, subringInProof_7, ← neg_add, T.even, subringIdentity, mulVec_neg, neg_dotProduct_neg, subringIdentity]

def mvPolynomialEqDet (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (x : (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ)) : ℂ := subringInProof_7 E x.1 θ x.2.1 * exp (x.2.2 ⬝ᵥ S *ᵥ x.2.2)

theorem cardEqSum (T : intermediateFieldInProof E J θ) (Q : SubringCondition_5 g E θ) (S : Matrix (Fin r) (Fin r) ℂ) : ∃ s : (ι → Fin 2) → ℂ,
    (∀ h, s h ^ 4 = 1) ∧ ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
      2 ^ g * (mvPolynomialEqDet E θ S a * mvPolynomialEqDet E θ S b * mvPolynomialEqDet E θ S c * mvPolynomialEqDet E θ S d) = ∑ h, s h * ThetaFunctions.eeImpl (subringIdentity E (mulMemOfReal h) y.1) *
        (mvPolynomialEqDet E θ S (a + y + (mulMemOfReal h, 0)) * mvPolynomialEqDet E θ S (b + y + (mulMemOfReal h, 0)) * mvPolynomialEqDet E θ S (c + y + (mulMemOfReal h, 0)) *
          mvPolynomialEqDet E θ S (d + y + (mulMemOfReal h, 0))) := by
  obtain ⟨s, s1, q⟩ := Q
  have : ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ ∀ p, subringInProof_7 E (mulMemOfReal h) θ (-p) = z * subringInProof_7 E (mulMemOfReal h) θ p := fun h => by
    obtain ⟨z, z1Impl, e⟩ := traceIdentity_4 T two_pos (fun i => -((h i : ℕ) : ℤ)) fun i => ((h i : ℕ) : ℤ)
    rw [show finrankIdentity 2 (fun i => -((h i : ℕ) : ℤ)) = -mulMemOfReal h from funext fun i => by simp [finrankIdentity, mulMemOfReal, neg_div],
      show finrankIdentity 2 _ = mulMemOfReal h from funext fun i => by simp [finrankIdentity, mulMemOfReal]; ring] at e
    exact ⟨z, z1Impl, fun p => by rw [← subgroupEquivNeg T, neg_neg, e]; rfl⟩
  choose z z1Impl z2Impl using this
  refine ⟨fun h => s h * z h ^ 3, fun h => by
    rw [mul_pow, pow_right_comm, z1Impl]; obtain e | e := s1 h <;> norm_num [e], ?_⟩
  rintro ⟨fa, pa, measureInProof_2⟩ ⟨fb, pb, submoduleInProof_8⟩ ⟨traceEqZero, pc, matrixInProof_8⟩ d ⟨xEqZero, pyImpl, my⟩ e
  obtain rfl : d = (-(fa + fb + traceEqZero + xEqZero + xEqZero), -(pa + pb + pc + pyImpl + pyImpl), -(measureInProof_2 + submoduleInProof_8 + matrixInProof_8 + my + my)) := by
    rw [two_zsmul, add_right_comm, ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  clear e
  obtain ⟨fd, h1⟩ : ∃ x, x = -(fa + fb + traceEqZero + xEqZero + xEqZero) := ⟨_, rfl⟩
  obtain ⟨pd, h2⟩ : ∃ x, x = -(pa + pb + pc + pyImpl + pyImpl) := ⟨_, rfl⟩
  have := q (pa + fa) (-(pb + fb)) (-(pc + traceEqZero)) (-(pd + fd))
  rw [T.even, T.even, T.even,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) + -(pc + traceEqZero) + -(pd + fd)) = pa + pyImpl + (fa + xEqZero) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) - -(pc + traceEqZero) - -(pd + fd)) = -(pb + pyImpl + (fb + xEqZero)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) + -(pc + traceEqZero) - -(pd + fd)) = -(pc + pyImpl + (traceEqZero + xEqZero)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) - -(pc + traceEqZero) + -(pd + fd)) = -(pd + pyImpl + (fd + xEqZero)) by
      rw [h1, h2]; module] at this
  simp only [z2Impl] at this
  simp only [mvPolynomialEqDet, Prod.mk_add_mk, add_zero, ← h1, ← h2, subringInProof_7, ThetaFunctions.eeImpl, add_assoc (_ + pyImpl),
    show ∀ a b x : ℂ, exp a * x * exp b = exp (a + b) * x from fun a b x => by rw [exp_add]; ring] at this ⊢
  rw [show ∀ x a b c d a' b' c' d' : ℂ, x * (a * a' * (b * b') * (c * c') * (d * d')) =
    a * b * c * d * (x * (a' * b' * c' * d')) by intros; ring, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show ∀ x s z a b c d a' b' c' d' : ℂ, x * (s * (a * a' * (z * (b * b')) * (z * (c * c')) * (z * (d * d')))) =
    x * a * b * c * d * (s * z ^ 3 * (a' * b' * c' * d')) by intros; ring,
    show ∀ x s a b c d a' b' c' d' : ℂ, s * x * (a * a' * (b * b') * (c * c') * (d * d')) =
    x * a * b * c * d * (s * (a' * b' * c' * d')) by intros; ring]
  simp only [← exp_add, h1, h2, subringIdentity, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct, dotProduct_neg,
    neg_dotProduct]
  congr 2
  push_cast
  ring

theorem infinitePlaceLeLogHeight {Γ α : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t b} (p : MatrixSubmoduleArithmeticAction ν t) {f : α → ℂ}
    (h : ∀ i, ν (f i) ≤ b) (s : Finset α) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact (p.2 _ _).trans (mul_le_mul' le_rfl (max_le ((h i).trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' p.1 _))) ih))

theorem subIsSymm : numberFieldInProof := fun ι _ _ E J θ g H n r v S c₀ T Q nz H0 n0 h0 Γ _ ν t p => by
  intro ψ
  obtain ⟨s, s1, q⟩ := cardEqSum T Q S
  have inlInr_2 : 0 < 4 * H * n := by positivity
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  let em : (ι → ℤ) × (Fin r → ℤ) →+ (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ) := AddMonoidHom.mk'
    (fun a => (finrankIdentity (4 * H * n) a.1, v *ᵥ toSubmoduleInProof a.2, fun j => (a.2 j : ℂ))) fun a b => Prod.ext (finrankIdentityIdentity_3 _ _ _) (Prod.ext
      ((congrArg (v *ᵥ ·) (funext fun j => Int.cast_add _ _)).trans (mulVec_add v (toSubmoduleInProof a.2) (toSubmoduleInProof b.2))) (funext fun j => Int.cast_add _ _))
  have j1Impl : ∀ m, em ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) = (finrankIdentity (4 * H) m, 0) := fun m =>
    Prod.ext ((congrArg (finrankIdentity · (n • m)) (mul_comm _ n)).trans (finrankIdentityIdentity n0 _ m)) (Prod.ext ((congrArg (v *ᵥ ·) (funext fun j => by simp [toSubmoduleInProof])).trans
      (mulVec_zero _)) (funext fun j => by simp [em]))
  have j2Impl : ∀ h : ι → Fin 2, finrankIdentity (4 * H) ((2 * H : ℤ) • fun i => ((h i : ℕ) : ℤ)) = mulMemOfReal h := fun h => funext fun i => by
    have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H0.ne'
    simp only [finrankIdentity, mulMemOfReal, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hValuationSubringGtPowerSeries : ∀ c : ι → Fin (4 * H), ((fun i => ((n * c i : ℕ) : ℤ), 0) : (ι → ℤ) × (Fin r → ℤ)) =
      (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) fun i => ((c i : ℕ) : ℤ) := fun c =>
    Prod.ext (funext fun i => by simp) (by simp)
  have u1 : ∀ a, unitsEqMul_2 E θ (4 * H * n) v S a = mvPolynomialEqDet E θ S (em a) := fun _ => rfl
  have primrecGtUnpair : ∀ a m, ∃ c, ν (unitsEqMul_2 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)) =
      ν (unitsEqMul_2 E θ (4 * H * n) v S (a + (fun i => ((n * (c : ι → Fin (4 * H)) i : ℕ) : ℤ), 0))) := fun a m => by
    have M1Impl : (0 : ℤ) < (4 * H : ℕ) := by positivity
    obtain ⟨z, z1Impl, e⟩ := traceIdentity_4 T inlInr_2 (a.1 + n • m) fun i => -(m i / (4 * H : ℕ))
    refine ⟨fun i => ⟨(m i % (4 * H : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ M1Impl.ne')).2
      (Int.emod_lt_of_pos _ M1Impl)⟩, ?_⟩
    simp only [unitsEqMul_2, AddMonoidHom.smul_apply, AddMonoidHom.inl_apply, Prod.smul_mk, smul_zero, Prod.fst_add,
      Prod.snd_add, e, Pi.smul_apply, smul_eq_mul, map_mul, oneIdentity_103 ν (by positivity) z1Impl, one_mul]
    congr 4
    ext i
    change a.1 i + n * m i + (4 * H * n : ℕ) * -(m i / (4 * H : ℕ)) = a.1 i + (n * (m i % (4 * H : ℕ)).toNat : ℕ)
    rw [Nat.cast_mul n, Int.toNat_of_nonneg (Int.emod_nonneg _ M1Impl.ne'), Nat.cast_mul _ n, Int.emod_def]
    ring
  have wittVector : ∀ c : ι → Fin (4 * H), unitsEqMul_2 E θ (4 * H * n) v S (0 + (fun i => ((n * c i : ℕ) : ℤ), 0)) =
      isAlgClosedIsLocalRing E θ (4 * H) 0 c := fun c => by rw [zero_add, u1, hValuationSubringGtPowerSeries, j1Impl]; simp [mvPolynomialEqDet, isAlgClosedIsLocalRing]
  have u4 : ∀ a, ∃ m, unitsEqMul_2 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) ((2 * H : ℤ) • m)) ≠ 0 :=
    fun a => (nz ((em a).2.1 + (em a).1)).elim fun h hh => ⟨_, by
      rw [u1, map_add, j1Impl, j2Impl]
      simpa [mvPolynomialEqDet, subringInProof_7, inrNeZero, add_assoc] using hh⟩
  have le : ∀ a m, ν (unitsEqMul_2 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) /
      isAlgClosedIsLocalRing E θ (4 * H) 0 c₀) ≤ ψ a := fun a m => by
    obtain ⟨c, e⟩ := primrecGtUnpair a m
    rw [map_div₀, e, ← map_div₀]
    exact leCiSupFiniteRangeLe ν (fun c : ι → Fin (4 * H) => unitsEqMul_2 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) /
      isAlgClosedIsLocalRing E θ (4 * H) 0 c₀) c
  refine ⟨⟨⟨one_le_mul_of_one_le_of_one_le (one_le_pow_of_one_le' p.1 _) (one_le_pow_of_one_le'
    ((map_one ν).ge.trans (leCiSupFiniteRangeLe ν ![1, 1 / 2] 0)) _), le_trans (by simp [rtImpl, h0]) (leCiSupFiniteRangeLe ν _ (c₀, c₀))⟩,
    fun a => by simp only [u1, map_neg, mvPolynomialEqDet, Prod.fst_neg, Prod.snd_neg, subgroupEquivNeg T, mulVec_neg, neg_dotProduct_neg],
    fun a b c d y e => ?_, le, fun a => (existsMatrix_10 ν _ : ∃ c : ι → Fin (4 * H), ψ a = _).elim fun c e => ⟨_, by rw [← hValuationSubringGtPowerSeries c]; exact e.symm⟩,
    logBound_23 fun c => wittVector c ▸ leCiSupFiniteRangeLe ν (rtImpl _) (c, c₀), fun m => ?_⟩, fun a => (u4 a).elim fun m h =>
      ((zero_lt_iff.2 ((map_ne_zero ν).2 (div_ne_zero h h0))).trans_le (le a _)).ne'⟩
  · have := q (em a) (em b) (em c) (em d) (em y) (by simpa only [map_add, map_zsmul, map_zero] using congrArg em e)
    obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => ν (mvPolynomialEqDet E θ S (em a + em y + (mulMemOfReal h, 0)) *
      mvPolynomialEqDet E θ S (em b + em y + (mulMemOfReal h, 0)) * mvPolynomialEqDet E θ S (em c + em y + (mulMemOfReal h, 0)) *
        mvPolynomialEqDet E θ S (em d + em y + (mulMemOfReal h, 0)))) Finset.univ_nonempty
    refine ⟨fun i => ((h i : ℕ) : ℤ), ?_⟩
    simp only [← map_zsmul, u1, map_add, j1Impl, j2Impl, map_div₀, div_mul_div_comm, ← map_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero g two_ne_zero)).2 this, map_mul, mul_right_comm, mul_comm, ← inv_pow,
      map_pow, ← one_div]
    refine mul_le_mul' ((infinitePlaceLeLogHeight p (fun h => ?_) _).trans_eq (congrArg (t ^ · * _) (by simp)))
      (pow_le_pow_left' (leCiSupFiniteRangeLe ν ![1, 1 / 2] 1) g)
    have r1 := ThetaFunctions.D.subringIdentityEqOne_2 E one_pos inlInr_2 (fun i => ((h i : ℕ) : ℤ)) y.1
    rw [show subringIdentity E (finrankIdentity 1 _) _ / 2 = subringIdentity E (mulMemOfReal h) (em y).1 by
      simp [subringIdentity, finrankIdentity, mulMemOfReal, dotProduct, Finset.sum_div, em, div_mul_eq_mul_div]] at r1
    rw [map_mul, map_mul, oneIdentity_103 ν four_ne_zero (s1 h), oneIdentity_103 ν (by positivity) r1, one_mul, one_mul]
    exact hm h (Finset.mem_univ _)
  · obtain ⟨m', h⟩ := u4 ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)
    obtain ⟨c, e⟩ := primrecGtUnpair 0 (m + (2 : ℤ) • (H : ℤ) • m')
    rw [← map_add, mul_smul, ← map_ne_zero ν] at h
    rw [zero_add, wittVector] at e
    refine ⟨(H : ℤ) • m', le_trans ?_ (mul_le_mul' (leCiSupFiniteRangeLe ν _ (c₀, c)) le_rfl)⟩
    rw [rtImpl, map_div₀, map_div₀, ← e, div_mul_div_cancel₀ h, div_self ((map_ne_zero ν).2 h0)]

end OptimalSubvarieties.ThetaValueBounds.I
