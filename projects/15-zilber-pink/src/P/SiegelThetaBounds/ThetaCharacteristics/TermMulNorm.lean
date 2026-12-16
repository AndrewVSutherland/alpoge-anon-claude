import P.SiegelModularVarieties.LieNormalizers.Term
import P.SiegelThetaBounds.ThetaCharacteristics.ValuationEven
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.InrInlCondition
open Matrix Complex SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas
variable {g : ℕ}

theorem addIdentity_565 {a b c d p a' b' c' d' p' : Fin g → ℂ} (h : a + b + c + d + p + p = 0) (h' : a' + b' + c' + d' + p' + p' = 0) :
    (a + p) ⬝ᵥ (a' + p') + (b + p) ⬝ᵥ (b' + p') + (c + p) ⬝ᵥ (c' + p') + (d + p) ⬝ᵥ (d' + p') =
      a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' + d ⬝ᵥ d' := by
  have e1 := congrArg (· ⬝ᵥ p') h
  have e2 := congrArg (p ⬝ᵥ ·) h'
  simp only [add_dotProduct, dotProduct_add, zero_dotProduct, dotProduct_zero] at e1 e2 ⊢
  linear_combination e1 + e2

theorem expPiMulIEq : ex (1 / 2) = -1 := by
  rw [ex, ← exp_pi_mul_I]; congr 1; ring

theorem inrEqPow_3 (s : Fin g → ℤ) (f : (Fin g → Fin 2) → ℂ) (α : Fin g → Fin 2) (h : ∀ j, s j % 2 = (α j : ℕ)) :
    ∑ m : idealMvPowerSeries_2 g → Fin 2, f (m ∘ .inr) * ex (∑ j, ((m (.inl j) : ℕ) : ℂ) * ((s j - (m (.inr j) : ℕ)) / 2)) = 2 ^ g * f α := by
  have e : ∀ t : Fin g → ℂ, ∑ β : Fin g → Fin 2, ex (∑ j, ((β j : ℕ) : ℂ) * t j) = ∏ j, (1 + ex (t j)) := fun t => by
    have := Fintype.prod_sum fun (j : Fin g) (b : Fin 2) => ex (((b : ℕ) : ℂ) * t j)
    simpa [ex, Finset.mul_sum, exp_sum] using this.symm
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  change ∑ a : Fin g → Fin 2, ∑ β : Fin g → Fin 2, f a * ex (∑ j, ((β j : ℕ) : ℂ) * ((s j - (a j : ℕ)) / 2)) = _
  simp only [← Finset.mul_sum, e]
  rw [Finset.sum_eq_single α (fun a _ ne => ?_) (by simp), mul_comm, Finset.prod_congr (g := fun _ => (2 : ℂ)) rfl fun j _ => ?_]
  · simp
  · obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + (α j : ℕ) := ⟨s j / 2, by have := h j; omega⟩
    rw [mulOneMulRightCancelEq (b := 0) r (by rw [hr]; push_cast; ring), oneIdentity]; norm_num
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + 1 + (a j : ℕ) := ⟨(s j - (a j : ℕ)) / 2, by have := h j; omega⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [mulOneMulRightCancelEq (b := 1 / 2) r (by rw [hr]; push_cast; ring), expPiMulIEq]; norm_num

abbrev hasSumTerm (g : ℕ) := (((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ)) × (Fin g → ℤ)
theorem hasSumGtTerm {τ : Pt g} (h : τ ∈ pNeEval g) (a b c d : idealMvPowerSeries_2 g → ℂ) :
    HasSum (fun n : hasSumTerm g => term τ a n.1.1.1 * term τ b n.1.1.2 * term τ c n.1.2 * term τ d n.2)
      (intermediateFieldInProof_2 τ a * intermediateFieldInProof_2 τ b * intermediateFieldInProof_2 τ c * intermediateFieldInProof_2 τ d) :=
  have s := summableGtTerm h
  have t := fun y => (s y).of_norm.hasSum
  have s2 := (s a).mul_norm (s b)
  have s3Impl := s2.mul_norm (s c)
  (((t a).mul (t b) s2.of_norm).mul (t c) s3Impl.of_norm).mul (t d) (s3Impl.mul_norm (s d)).of_norm

def E (τ : Pt g) (u b a : Fin g → ℂ) : ℂ := u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b + a ⬝ᵥ b / 2

theorem cardEqSum {τ : Pt g} (h : τ ∈ pNeEval g) {a b c d y : idealMvPowerSeries_2 g → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (intermediateFieldInProof_2 τ a * intermediateFieldInProof_2 τ b * intermediateFieldInProof_2 τ c * intermediateFieldInProof_2 τ d) = ∑ m : idealMvPowerSeries_2 g → Fin 2, ex (subringIdentity (J (Fin g) ℤ) y (zeroLocusGt (relIndexIdentity m)) / 2) *
      (intermediateFieldInProof_2 τ (a + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) * intermediateFieldInProof_2 τ (b + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) *
        intermediateFieldInProof_2 τ (c + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) * intermediateFieldInProof_2 τ (d + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m))) := by
  let q : hasSumTerm g → Fin g → ℤ := fun k j => (k.1.1.1 j + k.1.1.2 j + k.1.2 j + k.2 j) / 2
  have lieLeNorm : Function.Involutive fun k : hasSumTerm g => ((((k.1.1.1 - q k, k.1.1.2 - q k), k.1.2 - q k), k.2 - q k) : hasSumTerm g) :=
    fun k => by ext j <;> simp only [q, Pi.sub_apply] <;> omega
  refine ((lieLeNorm.toPerm _).hasSum_iff.2 ((hasSumGtTerm h a b c d).mul_left (2 ^ g))).unique ?_
  refine HasSum.congr_fun (hasSum_sum fun m (_ : m ∈ Finset.univ) => (hasSumGtTerm h (a + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m))
    (b + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) (c + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) (d + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m))).mul_left
      (ex (subringIdentity (J (Fin g) ℤ) y (zeroLocusGt (relIndexIdentity m)) / 2))) ?_
  rintro ⟨⟨⟨k, l⟩, n⟩, o⟩
  have e1 : a ∘ .inl + b ∘ .inl + c ∘ .inl + d ∘ .inl + y ∘ .inl + y ∘ .inl = 0 := congrArg (· ∘ Sum.inl) e
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  let A : (Fin g → Fin 2) → Fin g → ℂ := fun α j => (2 : ℂ)⁻¹ * ((α j : ℕ) : ℤ)
  let F : (Fin g → ℤ) → (idealMvPowerSeries_2 g → ℂ) → (Fin g → ℂ) → ℂ := fun k x A =>
    E τ (zeroLocusGt k - (x ∘ .inr + y ∘ .inr + A)) (x ∘ .inl + y ∘ .inl) (x ∘ .inr + y ∘ .inr + A)
  let α : Fin g → Fin 2 := fun j => ⟨((k + l + n + o) j % 2).toNat, by omega⟩
  have hα : ∀ j, (k + l + n + o) j % 2 = (α j : ℕ) := fun j => by simp only [α]; omega
  refine Eq.trans (congrArg (2 ^ g * ·) ?_) ((inrEqPow_3 (k + l + n + o) (fun α =>
    ex (F k a (A α) + F l b (A α) + F n c (A α) + F o d (A α) - A α ⬝ᵥ y ∘ .inl)) α hα).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_))
  · change term τ a (k - q _) * term τ b (l - q _) * term τ c (n - q _) * term τ d (o - q _) = _
    generalize hq : q (((k, l), n), o) = r
    have u : ∀ (k : Fin g → ℤ) (x : Fin g → ℂ), zeroLocusGt k - (x + y ∘ .inr + A α) = zeroLocusGt (k - r) - x + (zeroLocusGt r - y ∘ .inr - A α) :=
      fun k x => by rw [map_sub]; abel
    have e3Impl : zeroLocusGt (k - r) - a ∘ .inr + (zeroLocusGt (l - r) - b ∘ .inr) + (zeroLocusGt (n - r) - c ∘ .inr) + (zeroLocusGt (o - r) - d ∘ .inr) +
        (zeroLocusGt r - y ∘ .inr - A α) + (zeroLocusGt r - y ∘ .inr - A α) = 0 := by
      funext j
      have x : ((k j + l j + n j + o j : ℤ) : ℂ) = ((2 * r j + (α j : ℕ) : ℤ) : ℂ) := by
        rw [← hα, ← hq]; congr 1; simp only [q, Pi.add_apply]; omega
      have x2Impl := congrFun e2 j
      simp only [A, Pi.add_apply, Pi.sub_apply, matrixMatrixEq, Pi.zero_apply] at x2Impl ⊢
      push_cast at x ⊢
      linear_combination x - x2Impl
    have r1 := addIdentity_565 e3Impl (by simpa only [mulVec_add, mulVec_zero] using congrArg (τ *ᵥ ·) e3Impl)
    have r2 := addIdentity_565 e3Impl e1
    have addBound := addIdentity_565 e2 e1
    have zMod_4 := congrArg (A α ⬝ᵥ ·) e1
    simp only [term, ← addEqMul, F, E, u, mulVec_add, add_dotProduct _ (A α), dotProduct_add (A α), dotProduct_zero] at zMod_4 ⊢
    congr 1
    linear_combination -r1 / 2 - r2 - addBound / 2 - zMod_4 / 2
  · have x1 : ∀ x : idealMvPowerSeries_2 g → ℂ, (x + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) ∘ .inl = x ∘ .inl + y ∘ .inl + A (m ∘ .inl) := fun _ => rfl
    have x2Impl : ∀ x : idealMvPowerSeries_2 g → ℂ, (x + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) ∘ .inr = x ∘ .inr + y ∘ .inr + A (m ∘ .inr) := fun _ => rfl
    have powBoundInProof_2 : subringIdentity (J (Fin g) ℤ) y (zeroLocusGt (relIndexIdentity m)) / 2 = y ∘ .inr ⬝ᵥ A (m ∘ .inl) - A (m ∘ .inr) ⬝ᵥ y ∘ .inl := by
      simp only [subringIdentityEqInl, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Function.comp, matrixMatrixEq, relIndexIdentity]; ring
    have powBoundInProof_8 : ∑ j, ((m (.inl j) : ℕ) : ℂ) * ((((k + l + n + o) j : ℤ) - (m (.inr j) : ℕ)) / 2) =
        (zeroLocusGt k + zeroLocusGt l + zeroLocusGt n + zeroLocusGt o - A (m ∘ .inr) - A (m ∘ .inr)) ⬝ᵥ A (m ∘ .inl) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [A, Function.comp, matrixMatrixEq, Pi.add_apply, Pi.sub_apply]; push_cast; ring
    have r := congrArg (· ⬝ᵥ A (m ∘ .inl)) e2
    simp only [term, ← addEqMul, F, E, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, dotProduct_add _ _ (A (m ∘ .inl)), add_dotProduct _ _ (A (m ∘ .inl)),
      sub_dotProduct _ _ (A (m ∘ .inl)), zero_dotProduct] at r ⊢
    congr 1
    linear_combination r / 2

theorem equivNegEq (τ : Pt g) (y : idealMvPowerSeries_2 g → ℂ) : intermediateFieldInProof_2 τ (-y) = intermediateFieldInProof_2 τ y := by
  rw [intermediateFieldInProof_2, intermediateFieldInProof_2, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ .inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ .inr) := rfl
  simp only [term, e1, e2, Equiv.neg_apply, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]

theorem divEqInvMulAevalIdentityGt (τ : Pt g) (a : LtImpl g) (N : ℚ) : (polynomialMvPolynomial τ fun i => (a i : ℚ) / N) = intermediateFieldInProof_2 τ ((N : ℂ)⁻¹ • zeroLocusGt a) := by
  rw [inrIdentity_2]; congr 1; funext i; simp [matrixMatrixEq, div_eq_inv_mul]
theorem aevalIdentityIdentity_28 (a b : LtImpl g) : subringIdentity (J (Fin g) ℤ) (zeroLocusGt a) (zeroLocusGt b) = aevalIdentity_2 a b := by rw [subringIdentity, matrixIdentity_73, dotProductIsSymmEq, aevalIdentity_2]
theorem addEqAevalIdentity_2 (τ : Pt g) (a n : LtImpl g) {N : ℤ} (h : N ≠ 0) : (polynomialMvPolynomial τ fun i => ((a + N • n) i : ℚ) / N) =
    ex (mvPolynomialPolynomial_3 n / 2 + aevalIdentity_2 n a / (2 * N)) * polynomialMvPolynomial τ fun i => (a i : ℚ) / N := by
  have : (N : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [divEqInvMulAevalIdentityGt, divEqInvMulAevalIdentityGt, map_add, matrixMatrixEq_2, smul_add, Rat.cast_intCast, inv_smul_smul₀ this, intermediateFieldEqAevalIdentity, ThetaGaloisAction.aevalIdentity_3, dotProductIsSymmEq, subringIdentityIdentity_2,
    aevalIdentityIdentity_28, ← addEqMul]
  congr 2
  congr 1
  field_simp

theorem castNeZeroNe_2 : MatrixSubmoduleCondition_2 := by
  intro g h h0 τ hτ
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, submoduleInProof_74 h τ a = intermediateFieldInProof_2 τ ((2 * h : ℂ)⁻¹ • zeroLocusGt a) := fun a => (divEqInvMulAevalIdentityGt τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : LtImpl g, (2 * h : ℂ)⁻¹ • zeroLocusGt (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • zeroLocusGt a + (2 : ℂ)⁻¹ • zeroLocusGt m := fun a m => by
    rw [map_add, matrixMatrixEq_2, smul_add, smul_smul]; congr 2; push_cast; field_simp
  refine ⟨⟨by simp [matrixInProof_49, oneIdentity], fun a b => by simp only [matrixInProof_49, ← addEqMul]; congr 1; push_cast; ring, ?_,
    fun a => by rw [u, u, map_neg, smul_neg, equivNegEq], fun a n => ?_, fun _ => 0, fun a b c d y e => ?_⟩, fun a => ?_⟩
  · rw [matrixInProof_49, ← expPiMulIEq]; congr 1; push_cast; field_simp; norm_num
  · have := addEqAevalIdentity_2 τ a n (N := 2 * h) (by positivity)
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [submoduleInProof_74, this, matrixInProof_49]
    congr 2; push_cast; field_simp; ring
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [cardEqSum hτ (y := (2 * h : ℂ)⁻¹ • zeroLocusGt y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [subringIdentityIdentity, aevalIdentityIdentity_28, matrixInProof_49]; congr 1; push_cast; field_simp; ring
  · by_contra! z
    simp only [u, v] at z
    generalize (2 * h : ℂ)⁻¹ • zeroLocusGt a = x at z
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (intermediateFieldNeZero_7 hτ)
    replace hp : intermediateFieldInProof_2 τ p ≠ 0 := hp
    have analyticAtGtPolynomial := fun p => ((intermediateFieldInProof_46 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
    rcases (analyticAtGtPolynomial (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (analyticAtGtPolynomial p) (fun t _ => by
      have := cardEqSum hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
        (y := -(x + (p + t • -(x + x)))) (by abel)
      rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
      simpa only [z, equivNegEq, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
        pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
    · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
    · exact hp (by simpa using w 0 trivial)

end SiegelModularVarieties.InrInlCondition
