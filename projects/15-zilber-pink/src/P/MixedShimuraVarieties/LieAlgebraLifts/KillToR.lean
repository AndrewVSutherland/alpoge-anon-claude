import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR CoreCondition coefficientNormImpl TendstoFilterCondition ModelSequenceOfBlowupsCondition)
variable {g n : ℕ}
section
variable {R : Type} [Field R] [CharZero R]
omit [CharZero R] in
def ev (x : idealMvPowerSeries_2 g → R) : matrixSymplecticGroup g R →ₗ[R] idealMvPowerSeries_2 g → R := ⟨⟨fun A => A *ᵥ x, fun A B => add_mulVec A B x⟩, fun c A => smul_mulVec c A x⟩

theorem mulEqSubringIdentity_2 (φ : matrixSymplecticGroup g R →ₗ[R] matrixSymplecticGroup g R) (h1 : ∀ A, SubringIsHomogeneousOneData A → SubringIsHomogeneousOneData (φ A))
    (h2 : ∀ A B, SubringIsHomogeneousOneData A → SubringIsHomogeneousOneData B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) {e f w : idealMvPowerSeries_2 g → R} {c : R} (efImpl : subringIdentity e f = 1)
    (c0 : c ≠ 0) (finsuppStrictBound : w ≠ 0) (hw : φ (sNeMass e e) = c • sNeMass w w) : ∃ β : matrixSymplecticGroup g R, (∀ A, SubringIsHomogeneousOneData A → φ A * β = β * A) ∧
      (∀ u, φ (sNeMass u u) = c • sNeMass (β *ᵥ u) (β *ᵥ u)) ∧ ∀ u v, c * subringIdentity (β *ᵥ u) (β *ᵥ v) = subringIdentity u v := by
  have ringHomEqMatrix : subringIdentity f e = -1 := by rw [subringIdentityIdentity_22, efImpl]
  have zzImpl : ∀ r, c • sNeMass r w = 0 → r = 0 := fun r h => rEqZero_4 finsuppStrictBound ((smul_eq_zero.1 h).resolve_left c0)
  have mvPolynomialInProof : ∀ A, SubringIsHomogeneousOneData A → φ (sNeMass (A *ᵥ e) e) = c • sNeMass (φ A *ᵥ w) w := fun A a => by
    have := h2 A _ a (subringIffMapAdd e e)
    rw [mulEqAdd_37 a, hw, mul_smul_comm, smul_mul_assoc, ← smul_sub, mulEqAdd_37 (h1 A a), sq_comm e, sq_comm w, map_add] at this
    linear_combination (norm := module) (2 : R)⁻¹ • this
  have injectiveIdentity : ∀ v, ∃ A, SubringIsHomogeneousOneData A ∧ A *ᵥ e = v := fun v => ⟨-sNeMass v f - (subringIdentity v e / 2) • sNeMass f f,
    (submoduleInProof_150 g R).sub_mem ((submoduleInProof_150 g R).neg_mem (subringIffMapAdd v f)) ((submoduleInProof_150 g R).smul_mem _ (subringIffMapAdd f f)), by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, subringIdentityIdentity_30, subringIdentityIdentity_30, ringHomEqMatrix]; module⟩
  obtain ⟨σ, hσ⟩ := (ev e ∘ₗ (submoduleInProof_150 g R).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨A, a, q⟩ := injectiveIdentity v; ⟨⟨A, a⟩, q⟩)
  obtain ⟨β, K⟩ : ∃ β : matrixSymplecticGroup g R, ∀ A, SubringIsHomogeneousOneData A → φ A *ᵥ w = β *ᵥ A *ᵥ e :=
    ⟨LinearMap.toMatrix' (ev w ∘ₗ φ ∘ₗ (submoduleInProof_150 g R).subtype ∘ₗ σ), fun A a => by
      rw [← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix']
      have := mvPolynomialInProof _ ((submoduleInProof_150 g R).sub_mem a (σ (A *ᵥ e)).2)
      rw [sub_mulVec, show (σ (A *ᵥ e)).1 *ᵥ e = A *ᵥ e from LinearMap.congr_fun hσ _, algebraMapIdentity_165, sub_self, map_zero, map_sub,
        sub_mulVec] at this
      exact sub_eq_zero.1 (zzImpl _ this.symm)⟩
  have S1 : ∀ v, φ (sNeMass v e) = c • sNeMass (β *ᵥ v) w := fun v => by
    obtain ⟨A, a, rfl⟩ := injectiveIdentity v
    rw [mvPolynomialInProof A a, K A a]
  have be : β *ᵥ e = w := sub_eq_zero.1 (zzImpl _ (by rw [algebraMapIdentity_165, smul_sub, ← S1, hw, sub_self]))
  obtain ⟨d, hd⟩ : ∃ d : matrixSymplecticGroup g R → (idealMvPowerSeries_2 g → R) → idealMvPowerSeries_2 g → R, ∀ A v, d A v = φ A *ᵥ β *ᵥ v - β *ᵥ A *ᵥ v := ⟨_, fun _ _ => rfl⟩
  have S2Impl : ∀ A, SubringIsHomogeneousOneData A → ∀ v, φ (sNeMass (A *ᵥ e) v) = c • sNeMass (β *ᵥ A *ᵥ e) (β *ᵥ v) + c • sNeMass (d A v) w := fun A a v => by
    have := h2 A _ a (subringIffMapAdd v e)
    rw [mulEqAdd_37 a, map_add, S1, S1, mul_smul_comm, smul_mul_assoc, ← smul_sub, mulEqAdd_37 (h1 A a), K A a, sq_comm v,
      sq_comm (β *ᵥ v)] at this
    rw [hd, algebraMapIdentity_165]
    linear_combination (norm := module) this
  have a : ∀ A t, SubringIsHomogeneousOneData A → A *ᵥ e = t • e → ∀ v, d A v = 0 := fun A (t : R) a q v => zzImpl _ (by
    have := S2Impl A a v
    rw [q, mulVec_smul, normIdentitySmulMulVecEq, normIdentitySmulMulVecEq, map_smul, sq_comm e, S1, be, sq_comm w] at this
    linear_combination (norm := module) -this)
  have b : ∀ A, SubringIsHomogeneousOneData A → φ A *ᵥ β *ᵥ e = β *ᵥ A *ᵥ e := fun A a => by rw [be, K A a]
  have he : ∀ x, sNeMass x e *ᵥ e = subringIdentity x e • e := fun x => by rw [subringIdentityIdentity_30, subringIdentityEqZero_3, zero_smul, zero_add]
  have st : ∀ x F B v, SubringIsHomogeneousOneData F → F *ᵥ e = x → SubringIsHomogeneousOneData B →
      φ (sNeMass x e) *ᵥ d B v = subringIdentity e (B *ᵥ e) • d F v + subringIdentity e v • d B x + subringIdentity e x • d B v := fun x F B v p q r => by
    have aH : ∀ v, φ (sNeMass x e) *ᵥ β *ᵥ v = β *ᵥ sNeMass x e *ᵥ v := fun v => sub_eq_zero.1 (hd _ v ▸ a _ _ (subringIffMapAdd x e) (he x) v)
    have := a (sNeMass x e * B - B * sNeMass x e + subringIdentity x e • B - subringIdentity e (B *ᵥ e) • F) (subringIdentity x (B *ᵥ e)) ((submoduleInProof_150 g R).sub_mem
      ((submoduleInProof_150 g R).add_mem (transposeSubTransposeMul (subringIffMapAdd x e) r) ((submoduleInProof_150 g R).smul_mem _ r)) ((submoduleInProof_150 g R).smul_mem _ p)) (by
        rw [sub_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, q, subringIdentityIdentity_30,
          mulVec_smul]
        module) v
    rw [hd, map_sub, map_add, map_smul, map_smul, h2 _ _ (subringIffMapAdd x e) r] at this
    simp only [hd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul, aH, subringIdentityIdentity_30,
      b B r, subringIdentityIdentity_22 x e] at this ⊢
    linear_combination (norm := module) this
  have padicIntDistinct : ∀ x, c * subringIdentity (β *ᵥ x) w = subringIdentity x e := fun x => smul_left_injective R finsuppStrictBound (by
    have := K _ (subringIffMapAdd x e)
    rwa [he, mulVec_smul, be, S1, smul_mulVec, subringIdentityIdentity_30, subringIdentityEqZero_3, zero_smul, zero_add, smul_smul] at this)
  have n0 : ∀ B v, SubringIsHomogeneousOneData B → subringIdentity w (d B v) = 0 := fun B v r => by
    obtain ⟨F, p, q⟩ := injectiveIdentity e
    have := st e F B v p q r
    rw [a F 1 p (by rw [q, one_smul]), hd B e, b B r, sub_self, subringIdentityEqZero_3, hw, smul_mulVec, subringIdentityIdentity_30, ← two_smul R, smul_zero, smul_zero,
      zero_smul, add_zero, add_zero] at this
    simpa [c0, finsuppStrictBound] using this
  have kill : ∀ z (k : ℕ), subringIdentity w z = 0 → φ (sNeMass f e) *ᵥ z = (k + 1 : R) • z → z = 0 := fun z k p q => by
    rw [S1, smul_mulVec, subringIdentityIdentity_30, p, zero_smul, zero_add] at q
    have := congrArg (subringIdentity (β *ᵥ f)) q
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, padicIntDistinct, ringHomEqMatrix] at this
    have t : subringIdentity (β *ᵥ f) z = 0 := (mul_eq_zero.1 (by linear_combination -this : (k + 2 : R) * subringIdentity (β *ᵥ f) z = 0)).resolve_left
      (by exact_mod_cast (k + 1).succ_ne_zero)
    rw [t, zero_smul, smul_zero] at q
    exact (smul_eq_zero.1 q.symm).resolve_left (by exact_mod_cast k.succ_ne_zero)
  obtain ⟨F, p, q⟩ := injectiveIdentity f
  have d1 : d F f = 0 := kill _ 2 (n0 _ _ p) (by rw [st f F F f p q p, q, efImpl]; module)
  have d2 : ∀ v, d F v = 0 := fun v => kill _ 1 (n0 _ _ p) (by rw [st f F F v p q p, q, efImpl, d1]; module)
  have d3 : ∀ B, SubringIsHomogeneousOneData B → d B f = 0 := fun B r => kill _ 1 (n0 _ _ r) (by rw [st f F B f p q r, efImpl, d1]; module)
  have mulLePow : ∀ B, SubringIsHomogeneousOneData B → ∀ v, d B v = 0 := fun B r v => kill _ 0 (n0 _ _ r) (by rw [st f F B v p q r, efImpl, d2, d3 B r]; module)
  refine ⟨β, fun A a => normIdentity_5 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← hd, mulLePow A a], fun u => ?_,
    fun u v => smul_left_injective R finsuppStrictBound ?_⟩
  · obtain ⟨A, a, q⟩ := injectiveIdentity u
    have := S2Impl A a u
    rwa [mulLePow A a, q, ← zero_smul R w, normIdentitySmulMulVecEq, zero_smul, smul_zero, add_zero] at this
  · have := mulLePow _ (subringIffMapAdd u e) v
    rw [hd, S1, smul_mulVec, subringIdentityIdentity_30, subringIdentityIdentity_30, mulVec_add, mulVec_smul, mulVec_smul, be, subringIdentityIdentity_22 w, subringIdentityIdentity_22 e, ← padicIntDistinct v] at this
    linear_combination (norm := module) this
end

def ToRToRIdentityCondition (Y : matrixSymplecticGroup g ℚ) : Prop := SubringIsHomogeneousOneData Y ∧ ∃ τ ∈ pNeEval g, ofRealIdentity τ = toR Y
theorem toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toRIdentity_7 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite Rat.cast]
theorem ToRToRIdentityCondition.matrixAckMembership (l1 : coefficientNormImpl) {Y : matrixSymplecticGroup g ℚ} (h : ToRToRIdentityCondition Y) : Y * Y = -1 ∧ ∀ u, subringIdentity u (Y *ᵥ u) ≤ 0 := by
  obtain ⟨-, τ, t, e⟩ := h
  obtain ⟨a, -, p, -⟩ := (l1 g).1 τ t
  refine ⟨injectiveToR (by rw [toRIdentity_2, ← e, a]; exact ((map_neg (Rat.castHom ℝ).mapMatrix 1).trans (by rw [map_one])).symm),
    fun u => ?_⟩
  have := p.posSemidef.dotProduct_mulVec_nonneg fun i => (u i : ℝ)
  rw [star_trivial, SiegelModularVarieties.matrixInProof_17, e, ← toRIdentity_7, ← toRIdentity_2, neg_mulVec, dotProduct_neg, neg_nonneg] at this
  rw [subringIdentityEqInr, mulVec_mulVec]
  simp only [dotProduct, mulVec, toR, map_apply] at this ⊢
  exact_mod_cast this
theorem evalEqFderivGt (l2Impl : TendstoFilterCondition) (e : idealMvPowerSeries_2 g → ℚ) (t : ℚ) : ToRToRIdentityCondition (J (Fin g) ℚ + t • (sNeMass e e * J (Fin g) ℚ - J (Fin g) ℚ * sNeMass e e) +
    (t ^ 2 * (2 * e ⬝ᵥ e)) • sNeMass e e) := by
  refine ⟨(submoduleInProof_150 g ℚ).add_mem ((submoduleInProof_150 g ℚ).add_mem mulIdentity_253 ((submoduleInProof_150 g ℚ).smul_mem _ (transposeSubTransposeMul (subringIffMapAdd e e) mulIdentity_253)))
    ((submoduleInProof_150 g ℚ).smul_mem _ (subringIffMapAdd e e)), ?_⟩
  obtain ⟨τ, t0, c⟩ := SymplecticEmbeddingZilberPink.SmulOfPreconnectedSpaceTheory.evalNeZero_6 (J_squared (Fin g) ℝ) (by rw [J_squared, neg_neg]; exact PosDef.one)
  have x0 : t • sNeMass e e * t • sNeMass e e = 0 := by
    have := mulEqSubringIdentity_3 e 1
    rw [mul_one, one_mulVec, subringIdentityEqZero_3, mul_zero, zero_smul] at this
    rw [smul_mul_smul_comm, this, smul_zero]
  have s : SubringIsHomogeneousOneData (t • sNeMass e e) := (submoduleInProof_150 g ℚ).smul_mem _ (subringIffMapAdd e e)
  obtain ⟨m, q, -⟩ := ((l2Impl g).2.2.2 (1 + t • sNeMass e e) (SymplecticGroup.mem_iff'.2 (by
    unfold SubringIsHomogeneousOneData at s
    rw [transpose_add, transpose_one]
    generalize t • sNeMass e e = x at *
    linear_combination (norm := noncomm_ring) s + s * x - J (Fin g) ℚ * x0))).2 τ t0
  refine ⟨_, m, ?_⟩
  rw [q, c, inv_eq_right_inv (B := toR (1 - t • sNeMass e e)) (by
    rw [← toRIdentity_2, show (1 + t • sNeMass e e) * (1 - t • sNeMass e e) = 1 by
      generalize t • sNeMass e e = x at *
      linear_combination (norm := noncomm_ring) -x0]
    exact map_one (Rat.castHom ℝ).mapMatrix), ← toRIdentity_7, ← toRIdentity_2, ← toRIdentity_2]
  congr 1
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mulEqSubringIdentity_3, subringIdentityEqInl]
  module
theorem integralEqLog {q : ℚ} {m : ℤ} (h : q * q = m) : ∃ k : ℤ, q = k := by
  have := Rat.mul_self_den q
  rw [h, Rat.den_intCast] at this
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_left this.symm)).symm⟩
theorem monicEqAlgebraMap {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ m y : κ → ℤ, ∀ a, x a = (∑ b, x b * m b) * y a := by
  classical
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose B hB using h
  obtain ⟨m, hm⟩ := Finset.gcd_eq_sum_mul Finset.univ B
  choose y hy using fun a => Finset.gcd_dvd (f := B) (Finset.mem_univ a)
  have e : ∀ a, (d : ℚ) * x a = B a := fun a => (zsmul_eq_mul _ _).symm.trans (hB a).symm
  refine ⟨m, y, fun a => mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0) : (d : ℚ) ≠ 0) ?_⟩
  rw [e, ← mul_assoc, Finset.mul_sum, hy a, hm]
  simp only [← mul_assoc, e]
  push_cast
  rfl

theorem valuationBound_6 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (φ : matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ) (h1 : ∀ A, SubringIsHomogeneousOneData A → SubringIsHomogeneousOneData (φ A))
    (h2 : ∀ A B, SubringIsHomogeneousOneData A → SubringIsHomogeneousOneData B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) (h3 : ∀ B, SubringIsHomogeneousOneData B → ∃ A, SubringIsHomogeneousOneData A ∧ φ A = B)
    (h4 : ∀ A, SubringIsHomogeneousOneData A → φ A = 0 → A = 0) (h5 : ∀ Y, ToRToRIdentityCondition Y → ToRToRIdentityCondition (φ Y)) (h6Impl : ∀ A, SubringIsHomogeneousOneData A → ∃ B, φ (derivationInProof A) = derivationInProof B) :
    ∃ β : submoduleAddSubmonoid g, ∀ A, SubringIsHomogeneousOneData A → φ A * derivationInProof β.1 = derivationInProof β.1 * A := by
  rcases isEmpty_or_nonempty (idealMvPowerSeries_2 g) with z | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => Matrix.ext fun i => z.elim i⟩
  obtain ⟨e, eeImpl⟩ : ∃ e : idealMvPowerSeries_2 g → ℚ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at eeImpl
  obtain ⟨f, efImpl⟩ := subringIdentityEqOne_4 e0
  have x2Impl : φ (sNeMass e e) * φ (sNeMass e e) = 0 := by
    have k := fun t => ((h5 _ (evalEqFderivGt l2Impl e t)).matrixAckMembership l1).1
    simp only [eeImpl, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k
    linear_combination (norm := module) (96 : ℚ)⁻¹ • (k 2 - (4 : ℚ) • k 1 + (6 : ℚ) • k 0 - (4 : ℚ) • k (-1) + k (-2))
  obtain ⟨u, finsuppStrictBound⟩ : ∃ u, φ (sNeMass e e) *ᵥ u ≠ 0 := by_contra fun z => e0 (rEqZero_4 e0 (h4 _ (subringIffMapAdd e e) (normIdentity_5 fun u => by
    rw [zero_mulVec]; exact by_contra fun y => z ⟨u, y⟩)))
  obtain ⟨c, c0, hw⟩ : ∃ c : ℚ, c ≠ 0 ∧ φ (sNeMass e e) = c • sNeMass (φ (sNeMass e e) *ᵥ u) (φ (sNeMass e e) *ᵥ u) := by
    obtain ⟨A, a, q⟩ := h3 _ (subringIffMapAdd u u)
    have s := subringIffMapAdd e e
    have x0 := mulEqSubringIdentity_3 e 1
    rw [mul_one, one_mulVec, subringIdentityEqZero_3, mul_zero, zero_smul] at x0
    have k := h2 _ _ s (transposeSubTransposeMul s a)
    rw [show sNeMass e e * (sNeMass e e * A - A * sNeMass e e) - (sNeMass e e * A - A * sNeMass e e) * sNeMass e e = -(sNeMass e e * A * sNeMass e e + sNeMass e e * A * sNeMass e e) by
      linear_combination (norm := noncomm_ring) x0 * A + A * x0, mulEqSubringIdentity_3, h2 _ _ s a, q, mulEqAdd_37 (h1 _ s), sq_comm u, mul_add,
      add_mul, add_sub_add_comm, mulEqAdd_37 (h1 _ s), mulVec_mulVec, x2Impl, zero_mulVec, ← zero_smul ℚ u, normIdentitySmulMulVecEq, zero_smul, zero_add,
      map_neg, map_add, map_smul] at k
    have k' : sNeMass (φ (sNeMass e e) *ᵥ u) (φ (sNeMass e e) *ᵥ u) = (-2 * subringIdentity e (A *ᵥ e)) • φ (sNeMass e e) := by
      linear_combination (norm := module) -((2 : ℚ)⁻¹ • k)
    have analyticAtInProof : -2 * subringIdentity e (A *ᵥ e) ≠ 0 := fun z => finsuppStrictBound (rEqZero_4 finsuppStrictBound (by rw [k', z, zero_smul]))
    exact ⟨_, inv_ne_zero analyticAtInProof, by rw [k', inv_smul_smul₀ analyticAtInProof]⟩
  obtain ⟨β, b1Impl, b2Impl, b3Impl⟩ := mulEqSubringIdentity_2 φ h1 h2 efImpl c0 finsuppStrictBound hw
  have cp : 0 < c := by
    have := ((h5 _ (evalEqFderivGt l2Impl e 0)).matrixAckMembership l1).2 (β *ᵥ e)
    have q := b3Impl e (J (Fin g) ℚ *ᵥ e)
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero, add_zero, mulVec_mulVec, b1Impl _ mulIdentity_253, ← mulVec_mulVec] at this
    rw [subringIdentityEqInl, eeImpl] at q
    by_contra z
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 z) this]
  have i1Impl : ∀ a : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, ∃ m : ℤ, c * β a.1 a.2 * β a.1 a.2 = m := fun ⟨k, j⟩ => by
    have j0Impl : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply]
    have s : sNeMass (Pi.single j 1) (Pi.single j 1) = (2 : ℚ) • derivationInProof (single j j 1 * J (Fin g) ℤ) := by
      rw [SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12, j0Impl, sNeMass, ← two_smul ℚ, smul_mul_assoc]
      congr 2
      ext p q
      by_cases a : j = p <;> by_cases b : j = q <;> simp [derivationInProof, vecMulVec_apply, single_apply, Pi.single_apply, a, b, eq_comm]
    obtain ⟨B, hB⟩ := h6Impl (single j j 1 * J (Fin g) ℤ) (aMemSpectrum (by
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℚ)) (derivationInProof _), ← s]; exact (submoduleInProof_150 g ℚ).smul_mem _ (subringIffMapAdd _ _)))
    have := congrArg (fun M => (M * J (Fin g) ℚ) k k) (b2Impl (Pi.single j 1))
    simp only [s, map_smul, hB] at this
    rw [sNeMass, smul_mul_assoc, smul_mul_assoc, mul_assoc, J_squared, ← j0Impl, ← SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12] at this
    refine ⟨-(B * J (Fin g) ℤ) k k, ?_⟩
    simp only [derivationInProof, mulVec_single_one, mul_neg, mul_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply,
      map_apply, col_apply, smul_eq_mul] at this
    rw [Int.cast_neg]
    linear_combination this / 2
  choose m1 i1Impl using i1Impl
  choose prodEqMul i2Impl using fun a a' : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => integralEqLog (q := c * β a.1 a.2 * β a'.1 a'.2) (m := m1 a * m1 a') (by
    rw [Int.cast_mul, ← i1Impl, ← i1Impl]; ring)
  obtain ⟨m, y, hy⟩ := monicEqAlgebraMap fun a : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => β a.1 a.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c * ((∑ a : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, β a.1 a.2 * m a) * ∑ a : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, β a.1 a.2 * m a) = k :=
    ⟨∑ a, ∑ a', prodEqMul a a' * (m a * m a'), by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [← i2Impl]; ring⟩
  generalize (∑ a : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, β a.1 a.2 * m a) = r at hy hk
  obtain rfl : β = r • derivationInProof (of fun p q => y (p, q)) := Matrix.ext fun p q => hy (p, q)
  generalize (of fun p q => y (p, q) : matrixSymplecticGroup g ℤ) = B at *
  have s : k • (Bᵀ * J (Fin g) ℤ * B) = J (Fin g) ℤ := injectiveInProof_6 (by
    have j0Impl : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply]
    refine (map_zsmul (Int.castRingHom ℚ).mapMatrix _ _).trans ?_
    change k • derivationInProof _ = _
    rw [SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12, SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12, j0Impl, ← Int.cast_smul_eq_zsmul ℚ, ← hk]
    refine mvPolynomialIdentity_4 fun u v => ?_
    rw [← subringIdentityEqInr, ← b3Impl, smul_mulVec, smul_mulVec, smul_mulVec, map_smul, map_smul, LinearMap.smul_apply, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, show derivationInProof Bᵀ = (derivationInProof B)ᵀ from rfl, vecMul_transpose, subringIdentityEqInr]
    simp only [smul_eq_mul]
    ring)
  have k1Impl : k = 1 := Int.eq_one_of_dvd_one (by exact_mod_cast hk ▸ mul_nonneg cp.le (mul_self_nonneg r))
    ⟨-((Bᵀ * J (Fin g) ℤ * B) * J (Fin g) ℤ) i i, by
      have := congrArg (fun M => (M * J (Fin g) ℤ) i i) s
      simp only [smul_mul_assoc, J_squared, Matrix.smul_apply, Matrix.neg_apply, one_apply_eq, smul_eq_mul] at this
      rw [mul_neg, this, neg_neg]⟩
  rw [k1Impl, one_smul] at s
  refine ⟨⟨B, SymplecticGroup.mem_iff'.2 s⟩, fun A a => smul_right_injective _ (r := r) (fun z => by simp [z, k1Impl] at hk) ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc] using b1Impl A a

theorem arithmeticActionIdentity_125 (γ : memPts n) (a : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal (algebraMapIffMul γ *ᵥ a) = arithmeticAction γ (isAdicCompleteIdeal a) := funext fun i => by
  simp [isAdicCompleteIdeal, algebraMapIffMul, arithmeticAction, mulVec, dotProduct]
theorem AlgebraicNumbersMatrixIntermediate.subgroupEquiv_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) {D : Dt} {b : Fin D.n → matrixSymplecticGroup g ℤ} {π} (h : AlgebraicNumbersMatrixIntermediate D b π) {γ} (a : ArithmeticActionCondition_2 D.L D.y₀ γ) :
    ∃ β : submoduleAddSubmonoid g, ∀ x, rangeInclusion ℚ b (algebraMapIffMul γ *ᵥ x) * derivationInProof β.1 = derivationInProof β.1 * rangeInclusion ℚ b x := by
  obtain ⟨l, hl⟩ := (rangeInclusion ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.injectiveRangeInclusion)
  obtain ⟨φ, e⟩ : ∃ φ : matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ, ∀ x, φ (rangeInclusion ℚ b x) = rangeInclusion ℚ b (idealIdentity ℚ γ *ᵥ x) :=
    ⟨rangeInclusion ℚ b ∘ₗ (idealIdentity ℚ γ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => rangeInclusion ℚ b (idealIdentity ℚ γ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  refine (valuationBound_6 l1 l2Impl φ (fun A s => ?_) (fun A B s s' => ?_) (fun A s => ?_) (fun A s z => ?_) (fun A ⟨s, τ, t, c⟩ => ?_)
    fun A s => ?_).imp fun β q x => (congrArg (· * _) (e x).symm).trans (q _ (h.castMatrix x))
  rotate_right
  · obtain ⟨x, rfl⟩ := h.surjectiveMulVec A s
    exact ⟨rangeInclusion ℤ b (γ.1 *ᵥ x), by
      rw [derivationEqRangeInclusion, derivationEqRangeInclusion, e]; exact congrArg _ (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm)⟩
  all_goals obtain ⟨x, rfl⟩ := h.rangeInclusionEqA s
  · exact e x ▸ h.castMatrix _
  · obtain ⟨y, rfl⟩ := h.rangeInclusionEqA s'
    rw [← h.colIdentity, e, e, e, ← h.colIdentity, mulVec_mulVec, idealIdentityIdentity_3 a, mulVec_mulVec]
  · exact ⟨_, h.castMatrix (idealIdentity ℚ γ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, h.injectiveRangeInclusion ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero,
      map_zero]
  · obtain ⟨τ', t', c'⟩ := h.bij.2.2 (a.2.le ⟨_, h.bij.1 t, rfl⟩)
    rw [h.ofRealIdentity τ t, toREqRangeInclusion, ← map_smul] at c
    refine ⟨e x ▸ h.castMatrix _, τ', t', ?_⟩
    rw [h.ofRealIdentity τ' t', c', e, toREqRangeInclusion, show isAdicCompleteIdeal (idealIdentity ℚ γ *ᵥ x) = _ from arithmeticActionIdentity_125 γ x, ← h.injectiveRangeInclusion c, arithmeticAction, arithmeticAction, mulVec_smul, map_smul]

theorem derivationCondition_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) : DerivationCondition := fun _ _ _ _ s _ a => by
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  exact h.subgroupEquiv_2 l1 l2Impl a

end PureShimura.AdelicGaloisAction.arithmeticActionSubring
