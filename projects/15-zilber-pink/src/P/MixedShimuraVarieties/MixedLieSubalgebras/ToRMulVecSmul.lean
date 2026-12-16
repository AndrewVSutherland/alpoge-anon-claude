import P.MixedShimuraVarieties.MixedLieSubalgebras.ElimAddCases

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex SiegelModularVarieties

variable {g r M : ℕ}

def cardIdentity_2 {κ : Type} (l : κ → ℤ) : κ → ℝ := fun i => (l i : ℝ)
def subringIdentity (x y : idealMvPowerSeries_2 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
def aevalMembership (x y : idealMvPowerSeries_2 g → ℤ) : ℤ := x ⬝ᵥ J (Fin g) ℤ *ᵥ y
def mulEqSubmonoid (l : idealMvPowerSeries_2 g → ℤ) : ℤ := (l ∘ .inl) ⬝ᵥ (l ∘ .inr)
def ixImpl (c : toLexInProof g M) : idealMvPowerSeries_2 g → ℤ := fun i => (c i : ℕ)
def evalIff_4 (o : Ox r) : Fin r → ℤ := fun j => o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem inlIdentityEqCardIdentity (o : Ox r) : submoduleMatrixProjectiveVarieties (inlIdentity o) = cardIdentity_2 (evalIff_4 o) := by
  funext j
  rcases o with _ | p
  · simp [submoduleMatrixProjectiveVarieties, inlIdentity, cardIdentity_2, evalIff_4]
  · simp only [submoduleMatrixProjectiveVarieties, inlIdentity, cardIdentity_2, evalIff_4, Option.elim]; split_ifs <;> simp

theorem cardIdentityEqMatrix {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    cardIdentity_2 (A *ᵥ v) = matrixInProof_4 (A.map Int.cast) *ᵥ cardIdentity_2 v := by
  ext i; simp [mulVec, dotProduct, cardIdentity_2, matrixInProof_4]

theorem cardIdentityIdentity_11 {κ : Type} (a b : κ → ℤ) : cardIdentity_2 (a + b) = cardIdentity_2 a + cardIdentity_2 b := funext fun i => by simp [cardIdentity_2]
theorem cardIdentityIdentity_19 {κ : Type} (k : ℤ) (a : κ → ℤ) : cardIdentity_2 (k • a) = (k : ℝ) • cardIdentity_2 a := funext fun i => by simp [cardIdentity_2]

theorem subringIdentityEqZero_2 (a b : idealMvPowerSeries_2 g → ℤ) : subringIdentity (cardIdentity_2 a) (cardIdentity_2 b) = aevalMembership a b := by
  simp [subringIdentity, aevalMembership, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, cardIdentity_2]

theorem subringIdentityIdentity_230 (x y z : idealMvPowerSeries_2 g → ℝ) : subringIdentity (x + y) z = subringIdentity x z + subringIdentity y z := add_dotProduct _ _ _
theorem subringIdentityIdentity_112 (x y z : idealMvPowerSeries_2 g → ℝ) : subringIdentity x (y + z) = subringIdentity x y + subringIdentity x z := by rw [subringIdentity, mulVec_add, dotProduct_add]; rfl
theorem subringIdentityIdentity_147 (t : ℝ) (x y : idealMvPowerSeries_2 g → ℝ) : subringIdentity (t • x) y = t * subringIdentity x y := smul_dotProduct _ _ _
theorem subringIdentityIdentity_169 (t : ℝ) (x y : idealMvPowerSeries_2 g → ℝ) : subringIdentity x (t • y) = t * subringIdentity x y := by rw [subringIdentity, mulVec_smul, dotProduct_smul]; rfl
theorem subringIdentityIdentity_26 (x y : idealMvPowerSeries_2 g → ℝ) : subringIdentity x y = -subringIdentity y x := subringIdentityIdentity_9 x y

theorem subringIdentityIdentity_19 (γ : submoduleAddSubmonoid g) (x y : idealMvPowerSeries_2 g → ℝ) : subringIdentity (toR (derivationInProof γ.1) *ᵥ x) (toR (derivationInProof γ.1) *ᵥ y) = subringIdentity x y := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  have e1 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := ThetaGaloisAction.matrixIdentity_122
  have e2 : toR (derivationInProof γ.1) = (Int.castRingHom ℝ).mapMatrix γ.1 := by ext i j; simp [toR, derivationInProof]
  rw [map_mul, map_mul, e1, show (Int.castRingHom ℝ).mapMatrix γ.1ᵀ = ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ from rfl,
    ← e2] at h
  rw [subringIdentity, subringIdentity, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem intermediateFieldEqSubringIdentity_3 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) (l : idealMvPowerSeries_2 g → ℤ) :
    intermediateFieldInProof_9 τ (y + cardIdentity_2 l) = ex ((mulEqSubmonoid l + (subringIdentity (cardIdentity_2 l) y : ℂ)) / 2) * intermediateFieldInProof_9 τ y := by
  have e : (fun i => (((y + cardIdentity_2 l) i : ℝ) : ℂ)) = (fun i => (y i : ℂ)) + ThetaGaloisAction.zeroLocusGt l := by
    funext i; simp [cardIdentity_2, ThetaGaloisAction.zeroLocusGt]
  have e1 : coeffEqConstantCoeff (cardIdentity_2 l) = ThetaGaloisAction.zeroLocusGt l ∘ .inl := by funext i; simp [coeffEqConstantCoeff, cardIdentity_2, ThetaGaloisAction.zeroLocusGt]
  have e2 : coeffIdentity_3 (cardIdentity_2 l) = ThetaGaloisAction.zeroLocusGt l ∘ .inr := by funext i; simp [coeffIdentity_3, cardIdentity_2, ThetaGaloisAction.zeroLocusGt]
  rw [intermediateFieldIdentity_14, intermediateFieldIdentity_14, e, ThetaGaloisAction.intermediateFieldEqAevalIdentity, ThetaGaloisAction.aevalIdentity_3, ThetaGaloisAction.dotProductIsSymmEq, ThetaGaloisAction.subringIdentityEqInl, ← addEqMul, subringIdentity, subringIdentityEqInr, e1, e2, ← add_div]
  rfl

theorem subringIdentityIdentity_33 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : valuationStrictBound_2 τ x y = ex (-(subringIdentity x y : ℂ) / 2) * intermediateFieldInProof_9 τ (x + y) := rfl

theorem cardIdentityEqSubringIdentity_2 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) (l : idealMvPowerSeries_2 g → ℤ) :
    valuationStrictBound_2 τ (x + cardIdentity_2 l) y = ex ((mulEqSubmonoid l + (subringIdentity (cardIdentity_2 l) x : ℂ)) / 2) * valuationStrictBound_2 τ x y := by
  rw [subringIdentityIdentity_33, subringIdentityIdentity_33, add_right_comm, intermediateFieldEqSubringIdentity_3, ← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul, subringIdentityIdentity_230, subringIdentityIdentity_112]
  congr 2; push_cast; ring

theorem cardIdentityEqSubringIdentity_3 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) (l : idealMvPowerSeries_2 g → ℤ) :
    valuationStrictBound_2 τ x (y + cardIdentity_2 l) = ex ((mulEqSubmonoid l + (subringIdentity (cardIdentity_2 l) y : ℂ)) / 2 + subringIdentity (cardIdentity_2 l) x) * valuationStrictBound_2 τ x y := by
  rw [subringIdentityIdentity_33, subringIdentityIdentity_33, ← add_assoc, intermediateFieldEqSubringIdentity_3, ← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul, subringIdentityIdentity_112, subringIdentityIdentity_112,
    subringIdentityIdentity_26 x (cardIdentity_2 l)]
  congr 2; push_cast; ring

theorem cardIdentityIdentity_20 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) (c : toLexInProof g M) : ringHomBound M τ y c = valuationStrictBound_2 τ ((M : ℝ)⁻¹ • cardIdentity_2 (ixImpl c)) y := by
  rw [ringHomBound]; congr 1; funext i; simp [cardIdentity_2, ixImpl, div_eq_inv_mul]

theorem cardIdentityEqSubringIdentity (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) (l : idealMvPowerSeries_2 g → ℤ) (c : toLexInProof g M) : ringHomBound M τ (y + cardIdentity_2 l) c =
    ex ((mulEqSubmonoid l + (subringIdentity (cardIdentity_2 l) y : ℂ)) / 2 + (aevalMembership l (ixImpl c) : ℂ) / M) * ringHomBound M τ y c := by
  rw [cardIdentityIdentity_20, cardIdentityIdentity_20, cardIdentityEqSubringIdentity_3, subringIdentityIdentity_169, subringIdentityEqZero_2]
  congr 2; push_cast; ring

theorem toREqSubringIdentity {γ : submoduleAddSubmonoid g} {τ τ' : Pt g} {s : ℂ} {h : idealMvPowerSeries_2 g → ℝ}
    (H : ∀ y, intermediateFieldInProof_9 τ' (toR (derivationInProof γ.1) *ᵥ y) = s * valuationStrictBound_2 τ h y) (x y : idealMvPowerSeries_2 g → ℝ) :
    valuationStrictBound_2 τ' (toR (derivationInProof γ.1) *ᵥ x) (toR (derivationInProof γ.1) *ᵥ y) = s * ex (-(subringIdentity h x : ℂ) / 2) * valuationStrictBound_2 τ (h + x) y := by
  rw [subringIdentityIdentity_33, subringIdentityIdentity_19, ← mulVec_add, H, subringIdentityIdentity_33, subringIdentityIdentity_33, add_assoc, subringIdentityIdentity_112, subringIdentityIdentity_230, mul_left_comm, mul_assoc s,
    ← mul_assoc (ex _), ← mul_assoc (ex _), ← addEqMul, ← addEqMul]
  congr 3; push_cast; ring

theorem yEqAdd (hM : 0 < M) (a : idealMvPowerSeries_2 g → ℤ) : ∃ (c : toLexInProof g M) (l : idealMvPowerSeries_2 g → ℤ), a = ixImpl c + (M : ℤ) • l := by
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨(a i % M).toNat, by
    have := Int.emod_lt_of_pos (a i) hz
    have := Int.emod_nonneg (a i) hz.ne'
    omega⟩, fun i => a i / M, funext fun i => ?_⟩
  show a i = ((a i % M).toNat : ℤ) + M * (a i / M)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne'), Int.emod_add_mul_ediv]

theorem cardIdentityIdentity_14 (hM : 0 < M) (a l : idealMvPowerSeries_2 g → ℤ) : (M : ℝ)⁻¹ • cardIdentity_2 (a + (M : ℤ) • l) = (M : ℝ)⁻¹ • cardIdentity_2 a + cardIdentity_2 l := by
  rw [cardIdentityIdentity_11, cardIdentityIdentity_19, smul_add, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem arithmeticActionDistinct_2 (hL : ProbabilityMeasureMeasureCondition) (hM : 0 < M) (h2 : 2 ∣ M) (γ : submoduleAddSubmonoid g) : ∃ (π : toLexInProof g M ≃ toLexInProof g M) (n : toLexInProof g M → ℤ),
    ∀ τ ∈ pNeEval g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y c,
      ringHomBound M (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ y) (π c) = s * ex (n c / (4 * M)) * ringHomBound M τ y c := by
  obtain ⟨e, -, he⟩ := hL g γ
  obtain ⟨k, hk⟩ := h2
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have latticeConditionM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  choose π l hπ using fun c : toLexInProof g M => yEqAdd hM (γ.1 *ᵥ (ixImpl c + (-k : ℤ) • e))
  have hinj : Function.Injective π := fun c c' h => by
    have e1 : γ.1 *ᵥ (ixImpl c - ixImpl c') = (M : ℤ) • (l c - l c') := by
      rw [show ixImpl c - ixImpl c' = ixImpl c + (-k : ℤ) • e - (ixImpl c' + (-k : ℤ) • e) by abel, mulVec_sub, hπ, hπ, h, smul_sub]; abel
    have e2 := congrArg (γ⁻¹.1 *ᵥ ·) e1
    simp only [mulVec_mulVec, mulVec_smul] at e2
    rw [show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec] at e2
    funext i
    have h1 := (c i).2
    have h2 := (c' i).2
    have h3 : ((c i : ℕ) : ℤ) - (c' i : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, congrFun e2 i⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun c =>
    -aevalMembership e (ixImpl c + (-k : ℤ) • e) - 2 * M * mulEqSubmonoid (l c) - 2 * aevalMembership (l c) (ixImpl (π c)), fun τ hτ => ?_⟩
  obtain ⟨s, hs, H⟩ := he τ hτ
  refine ⟨s, hs, fun y c => ?_⟩
  have submoduleGt_4 : (fun i => (e i : ℝ) / 2) = (2 : ℝ)⁻¹ • cardIdentity_2 e := funext fun i => by simp [cardIdentity_2, div_eq_inv_mul]
  have h1 := toREqSubringIdentity H ((M : ℝ)⁻¹ • cardIdentity_2 (ixImpl c + (-k : ℤ) • e)) y
  have e3Impl : (2 : ℝ)⁻¹ • cardIdentity_2 e + (M : ℝ)⁻¹ • cardIdentity_2 (ixImpl c + (-k : ℤ) • e) = (M : ℝ)⁻¹ • cardIdentity_2 (ixImpl c) := by
    have : (M : ℝ) = 2 * k := by exact_mod_cast hk
    funext i
    simp only [cardIdentity_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp; linear_combination (e i : ℝ) * this
  rw [mulVec_smul, show toR (derivationInProof γ.1) *ᵥ cardIdentity_2 _ = _ from (cardIdentityEqMatrix γ.1 _).symm, submoduleGt_4, e3Impl, subringIdentityIdentity_147, subringIdentityIdentity_169, subringIdentityEqZero_2, hπ,
    cardIdentityIdentity_14 hM, cardIdentityEqSubringIdentity_2, subringIdentityIdentity_169, subringIdentityEqZero_2, ← cardIdentityIdentity_20, ← cardIdentityIdentity_20] at h1
  have k1Impl : ∀ a b c f : ℂ, a + b = c → s * ex c * f = ex a * (s * ex b * f) := fun a b c f e => by
    rw [← e, addEqMul]; ring
  refine mul_left_cancel₀ (valueNeZero _) (h1.trans (k1Impl _ _ _ _ ?_))
  push_cast; field_simp; ring

theorem arithmeticActionIdentity_87 (hL : ProbabilityMeasureMeasureCondition) (hF : IdealMvPolynomialCondition_3) (hM : 0 < M) (h4 : 4 ∣ M) {γ : submoduleAddSubmonoid g} (hc : CoreCondition (2 * M) γ.1 1) {τ : Pt g}
    (hτ : τ ∈ pNeEval g) {κ : ℂ} (hκ : spanBound M (arithmeticActionImpl γ.1 τ) = κ • spanBound M τ) (y : idealMvPowerSeries_2 g → ℝ) :
    ringHomBound M (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ y) = κ • ringHomBound M τ y := by
  obtain ⟨e, he0, he⟩ := hL g γ
  obtain ⟨s, hs, H⟩ := he τ hτ
  obtain rfl : e = 0 := he0 fun i j => (dvd_mul_right 2 (M : ℤ)).trans (by exact_mod_cast hc i j)
  obtain ⟨k, hk⟩ := h4
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hz : (M : ℤ) = 4 * k := by exact_mod_cast hk
  choose A hA using hc
  have hγ : ∀ a, γ.1 *ᵥ a = a + (M : ℤ) • (2 : ℤ) • Matrix.of A *ᵥ a := fun a => by
    have : γ.1 = 1 + (M : ℤ) • (2 : ℤ) • Matrix.of A := by
      ext i j
      have := hA i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      push_cast at this; linarith
    rw [this, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  generalize Matrix.of A = B at hγ
  have key : ∀ a w, ex ((aevalMembership (B *ᵥ a) a : ℂ) / M) * valuationStrictBound_2 (arithmeticActionImpl γ.1 τ) ((M : ℝ)⁻¹ • cardIdentity_2 a) (toR (derivationInProof γ.1) *ᵥ w) =
      s * valuationStrictBound_2 τ ((M : ℝ)⁻¹ • cardIdentity_2 a) w := fun a w => by
    have h1 := toREqSubringIdentity H ((M : ℝ)⁻¹ • cardIdentity_2 a) w
    have e0 : (fun i => (((0 : idealMvPowerSeries_2 g → ℤ) i : ℤ) : ℝ) / 2) = 0 := funext fun i => by simp
    have e1 : mulEqSubmonoid ((2 : ℤ) • B *ᵥ a) = 4 * mulEqSubmonoid (B *ᵥ a) := by
      simp only [mulEqSubmonoid, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mulVec_smul, show toR (derivationInProof γ.1) *ᵥ cardIdentity_2 _ = _ from (cardIdentityEqMatrix γ.1 _).symm, hγ, cardIdentityIdentity_14 hM, cardIdentityEqSubringIdentity_2, e0,
      zero_add, show subringIdentity 0 ((M : ℝ)⁻¹ • cardIdentity_2 a) = 0 from zero_dotProduct _, ofReal_zero, neg_zero, zero_div, oneIdentity,
      mul_one, e1, cardIdentityIdentity_19, subringIdentityIdentity_147, subringIdentityIdentity_169, subringIdentityEqZero_2] at h1
    rw [← h1, ← one_mul (ex (_ / (M : ℂ))), ← mulEqPow (2 * mulEqSubmonoid (B *ᵥ a)), ← addEqMul]
    congr 2
    push_cast; field_simp; ring
  have hallImpl : ∀ a, valuationStrictBound_2 (arithmeticActionImpl γ.1 τ) ((M : ℝ)⁻¹ • cardIdentity_2 a) 0 = κ * valuationStrictBound_2 τ ((M : ℝ)⁻¹ • cardIdentity_2 a) 0 := fun a => by
    obtain ⟨c, l, rfl⟩ := yEqAdd hM a
    rw [cardIdentityIdentity_14 hM, cardIdentityEqSubringIdentity_2, cardIdentityEqSubringIdentity_2, ← cardIdentityIdentity_20, ← cardIdentityIdentity_20, valueEqZero_123, valueEqZero_123, hκ, mul_left_comm]; rfl
  have hq : ∀ a, ex ((aevalMembership (B *ᵥ a) a : ℂ) / M) * κ = s := fun a => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF g 2 two_pos dvd_rfl τ hτ).1 ((M : ℝ)⁻¹ • cardIdentity_2 a))
    have hNeInProof : valuationStrictBound_2 τ ((M : ℝ)⁻¹ • cardIdentity_2 (a + (2 * k : ℤ) • ixImpl c)) 0 ≠ 0 := by
      have e2 : (M : ℝ)⁻¹ • cardIdentity_2 (a + (2 * k : ℤ) • ixImpl c) + 0 = ((2 : ℕ) : ℝ)⁻¹ • cardIdentity_2 (ixImpl c) + (M : ℝ)⁻¹ • cardIdentity_2 a := by
        have h0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        have : (M : ℝ) = 4 * k := by exact_mod_cast hk
        funext i
        simp only [cardIdentity_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp; linear_combination -(ixImpl c i : ℝ) * this
      rw [cardIdentityIdentity_20, subringIdentityIdentity_33] at hc
      rw [subringIdentityIdentity_33, e2]
      exact mul_ne_zero (valueNeZero _) (right_ne_zero_of_mul hc)
    have h1 := key (a + (2 * k : ℤ) • ixImpl c) 0
    rw [mulVec_zero, hallImpl, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ hNeInProof h1]
    have h2 := subringIdentityIdentity_19 γ (cardIdentity_2 a) (cardIdentity_2 (ixImpl c))
    rw [show toR (derivationInProof γ.1) *ᵥ cardIdentity_2 a = _ from (cardIdentityEqMatrix γ.1 _).symm,
      show toR (derivationInProof γ.1) *ᵥ cardIdentity_2 (ixImpl c) = _ from (cardIdentityEqMatrix γ.1 _).symm, hγ, hγ] at h2
    have h3 := (subringIdentityEqZero_2 (B *ᵥ (a + (2 * k : ℤ) • ixImpl c)) (a + (2 * k : ℤ) • ixImpl c)).symm
    rw [mulVec_add B, mulVec_smul B] at h3
    simp only [cardIdentityIdentity_11, cardIdentityIdentity_19, subringIdentityIdentity_230, subringIdentityIdentity_112, subringIdentityIdentity_147, subringIdentityIdentity_169, subringIdentityIdentity_26 (cardIdentity_2 a) (cardIdentity_2 (B *ᵥ ixImpl c))] at h2 h3
    simp only [subringIdentityEqZero_2] at h2 h3
    have h4 := congrArg ofReal h2
    have h5 := congrArg ofReal h3
    have h6Impl : (M : ℂ) = 4 * k := by exact_mod_cast hk
    push_cast at h4 h5
    rw [mulVec_add B, mulVec_smul B, h5, ← mul_one (ex (_ / (M : ℂ))),
      ← mulEqPow (aevalMembership (B *ᵥ ixImpl c) a - M * aevalMembership (B *ᵥ a) (B *ᵥ ixImpl c) + k * aevalMembership (B *ᵥ ixImpl c) (ixImpl c)), ← addEqMul]
    congr 2
    push_cast; field_simp
    rw [h6Impl] at h4 ⊢
    linear_combination (-1 / 4 : ℂ) * h4
  funext c
  have h1 := key (ixImpl c) y
  rw [← hq (ixImpl c), mul_assoc, ← cardIdentityIdentity_20, ← cardIdentityIdentity_20] at h1
  exact mul_left_cancel₀ (valueNeZero _) h1

end OptimalSubvarieties.B
