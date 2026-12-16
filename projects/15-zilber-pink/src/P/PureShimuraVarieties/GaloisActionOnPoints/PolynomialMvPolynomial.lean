import P.PureShimuraVarieties.LieLattices.MulVecNegExpAddOfCommute
import P.PureShimuraVarieties.LieLattices.AtTopIsCompact
set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G
open Matrix Complex Filter Topology Metric
open PureShimura.L
section
variable {m : Type} [Fintype m] [DecidableEq m] {a U Z W : Matrix m m ℂ} {c : ℂ}
theorem prodEqZero_2 (h : a ^ 3 = -a) (e : a * W = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (· * W) h
  simp only [pow_three, mul_assoc, e, mul_smul_comm, neg_mul] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
theorem reverseEqZero (h : a ^ 3 = -a) (e : W * a = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (W * ·) h
  simp only [pow_three, ← mul_assoc, e, smul_mul_assoc, mul_neg] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
def inlGtInr (s : ℂ) (a : Matrix m m ℂ) : Matrix m m ℂ := -((2 : ℂ)⁻¹ • (s • a + a ^ 2))
theorem mulIdentity_443 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) : inlGtInr s a * a = s • inlGtInr s a ∧ a * inlGtInr s a = s • inlGtInr s a := by
  have h1 : a * (a * a) = -a := (pow_three a).symm.trans h
  simp only [inlGtInr, sq a, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, h1, and_self]
  linear_combination (norm := module) ((2 : ℂ)⁻¹ * hs) • a
theorem mulEqW {s : ℂ} (hs : s ^ 2 = -1) (e : a * W = s • W) : inlGtInr s a * W = W := by
  simp only [inlGtInr, sq a, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc, e]
  linear_combination (norm := module) (-hs) • W
theorem valueNeZero_38 {s : ℂ} (hs : s ^ 2 = -1) : (2 * s) ^ 3 + 2 * s ≠ 0 := fun h => by
  have : s = 0 := by linear_combination (-1 / 6 : ℂ) * h + (4 / 3 : ℂ) * s * hs
  simp [this] at hs
theorem mulIdentity_440 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) (e : a * U - U * a = s • U) : U * inlGtInr s a = 0 ∧ inlGtInr (-s) a * U = 0 := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs]
  refine ⟨prodEqZero_2 h ?_ (valueNeZero_38 hs), reverseEqZero h ?_ (valueNeZero_38 hs')⟩
  · rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, (mulIdentity_443 h hs).2, smul_mul_assoc, mul_smul_comm]
    module
  · rw [mul_assoc, show U * a = a * U - s • U by rw [← e, sub_sub_cancel], mul_sub, ← mul_assoc, (mulIdentity_443 h hs').1,
      smul_mul_assoc, mul_smul_comm]
    module
theorem mulIdentity_379 (h : a ^ 3 = -a) (e : a * U - U * a = -I • U) (g1 : a ^ 2 * Z * a = a * Z * a ^ 2)
    (g2 : a ^ 2 * Z * a ^ 2 = -(a * Z * a)) : inlGtInr I a * (U * Z - Z * U) = inlGtInr I a * (U * Z - Z * U) * inlGtInr I a := by
  have hs : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  obtain ⟨h1, h2⟩ := mulIdentity_440 h hs e
  rw [neg_neg] at h2
  have h3 : a * (1 - inlGtInr I a) = -I • inlGtInr (-I) a := by
    rw [mul_sub, mul_one, (mulIdentity_443 h I_sq).2, inlGtInr, inlGtInr]
    linear_combination (norm := module) I_sq • a
  have h4 := mulEqW (W := U * (1 - inlGtInr I a)) hs (by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc U a, h3, mul_smul_comm, h1, smul_zero, add_zero,
      smul_mul_assoc])
  have h5 : inlGtInr I a * Z * inlGtInr (-I) a = 0 := by
    simp only [inlGtInr, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2]
    linear_combination (norm := module) ((-4⁻¹ : ℂ) * I_sq) • (a * Z * a)
  rw [← sub_eq_zero, ← mul_one_sub, mul_sub (inlGtInr I a), ← mul_assoc, h2, zero_mul, zero_sub, neg_mul, ← mul_assoc, mul_assoc _ U,
    ← h4, ← mul_assoc, h5, zero_mul, neg_zero]
end
variable {n : ℕ} {L : LieLattice n} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem traceEqZero_6 {x : Fin n → ℝ} (hx : x ∈ pts L) {T u : Fin n → ℂ} (e : ad L ℂ T *ᵥ u = -I • u) (z : Fin n → ℂ) :
    2 * (inlGtInr I (ad L ℂ T) * ad L ℂ (ad L ℂ u *ᵥ z)).trace + u ⬝ᵥ isKillingDistinct L ℂ *ᵥ z = 0 := by
  have h1 := vecMulTransposeDotProductMulVecEq (L := L) u T z
  rw [mulVecDotProductEq u T, e, traceIdentity T] at h1
  generalize ad L ℂ u *ᵥ z = y at h1 ⊢
  have h2 : (ad L ℂ T ^ 2 * ad L ℂ y)ᵀ * isKillingDistinct L ℂ = -(isKillingDistinct L ℂ * (ad L ℂ y * ad L ℂ T ^ 2)) := by
    simp only [sq, transpose_mul, mul_assoc, mulIdentity_13, mul_neg]
    simp only [← mul_assoc, mulIdentity_13, neg_mul, mul_neg, neg_neg]
  have hk : IsUnit (isKillingDistinct L ℂ).det := (detNeZero hx).isUnit
  have h3 := congrArg (fun M => (M * (isKillingDistinct L ℂ)⁻¹).trace) h2
  simp only [mul_nonsing_inv_cancel_right _ _ hk, trace_transpose, neg_mul, trace_neg] at h3
  rw [trace_mul_cycle, nonsing_inv_mul _ hk, one_mul, trace_mul_comm (ad L ℂ y)] at h3
  simp only [inlGtInr, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, smul_eq_mul, neg_smul, neg_neg,
    smul_dotProduct] at h1 ⊢
  linear_combination (-I) * h1 - 2⁻¹ * h3 + (u ⬝ᵥ isKillingDistinct L ℂ *ᵥ z) * I_sq
variable (L κ) in
def polynomialMvPolynomial_6 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] Matrix (κ → Fin n) (κ → Fin n) R :=
  LinearMap.mk₂ R (fun u z => (2 : R) • matrixInProof_258 κ (ad L R (ad L R u *ᵥ z)) + (u ⬝ᵥ isKillingDistinct L R *ᵥ z) • 1)
    (fun _ _ _ => by simp only [addIdentity_2, add_mulVec, map_add, add_dotProduct]; module)
    (fun _ _ _ => by simp only [matrixMapSmulEq, smul_mulVec, map_smul, smul_dotProduct, smul_eq_mul]; module)
    (fun _ _ _ => by simp only [addIdentity_2, mulVec_add, map_add, dotProduct_add]; module)
    (fun _ _ _ => by simp only [matrixMapSmulEq, mulVec_smul, map_smul, dotProduct_smul, smul_eq_mul]; module)
theorem algebraMapIdentity_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.sum_apply]
theorem ringHomMapMulVecEq_2 {S : Type} [CommRing S] (f : ℤ →+* S) (u z : Fin n → ℤ) :
    (polynomialMvPolynomial_6 L κ ℤ u z).map f = polynomialMvPolynomial_6 L κ S (f ∘ u) (f ∘ z) := by
  have h1 : f ∘ (ad L ℤ u *ᵥ z) = ad L S (f ∘ u) *ᵥ (f ∘ z) := funext fun i => by
    rw [← algebraMapIdentity_2]; exact RingHom.map_mulVec f _ _ i
  have h2 : f (u ⬝ᵥ isKillingDistinct L ℤ *ᵥ z) = (f ∘ u) ⬝ᵥ isKillingDistinct L S *ᵥ (f ∘ z) := by simp [dotProduct, mulVec, isKillingDistinct]
  rw [polynomialMvPolynomial_6, polynomialMvPolynomial_6, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h1, ← h2, ← algebraMapIdentity_2, ← matrixIdentity_408]
  ext I J
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat, one_apply,
    apply_ite f, map_one, map_zero]
theorem matrixZModIdentity_22 {R : Type} [CommRing R] {g g' : Matrix (Fin n) (Fin n) R} (h : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (u z : Fin n → R) :
    matrixZMod κ g * polynomialMvPolynomial_6 L κ R u z = polynomialMvPolynomial_6 L κ R (g *ᵥ u) (g *ᵥ z) * matrixZMod κ g := by
  have h1 : (g *ᵥ u) ⬝ᵥ isKillingDistinct L R *ᵥ g *ᵥ z = u ⬝ᵥ isKillingDistinct L R *ᵥ z := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.isKillingDistinct e]
  simp only [polynomialMvPolynomial_6, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1, ← h.colIdentity,
    matrixZModEqMatrix (h _)]
theorem mulEqZero_29 {R p : Type} [CommRing R] {W : Matrix p (κ → Fin n) R} {u : Fin n → R}
    (h : ∀ i, W * polynomialMvPolynomial_6 L κ R u (Pi.single i 1) = 0) (z : Fin n → R) : W * polynomialMvPolynomial_6 L κ R u z = 0 := by
  rw [pi_eq_sum_univ' z, map_sum, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Matrix.mul_smul, h, smul_zero]

theorem mulEqOne_11 (D : Dt) {Z : MatrixMvPolynomialCondition D.n ℂ} (h : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have h1 : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans h
  simp only [Dt.e2, matrixMapNegEq, sq, neg_mul, mul_neg, neg_neg, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_assoc, h1, mul_zero, smul_zero]
  module
theorem comapIdentityIdentity_14 (u v : Fin n → ℝ) : comapIdentity (u + v) = comapIdentity u + comapIdentity v := funext fun _ => ofReal_add _ _
theorem comapIdentityIdentity_8 (u v : Fin n → ℝ) : ad L ℂ (comapIdentity u) *ᵥ comapIdentity v = comapIdentity (ad L ℝ u *ᵥ v) := by rw [comapIdentityEqOfRealHom, comapIdentityEqOfReal]
theorem ofRealHomInProof {g : Matrix (Fin n) (Fin n) ℝ} (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (g.map ofRealHom) := fun x => by
  have h1 : ∀ v, g.map ofRealHom * ad L ℂ (comapIdentity v) = ad L ℂ (g.map ofRealHom *ᵥ comapIdentity v) * g.map ofRealHom := fun v => by
    have := congrArg (·.map ofRealHom) (h v)
    simp only [Matrix.map_mul] at this
    rw [show g.map ofRealHom *ᵥ comapIdentity v = _ from (comapIdentityEqOfReal g v).symm, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
    exact this
  rw [show x = comapIdentity (fun i => (x i).re) + I • comapIdentity fun i => (x i).im from funext fun i => by simp [comapIdentity, mul_comm I]]
  simp only [addIdentity_2, matrixMapSmulEq, mulVec_add, mulVec_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem spanBoundLeK (aut : N.SubfieldCountableCondition) (D : Dt) {x h : MatrixMvPolynomialCondition D.n ℝ} (t : ConstVarSaturationData D.L x h) : ∃ η : MatrixMvPolynomialCondition D.n ℂ, ad D.L ℂ η ^ 3 = 0 ∧
    D.e2 (-η) * D.natDegreeNeEval_2 x = D.natDegreeNeEval_2 x ∧ η = comapIdentity h + I • comapIdentity (ad D.L ℝ h *ᵥ x) ∧
    ∀ u ∈ submoduleInProof_3 D.L h 1, ad D.L ℂ (D.e2 η *ᵥ comapIdentity x) *ᵥ comapIdentity u = -I • comapIdentity u := by
  obtain ⟨η, hη⟩ : ∃ η, η = comapIdentity h + I • comapIdentity (ad D.L ℝ h *ᵥ x) := ⟨_, rfl⟩
  have cn : ∀ v : MatrixMvPolynomialCondition D.n ℝ, comapIdentity (-v) = -comapIdentity v := fun v => funext fun _ => ofReal_neg _
  have h1 : ad D.L ℂ (comapIdentity x) *ᵥ η = I • η := by
    rw [hη, mulVec_add, mulVec_smul, comapIdentityIdentity_8, comapIdentityIdentity_8, t.sNeMass, mulVecDotProductEq x h, cn]
    linear_combination (norm := module) (-I_sq) • comapIdentity (ad D.L ℝ h *ᵥ x)
  have hm : -x ∈ pts D.L := ⟨by rw [matrixMapNegEq, Odd.neg_pow (n := 3) ⟨1, rfl⟩, t.mem.1], by rw [matrixMapNegEq, neg_sq]; exact t.mem.2⟩
  have h2 : ad D.L ℂ η ^ 3 = 0 := ((aut ⟨D.n, D.L, -x, hm⟩).2.2 _ (mem_connectedComponentIn hm)).2.1 η (by
    simp only [Dt.pm, Dt.ofRealIdentity_2, cn, matrixMapNegEq, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, neg_mulVec, h1, mulVec_neg,
      mulVec_smul]
    linear_combination (norm := module) (-I_sq) • η)
  have h3 := (mulIdentity_440 (comapIdentityIdentity t.mem) I_sq (U := ad D.L ℂ η) (by rw [← mulIdentity_3, h1, matrixMapSmulEq])).1
  refine ⟨η, h2, ?_, hη, ?_⟩
  · show _ * inlGtInr I _ = inlGtInr I _
    simp only [Dt.e2, Dt.ofRealIdentity_2, matrixMapNegEq, sq, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_assoc, h3, neg_zero, mul_zero,
      smul_zero, add_zero]
  have h4 : D.e2 η *ᵥ comapIdentity x = comapIdentity (x + ad D.L ℝ h *ᵥ x) - I • comapIdentity h := by
    rw [Dt.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVecDotProductEq η, h1, mulVec_neg,
      mulVec_smul, valueEqZero_5, comapIdentityIdentity_14, hη]
    linear_combination (norm := module) (-I_sq) • comapIdentity (ad D.L ℝ h *ᵥ x)
  have e := mulEqOne_11 D h2
  have h5 : ad D.L ℂ (D.e2 η *ᵥ comapIdentity x) ^ 3 = -ad D.L ℂ (D.e2 η *ᵥ comapIdentity x) := by
    rw [MvPolynomialIsHomogeneousCondition.singleIdentity_3 ((aut D).1 η h2).2 e, ← neg_mul, ← mul_neg, ← comapIdentityIdentity t.mem]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), mul_eq_one_comm.1 e, one_mul]
  rw [h4] at h5 ⊢
  obtain ⟨p, hp, q, hq, e1, -⟩ := t.rangeInclusion
  have h6Impl : ∀ u ∈ submoduleInProof_3 D.L h 1, ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u ∈ submoduleInProof_3 D.L h 1 ∧
      ad D.L ℂ (comapIdentity (x + ad D.L ℝ h *ᵥ x) - I • comapIdentity h) *ᵥ comapIdentity u = comapIdentity (ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u) - I • comapIdentity u :=
    fun u hu => ⟨by
      rw [addLeN, arithmeticEqMvPolynomial, addLeN.1 hu, mulVec_smul, mulVec_add (ad D.L ℝ h), add_eq_right, e1, mulVec_add, addLeN.1 hp,
        addLeN.1 hq, show p + q + ((1 : ℝ) • p + (-1 : ℝ) • q) = (2 : ℝ) • p by module, matrixMapSmulEq, smul_mulVec,
        t.factorialBound (submoduleMembership_16 hp hu) (by norm_num), smul_zero], by
      rw [subIdentity, matrixMapSmulEq, sub_mulVec, smul_mulVec, comapIdentityIdentity_8, comapIdentityIdentity_8, addLeN.1 hu, one_smul]⟩
  intro u hu
  have h7 := congrArg (· *ᵥ comapIdentity u) h5
  obtain ⟨a1, b1Impl⟩ := h6Impl u hu
  obtain ⟨a2, b2Impl⟩ := h6Impl _ a1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, b1Impl, b2Impl, (h6Impl _ a2).2] at h7
  generalize ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) = S at *
  have h8Impl : S *ᵥ S *ᵥ u = 0 := funext fun i => by
    have := congrArg im (congrFun h7 i)
    simp only [comapIdentity, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im, neg_im, sub_re, mul_re, I_re,
      I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  have h9Impl : S *ᵥ u = 0 := funext fun i => by
    have := congrArg re (congrFun h7 i)
    simp only [h8Impl, mulVec_zero, Pi.zero_apply, comapIdentity, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im,
      neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  rw [b1Impl, h9Impl, show comapIdentity (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 from funext fun _ => ofReal_zero, zero_sub, neg_smul]

end PureShimura.AutomorphicForms.G
