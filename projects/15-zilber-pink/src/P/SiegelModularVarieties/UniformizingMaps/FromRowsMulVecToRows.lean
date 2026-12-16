import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear
import P.PureShimuraVarieties.AdicGaloisImages.YExt

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.ComapIdentityIsGaloisCondition
open Matrix Complex PureShimura
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl matrixInProof_36 matrixInProof_37)
open SiegelModularVarieties.SequenceOfBlowupsCondition (isTranscendenceBasisEqTrdeg sym)
open OptimalSubvarieties (analyticAtIdentity bkImpl SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition matrixInProof_12 rankLeMinpoly morGt ssImpl detEqUniv subringInProof_9 subalgebraInProof_3 e3Impl)
section
variable {g r : ℕ} {R R' : Type} [Field R] [Field R'] (f : R →+* R')
theorem matrixMvPolynomial : (J (Fin g) R).map f = J (Fin g) R' := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem auxData (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) : (analyticAtIdentity c a v S).map f = analyticAtIdentity (f c) (a.map f) (v.map f) (S.map f) := by
  have := fun i j => show f (J (Fin g) R i j) = _ from congrFun (congrFun (matrixMvPolynomial f) i) j
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
    simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, this, mul_apply, one_apply, apply_ite f]
theorem zMod_10 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B := Matrix.map_mul (f := ofRealHom)
end
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜] {H H₀ X : 𝒜}
theorem mvPolynomialInProof (h : H * H = -1) : (H - I • 1) * H = -I • (H - I • 1) ∧ H * (H + I • 1) = I • (H + I • 1) ∧
    (H - I • 1) * (H + I • 1) = 0 ∧ (H + I • 1) * (H - I • 1) = 0 := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> simp
theorem k1Impl (h : H * H = -1) (Z : 𝒜) : (H - I • 1) * (H * Z - Z * H + (2 * I) • Z) * (H + I • 1) = 0 := by
  obtain ⟨a, b, -⟩ := mvPolynomialInProof h
  generalize H - I • 1 = P at *
  generalize H + I • 1 = Q at *
  rw [mul_add, mul_sub, ← mul_assoc, a, add_mul, sub_mul, mul_assoc P (Z * H), mul_assoc Z, b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  module
theorem k2Impl (h : H * H = -1) (e : H * X - X * H = -(2 * I) • X) : H * X = -I • X ∧ X * H = I • X := by
  have a : H * _ = H * _ := congrArg (H * ·) e
  have b : _ * H = _ * H := congrArg (· * H) e
  rw [mul_sub, ← mul_assoc, h, mul_smul_comm, neg_one_mul] at a
  rw [sub_mul, mul_assoc X, h, smul_mul_assoc, mul_neg_one, mul_assoc] at b
  have s : H * X + X * H = 0 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1
    (by linear_combination (norm := module) a + b)
  exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • s,
    by linear_combination (norm := module) (2 : ℂ)⁻¹ • s - (2 : ℂ)⁻¹ • e⟩
theorem k3 (h : H * H = -1) (h₀ : H₀ * H₀ = -1) (u : IsUnit (H + H₀)) (x : X * H₀ = I • X) {c : ℂ}
    (e : (H - I • 1) * (c • H₀ + X) * (H + I • 1) = 0) : (H - I • 1) * (c • (H₀ + I • 1) + X) = 0 := u.mul_left_eq_zero.1 (by
  rw [show H + H₀ = (H + I • 1) + (H₀ - I • 1) by abel, mul_add _ (H + I • 1), mul_assoc _ _ (H₀ - I • 1), add_mul _ X, smul_mul_assoc,
    (mvPolynomialInProof h₀).2.2.2, mul_sub X, x, mul_smul_comm, mul_one, sub_self, smul_zero, add_zero, mul_zero, add_zero, smul_add, add_right_comm,
    mul_add _ _ (c • I • 1), add_mul _ _ (H + I • 1), e, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
    (mvPolynomialInProof h).2.2.1, smul_zero, smul_zero, add_zero])
end
variable {g r : ℕ} {T T' : Pt (g + r)}
section
variable {R : Type} [Field R] {c : R} {a : matrixSymplecticGroup g R} {v : subringInProof_9 g r R} {S : subalgebraInProof_3 r R} {X : matrixSymplecticGroup (g + r) R}
def constantCoeffEqAdd {R : Type} (X : matrixSymplecticGroup (g + r) R) : subalgebraInProof_3 r R := X.submatrix (fun i => e3Impl g r (.inr (.inl i))) fun j => e3Impl g r (.inr (.inr j))
theorem sIdentity_22 : constantCoeffEqAdd (analyticAtIdentity c a v S) = S := by ext; simp [constantCoeffEqAdd, analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
theorem inlIdentity_56 (i j) : analyticAtIdentity c a v S (e3Impl g r (.inl i)) (e3Impl g r (.inl j)) = a i j := by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
theorem inlIdentity_18 (i j) : analyticAtIdentity c a v S (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j))) = v i j := by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
theorem detNeZero_38 (hc : c ≠ 0) (ha : a.det ≠ 0) : (analyticAtIdentity c a v S).det ≠ 0 := by
  rw [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, det_reindex_self]
  intro e
  obtain ⟨u, ne, h⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨p, l, t, rfl⟩ : ∃ p l t, u = Sum.elim p (Sum.elim l t) :=
    ⟨u ∘ .inl, u ∘ .inr ∘ .inl, u ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec, zero_mulVec, zero_add,
    smul_mulVec, one_mulVec] at h
  obtain rfl : t = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inr j))
  obtain rfl : p = 0 := eq_zero_of_mulVec_eq_zero ha (funext fun i => by simpa using congrFun h (.inl i))
  obtain rfl : l = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inl j))
  exact ne (by simp)
theorem ringHomEqSupport [CharZero R] : X * analyticAtIdentity 1 0 0 0 - analyticAtIdentity 1 0 0 0 * X = (2 : R) • X ↔ X = analyticAtIdentity 0 0 0 (constantCoeffEqAdd X) := by
  rw [show (analyticAtIdentity 1 0 0 0 : matrixSymplecticGroup (g + r) R) = diagonal (Sum.elim 0 (Sum.elim (-1) 1) ∘ (e3Impl g r).symm) by
    ext i j
    obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
      simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, diagonal_apply, one_apply, apply_ite (Neg.neg : R → R)], ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (X i j), ← sub_mul, mul_eq_mul_right_iff]
  obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
    simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, constantCoeffEqAdd] <;> norm_num
end
section
variable (l : coefficientNormImpl) (M : SubringSubalgebraCondition) (NumberFieldValuationCondition : DetMatrixCondition) (h : T ∈ detEqUniv g r)
include NumberFieldValuationCondition h
theorem mulEqMatrix : OptimalSubvarieties.grImpl T * OptimalSubvarieties.grImpl T = -1 ∧ OptimalSubvarieties.grImpl T * matrixInProof_37 T = I • matrixInProof_37 T ∧ matrixInProof_36 T * OptimalSubvarieties.grImpl T = -I • matrixInProof_36 T := by
  have u := (NumberFieldValuationCondition g r T h).1.isUnit
  refine ⟨?_, (((NumberFieldValuationCondition g r T h).2.1 _).2 rfl).1, ?_⟩
  · rw [OptimalSubvarieties.grImpl, mul_assoc, mul_assoc (OptimalSubvarieties.vEqZero T), mul_assoc (OptimalSubvarieties.vEqZero T), nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc _ _ (OptimalSubvarieties.vEqZero T)⁻¹,
      show fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) = (-1 : matrixSymplecticGroup (g + r) ℂ) by
        simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg], neg_one_mul, mul_neg, mul_nonsing_inv _ u]
  · rw [OptimalSubvarieties.grImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show matrixInProof_36 T * OptimalSubvarieties.vEqZero T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) =
      -I • (matrixInProof_36 T * OptimalSubvarieties.vEqZero T) by
      rw [OptimalSubvarieties.vEqZero, mul_fromCols, show matrixInProof_36 T * matrixInProof_37 T = 0 by simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows], fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
include M
theorem morGtIdentity_8 : (OptimalSubvarieties.grImpl T).map re = analyticAtIdentity 0 (ofRealIdentity (rankLeMinpoly T)) (-(ofRealIdentity (rankLeMinpoly T) * morGt T))
    (-((2 : ℝ) • (ssImpl T).map im) - (2 : ℝ)⁻¹ • bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T)) ∧ (OptimalSubvarieties.grImpl T).map im = analyticAtIdentity 1 0 (morGt T) ((2 : ℝ) • (ssImpl T).map re) := by
  suffices e : OptimalSubvarieties.grImpl T = matrixInProof_12 _ + I • matrixInProof_12 _ by rw [e]; constructor <;> ext <;> simp [matrixInProof_12] <;> rfl
  rw [(NumberFieldValuationCondition g r T h).2.2.1, show ∀ c a v S, matrixInProof_12 (analyticAtIdentity c a v S : matrixSymplecticGroup (g + r) ℝ) = _ from auxData ofRealHom,
    show ∀ c a v S, matrixInProof_12 (analyticAtIdentity c a v S : matrixSymplecticGroup (g + r) ℝ) = _ from auxData ofRealHom, ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
  generalize ofRealIdentity (rankLeMinpoly T) * morGt T = w
  generalize bkImpl (morGt T) w = b
  congr 1
  · simp
  all_goals ext; apply Complex.ext <;> simp [matrixInProof_12]
include l
theorem mulIdentity_238 : (OptimalSubvarieties.grImpl T).map im * (OptimalSubvarieties.grImpl T).map re - (OptimalSubvarieties.grImpl T).map re * (OptimalSubvarieties.grImpl T).map im = analyticAtIdentity 0 0 0 ((4 : ℝ) • (ssImpl T).map im) := by
  rw [(morGtIdentity_8 M NumberFieldValuationCondition h).1, (morGtIdentity_8 M NumberFieldValuationCondition h).2, ((M g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SubringIsHomogeneousOneData]) ((l g).1 (rankLeMinpoly T) h.2).2.1,
    show ∀ w, bkImpl (morGt T) (-w) = -bkImpl (morGt T) w from fun w => by simp [bkImpl, sub_eq_add_neg, add_comm]]
  congr 1
  · simp
  · simp
  · module
variable (h' : T' ∈ detEqUniv g r)
include h'
theorem isUnitInProof_52 : IsUnit (OptimalSubvarieties.grImpl T + OptimalSubvarieties.grImpl T') := by
  rw [(NumberFieldValuationCondition g r T h).2.2.1, (NumberFieldValuationCondition g r T' h').2.2.1, ← one_smul ℂ (analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T'))) _ _), ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1,
    isUnit_iff_isUnit_det]
  refine (detNeZero_38 (by simp [← two_mul]) ?_).isUnit
  have p := (((l g).1 (rankLeMinpoly T) h.2).2.2.1.add ((l g).1 (rankLeMinpoly T') h'.2).2.2.1).det_pos.ne'
  rw [SiegelModularVarieties.matrixInProof_17, SiegelModularVarieties.matrixInProof_17, ← neg_add, ← mul_add, ← neg_mul, det_mul] at p
  rw [one_smul, show matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) + matrixInProof_12 (ofRealIdentity (rankLeMinpoly T')) = ofRealHom.mapMatrix (ofRealIdentity (rankLeMinpoly T) + ofRealIdentity (rankLeMinpoly T')) from
    (map_add ofRealHom.mapMatrix _ _).symm,
    ← RingHom.map_det]
  exact ofReal_ne_zero.2 (right_ne_zero_of_mul p)
theorem morGtIdentity_14 {S : subalgebraInProof_3 r ℂ} (e : OptimalSubvarieties.grImpl T' = OptimalSubvarieties.grImpl T + (analyticAtIdentity 0 0 0 S * OptimalSubvarieties.grImpl T - OptimalSubvarieties.grImpl T * analyticAtIdentity 0 0 0 S)) :
    rankLeMinpoly T' = rankLeMinpoly T ∧ morGt T' = morGt T ∧ ssImpl T' = ssImpl T + S := by
  have p : SubringIsHomogeneousOneData (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) := by
    have := congrArg ofRealHom.mapMatrix ((l g).1 _ h.2).2.1
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply _ (J _ _), matrixMvPolynomial] at this
  rw [(NumberFieldValuationCondition g r T h).2.2.1, (NumberFieldValuationCondition g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SubringIsHomogeneousOneData]) p, ← one_smul ℂ (analyticAtIdentity 0 _ _ _),
    ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : rankLeMinpoly T' = rankLeMinpoly T := (l g).2.1 h'.2 h.2 (Matrix.map_injective ofReal_injective
    (show matrixInProof_12 (ofRealIdentity (rankLeMinpoly T')) = matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) by simpa using e.2.1))
  have b : morGt T' = morGt T := Matrix.ext fun i j => by simpa [matrixInProof_12] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, show ∀ w : subringInProof_9 g r ℂ, bkImpl 0 w = 0 from fun w => by simp [bkImpl]] at c
  exact ⟨a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination (norm := module) c)⟩
end
theorem row (NumberFieldValuationCondition : DetMatrixCondition) (h : T ∈ detEqUniv g r) (h' : T' ∈ detEqUniv g r) {X : matrixSymplecticGroup (g + r) ℂ} (p1 : (OptimalSubvarieties.grImpl T' + I • 1) * X = 0)
    (p2 : (OptimalSubvarieties.grImpl T - I • 1) * (OptimalSubvarieties.grImpl T' + I • 1 + X) = 0) (i) : let V := (OptimalSubvarieties.grImpl T' + I • 1 + X) * matrixInProof_37 T'
    V.toRows₂ᵀ.det ≠ 0 ∧ V.toRows₂ᵀ *ᵥ T i = V.toRows₁ i := by
  have q1Impl := congrArg (fun P : matrixSymplecticGroup (g + r) ℂ => matrixInProof_36 T * P * matrixInProof_37 T') p2
  beta_reduce at q1Impl
  have q2Impl : (OptimalSubvarieties.grImpl T' + I • 1) * matrixInProof_37 T' = (I + I) • matrixInProof_37 T' := by
    rw [Matrix.add_mul, (mulEqMatrix NumberFieldValuationCondition h').2.1, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have q3Impl : (OptimalSubvarieties.grImpl T' + I • 1) * ((OptimalSubvarieties.grImpl T' + I • 1 + X) * matrixInProof_37 T') = ((I + I) * (I + I)) • matrixInProof_37 T' := by
    rw [← Matrix.mul_assoc, mul_add _ _ X, p1, add_zero, Matrix.mul_assoc, q2Impl, Matrix.mul_smul, q2Impl, smul_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, (mulEqMatrix NumberFieldValuationCondition h).2.2, Matrix.mul_smul, Matrix.mul_one, ← sub_smul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, smul_eq_zero_iff_right (by simp [Complex.ext_iff]; norm_num)] at q1Impl
  generalize (OptimalSubvarieties.grImpl T' + I • 1 + X) * matrixInProof_37 T' = V at *
  rw [← fromRows_toRows V, matrixInProof_36, fromCols_mul_fromRows, one_mul, neg_mul, add_neg_eq_zero] at q1Impl
  refine ⟨fun d => ?_, by rw [q1Impl, mulVec_transpose]; rfl⟩
  obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 ((det_transpose _).symm.trans d)
  have := congrArg (· *ᵥ c) q3Impl
  beta_reduce at this
  rw [← mulVec_mulVec, ← fromRows_toRows V, fromRows_mulVec, q1Impl, ← mulVec_mulVec, q, mulVec_zero, Sum.elim_zero_zero, mulVec_zero] at this
  exact ne (funext fun j => by simpa [matrixInProof_37, smul_mulVec, fromRows_mulVec, ← two_mul] using congrFun this (.inr j))
end MixedShimura.ComapIdentityIsGaloisCondition
