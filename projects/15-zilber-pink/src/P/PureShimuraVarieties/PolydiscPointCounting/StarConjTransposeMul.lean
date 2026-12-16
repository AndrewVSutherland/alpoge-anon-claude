import P.PureShimuraVarieties.PolydiscPointCounting.MatrixCondition
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AppendBijTheory.hMap_21
open Matrix Complex PureShimura PureShimura.MonodromyFramework.AlgImpl PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory PolydiscPointCounting
open scoped ComplexOrder MatrixOrder
variable {D : Dt} {y y₁ : MatrixMvPolynomialCondition D.n ℝ} {u v : MatrixMvPolynomialCondition D.n ℂ} {s t : ℂ}

theorem detBound (u v : MatrixMvPolynomialCondition D.n ℂ) : lamNeZero_2 D u v = u ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ v := toBilin'_apply' _ _ _
theorem flipCondition (u v : MatrixMvPolynomialCondition D.n ℂ) : lamNeZero_2 D u v = lamNeZero_2 D v u := by rw [detBound, detBound, L.traceIdentityTraceMulCommEq]
theorem mvPolynomialInProof (h : ∀ u, lamNeZero_2 D u v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (L.detNeZero D.mem) (funext fun i => by
  simpa [detBound] using h (Pi.single i 1))
theorem mulBoundInProof (a x : MatrixMvPolynomialCondition D.n ℂ) : star (ad D.L ℂ a *ᵥ x) = ad D.L ℂ (star a) *ᵥ star x := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aevalEqPolynomial_2 (y : MatrixMvPolynomialCondition D.n ℝ) : star (comapIdentity y) = comapIdentity y := funext fun _ => conj_ofReal _
theorem starIdentity_4 (u v : MatrixMvPolynomialCondition D.n ℂ) : (lamNeZero_2 D (star u) (star v)).re = (lamNeZero_2 D u v).re := by
  rw [← conj_re (lamNeZero_2 D u v)]; simp [detBound, isKillingDistinct, mulVec, dotProduct]
theorem starIdentity_2 (h : D.ofRealIdentity_2 y *ᵥ u = s • u) : D.ofRealIdentity_2 y *ᵥ star u = star s • star u := by
  rw [← star_smul, ← h, Dt.ofRealIdentity_2, mulBoundInProof, aevalEqPolynomial_2]
theorem supportIdentity (h : D.ofRealIdentity_2 y *ᵥ u = s • u) (k : D.ofRealIdentity_2 y *ᵥ v = t • v) (n : s + t ≠ 0) : lamNeZero_2 D u v = 0 := by
  have := mulIdentityOneMulVecEq (D := D) (comapIdentity y) u v
  rw [show ad D.L ℂ _ *ᵥ u = _ from h, show ad D.L ℂ _ *ᵥ v = _ from k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
theorem matrixInProof_8 (y : MatrixMvPolynomialCondition D.n ℝ) : (D.summableGtExp y).map ofReal = -(isKillingDistinct D.L ℂ * (1 + (D.ofRealIdentity_2 y * D.ofRealIdentity_2 y + D.ofRealIdentity_2 y * D.ofRealIdentity_2 y))) := by
  rw [Dt.summableGtExp, two_smul, L.ofRealIdentity_10, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom_2, sq]
  show ofRealHom.mapMatrix _ = _
  simp only [map_neg, map_mul, map_add, map_one]
  rfl
theorem measurableGtMvPolynomial (y : MatrixMvPolynomialCondition D.n ℝ) (u v : MatrixMvPolynomialCondition D.n ℂ) : u ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ v =
    -lamNeZero_2 D u (v + (D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ v + D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ v)) := by
  simp only [matrixInProof_8, detBound, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec]
theorem aIdentity (h : y ∈ D.X) (e : D.ofRealIdentity_2 y *ᵥ v = s • v) (i : s * s = -1) : isSaturatedComapDistinct D y v = (lamNeZero_2 D (star v) v).re ∧ 0 ≤ (lamNeZero_2 D (star v) v).re := by
  have a : isSaturatedComapDistinct D y v = (lamNeZero_2 D (star v) v).re := by
    rw [isSaturatedComapDistinct, measurableGtMvPolynomial, e, mulVec_smul, e, smul_smul, i]; simp
  exact ⟨a, a ▸ (le_def.1 ((L.ofRealPosDef (yMemPts_2 h).2).posSemidef.dotProduct_mulVec_nonneg v)).1⟩
variable (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition)
include hc ce
theorem fieldIdentity (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) (e : D.ofRealIdentity_2 y₁ *ᵥ v = I • v) :
    D.ofRealIdentity_2 y *ᵥ D.e2 (D.co y₁ y) *ᵥ v = I • D.e2 (D.co y₁ y) *ᵥ v := by
  obtain ⟨r1, r⟩ := rel hc ce h₁ h
  have s := shift r1
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ v = 0 :=
    submoduleExpSym (E := (D.ofRealIdentity_2 y₁).mulVecLin) (W := (ad D.L ℂ (D.co y₁ y)).mulVecLin) memOfValuationLeOne_2 (expIdentity (yMemPts_2 h₁)) s v
  have e : ad D.L ℂ (comapIdentity y₁) *ᵥ v = I • v := e
  refine k1Impl (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (expIdentity (yMemPts_2 h)) (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, L.subIdentity, L.addIdentity_2, L.matrixMapSmulEq, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.ofRealIdentity_2 y *ᵥ _)) ?_
  simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module
theorem relStarIdentityLe (h : y ∈ D.X) (h₁ : y₁ ∈ D.X) (e : MatrixMvPolynomialCondition D.n ℂ) : isSaturatedComapDistinct D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ isSaturatedComapDistinct D y (D.pm y *ᵥ e) := by
  obtain ⟨β, hβ, -, x⟩ := evalIffAeval hc ce h₁ h
  have r := (rel hc ce h₁ h).1
  have w1Impl := mulVecSmulMulVecSubEq (yMemPts_2 h₁) (D.e2 (-D.co y₁ y) *ᵥ e)
  have b1Impl := starIdentity_2 w1Impl
  have u1 := mulVecSmulMulVecSubEq (yMemPts_2 h) e
  have frameInProof_97 : star (-I) = I := by simp
  have hStarIdentity_4 : star I = -I := by simp
  rw [frameInProof_97] at b1Impl
  have B1Impl := fieldIdentity hc ce h₁ h b1Impl
  have n : lamNeZero_2 D (D.e2 (D.co y₁ y) *ᵥ star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y *ᵥ e) =
      lamNeZero_2 D (star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) := by
    rw [mapSmulMapSubEq y, vIdentity_6 B1Impl, mapSmulMapSubEq y₁, vIdentity_6 b1Impl]
    generalize star (D.pm y₁ *ᵥ _) = b
    simp only [Dt.e2, L.matrixMapNegEq, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mul_neg, neg_mulVec, ← mulVec_mulVec, map_add, map_smul,
      map_neg, mulIdentityOneMulVecEq, neg_neg, LinearMap.add_apply, LinearMap.smul_apply]
  have a : ad D.L ℂ (comapIdentity β) = (2 : ℂ)⁻¹ • (ad D.L ℂ (D.co y₁ y) + ad D.L ℂ (star (D.co y₁ y))) := by
    rw [← L.addIdentity_2, ← L.matrixMapSmulEq, x, Lie.xiImpl, star_add, star_smul, aevalEqPolynomial_2, aevalEqPolynomial_2, hStarIdentity_4]
    exact congrArg _ (by module)
  rw [(aIdentity h₁ w1Impl memOfValuationLeOne_2).1, (aIdentity h u1 memOfValuationLeOne_2).1]
  generalize D.pm y₁ *ᵥ _ = w, D.pm y *ᵥ e = u at *
  generalize D.co y₁ y = ξ at *
  obtain ⟨k, hk⟩ : ∃ k, ad D.L ℂ ξ *ᵥ star w = k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ k = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (2 : ℂ)⁻¹ • ad D.L ℂ (star ξ) *ᵥ k = d := ⟨_, rfl⟩
  have k1Impl : D.ofRealIdentity_2 y₁ *ᵥ k = (0 : ℂ) • k := by
    rw [← hk, Dt.ofRealIdentity_2, shift r, show ad D.L ℂ _ *ᵥ star w = _ from b1Impl, mulVec_smul]; module
  have c1 : D.ofRealIdentity_2 y₁ *ᵥ c = -I • c := by
    rw [← hc, mulVec_smul, Dt.ofRealIdentity_2, shift r, show ad D.L ℂ _ *ᵥ k = _ from k1Impl, mulVec_smul]; module
  have d1 : D.ofRealIdentity_2 y₁ *ᵥ d = I • d := by
    rw [← hd, mulVec_smul, Dt.ofRealIdentity_2, shift (starIdentity_2 r), show ad D.L ℂ _ *ᵥ k = _ from k1Impl, mulVec_smul, frameInProof_97]; module
  have B : D.e2 ξ *ᵥ star w = star w + k + c := by
    rw [Dt.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hk, hc]
  have ackBound_6 : ad D.L ℂ (comapIdentity β) *ᵥ k = c + d := by rw [a, smul_mulVec, add_mulVec, smul_add, hc, hd]
  have p1 := (le_def.1 ((L.ofRealPosDef hβ.2).posSemidef.dotProduct_mulVec_nonneg k)).1
  have k2Impl : ∀ z, lamNeZero_2 D (star k) (D.ofRealIdentity_2 y₁ *ᵥ z) = 0 := fun z => by
    rw [Dt.ofRealIdentity_2, mulIdentityOneMulVecEq, show ad D.L ℂ _ *ᵥ star k = _ from starIdentity_2 k1Impl]; simp
  rw [show (Lie.matrixInProof_17 D.L y₁ * (1 - ad D.L ℝ β ^ 2) : FlipCondition D.n ℝ).map ofReal = (D.summableGtExp y₁).map ofReal * (1 - ad D.L ℂ (comapIdentity β) * ad D.L ℂ (comapIdentity β)) by
    rw [comapIdentityEqOfRealHom_2, sq]
    show ofRealHom.mapMatrix _ = _
    simp only [map_sub, map_mul, map_one]
    rfl, ← mulVec_mulVec, measurableGtMvPolynomial, map_add, map_add, k2Impl, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, mulIdentityOneMulVecEq, ackBound_6, ← aevalEqPolynomial_2 β, ← mulBoundInProof, ackBound_6] at p1
  have B2Impl := starIdentity_2 B1Impl
  rw [hStarIdentity_4] at B2Impl
  have p2 := (aIdentity h (v := u - star (D.e2 ξ *ᵥ star w)) (by rw [mulVec_sub, u1, B2Impl, smul_sub]) memOfValuationLeOne_2).2
  have p3Impl := (aIdentity h₁ d1 I_mul_I).2
  have q := starIdentity_4 u (D.e2 ξ *ᵥ star w)
  rw [flipCondition u, n] at q
  rw [star_sub, star_star, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, n, sub_re, sub_re, sub_re, q,
    flipCondition (D.e2 ξ *ᵥ star w), B] at p2
  have i1Impl : I + I ≠ 0 := by simp [← two_mul]
  have i2Impl : -I + -I ≠ 0 := by simp [← two_mul]
  simp only [star_add, star_star, map_add, LinearMap.add_apply, flipCondition w (star w), supportIdentity w1Impl k1Impl (by simp), supportIdentity w1Impl c1 i2Impl, supportIdentity (starIdentity_2 k1Impl) b1Impl (by simp),
    supportIdentity (starIdentity_2 k1Impl) c1 (by simp), supportIdentity (starIdentity_2 c1) b1Impl (frameInProof_97.symm ▸ i1Impl), supportIdentity (starIdentity_2 c1) k1Impl (by simp), supportIdentity (starIdentity_2 c1) d1 (frameInProof_97.symm ▸ i1Impl),
    supportIdentity (starIdentity_2 d1) c1 (hStarIdentity_4.symm ▸ i2Impl), add_re, sub_re, neg_re, zero_re] at p1 p2
  linarith
theorem injectivePolynomial : BijOnClosedCondition := fun D y h y₁ h₁ e => by
  have := aIdentity h (mulVecSmulMulVecSubEq (yMemPts_2 h) e) memOfValuationLeOne_2
  linarith [relStarIdentityLe hc ce h h₁ e, this.1, this.2]

omit hc ce in
theorem tendstoGtAtTop_2 {n : ℕ} {Q W Z : FlipCondition n ℂ} (q : Q.PosDef) (e : Zᴴ * Q * Z = Q * W) (t : W.trace = 0) : Z = 0 := by
  obtain ⟨B, b, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 q.isStrictlyPositive
  obtain ⟨B', b1Impl⟩ := b.exists_right_inv
  have b2Impl := mul_eq_one_comm.1 b1Impl
  have b3Impl : B'ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, b1Impl, conjTranspose_one]
  rw [star_eq_conjTranspose] at e
  have : B * Z * B' = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [conjTranspose_mul, conjTranspose_mul, show B'ᴴ * (Zᴴ * Bᴴ) * (B * Z * B') = B * W * B' by
      linear_combination (norm := noncomm_ring) B'ᴴ * e * B' + b3Impl * B * W * B', trace_mul_comm, ← mul_assoc, b2Impl, one_mul, t])
  linear_combination (norm := noncomm_ring) B' * this * B - b2Impl * Z * B' * B - Z * b2Impl
theorem mid (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : GaloisActionOnPoints.OfRealCondition) : SubmoduleSubmoduleAnalyticAt := fun D => by
  obtain ⟨E, i, -⟩ := epImpl D
  obtain ⟨e1, e2, -⟩ := epsilonMulVecMulVec D E i
  have e3Impl : ∀ A : FlipCondition D.n ℂ, (∀ y ∈ D.X, A *ᵥ comapIdentity y = 0) → A * E.map ofReal = 0 := fun A h => Matrix.ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, zero_mulVec, show (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single j 1) from funext fun k => by
      simp [comapIdentity, Pi.single_apply, apply_ite ofReal], ← L.comapIdentityEqOfReal]
    exact (Submodule.span_le (p := LinearMap.ker ((A.mulVecLin.restrictScalars ℝ).comp (ofRealAmToLinearMap _)))).2 h (i.2 _).1
  have e4 : (E.map ofReal)ᴴ = (E.map ofReal)ᵀ := Matrix.ext fun _ _ => conj_ofReal _
  have eeImpl : E.map ofReal * E.map ofReal = E.map ofReal := (map_mul ofRealHom.mapMatrix E E).symm.trans (congrArg _ e1)
  have finiteIndexInProof_19 : E.map ofReal * D.ofRealIdentity_2 D.y₀ = D.ofRealIdentity_2 D.y₀ := (e2 _).1.trans (by rw [← L.comapIdentityEqOfReal, i.1 _ memConnectedComponentInMemMem]; rfl)
  generalize E.map ofReal = E at *
  have cm : ∀ x, E * ad D.L ℂ x = ad D.L ℂ x * E := fun x => (e2 x).1.trans (e2 x).2.symm
  have subringInProof_20 : E * D.ofRealIdentity_2 D.y₀ = D.ofRealIdentity_2 D.y₀ * E := cm _
  refine ⟨1 - E, _, by linear_combination (norm := noncomm_ring) eeImpl, fun x => by rw [sub_mul, mul_sub, cm, one_mul, mul_one],
    by rw [sub_mul, finiteIndexInProof_19, one_mul, sub_self], nonsing_inv_mul _ (Ne.isUnit fun d => ?_)⟩
  obtain ⟨x, x0, z⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ v, D.pm D.y₀ *ᵥ v + D.natDegreeNeEval_2 D.y₀ *ᵥ v = -(D.ofRealIdentity_2 D.y₀ *ᵥ D.ofRealIdentity_2 D.y₀ *ᵥ v) := fun v => by rw [ofRealIdentity_9, addIdentity_116]; module
  have t : ∀ u, (D.pm D.y₀ * ad D.L ℂ u * D.pm D.y₀ * ad D.L ℂ x).trace + lamNeZero_2 D u ((1 - E) *ᵥ x) +
      2⁻¹ * lamNeZero_2 D u (D.ofRealIdentity_2 D.y₀ *ᵥ D.ofRealIdentity_2 D.y₀ *ᵥ x) = 0 := fun u => by
    have := congrArg (lamNeZero_2 D u) z
    rw [sub_mulVec, add_mulVec, smul_mulVec, add_mulVec, pp, map_sub, map_add, map_smul, map_neg, map_zero, detBound, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (L.detNeZero D.mem).isUnit] at this
    rw [← this, smul_neg, sub_neg_eq_add]
    congr 2
    simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have cp : ∀ A, D.ofRealIdentity_2 D.y₀ * A = A * D.ofRealIdentity_2 D.y₀ → D.pm D.y₀ * A = A * D.pm D.y₀ := fun A (h : Commute _ _) =>
    (((h.smul_left I).sub_left (h.pow_left 2)).smul_left _ : Commute _ _)
  have jp : D.ofRealIdentity_2 D.y₀ * D.pm D.y₀ = -I • D.pm D.y₀ := L.mvPolynomialIdentity_4 fun u v => by rw [← mulVec_mulVec, mulVecSmulMulVecSubEq D.mem, smul_mulVec]
  have pj := (cp _ rfl).trans jp
  have j0Impl : D.ofRealIdentity_2 D.y₀ *ᵥ x = 0 := mvPolynomialInProof fun u => by
    have := t (ad D.L ℂ (comapIdentity D.y₀) *ᵥ u)
    rw [L.mulIdentity_3, ← Dt.ofRealIdentity_2, mul_sub, sub_mul, ← mul_assoc, pj, mul_assoc _ (_ * _), mul_assoc _ (D.ofRealIdentity_2 _), jp, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (D.pm _), sub_self, zero_mul, trace_zero, Dt.ofRealIdentity_2, flipCondition (_ *ᵥ u), flipCondition (_ *ᵥ u), mulIdentityOneMulVecEq, mulIdentityOneMulVecEq,
      expIdentity D.mem, mulVec_mulVec, ← Dt.ofRealIdentity_2, mul_sub, ← subringInProof_20, finiteIndexInProof_19, flipCondition (-_)] at this
    simpa using this
  have caImpl : ∀ x, D.ofRealIdentity_2 D.y₀ *ᵥ x = 0 → D.ofRealIdentity_2 D.y₀ * ad D.L ℂ x = ad D.L ℂ x * D.ofRealIdentity_2 D.y₀ := fun x h =>
    sub_eq_zero.1 ((L.mulIdentity_3 _ x).symm.trans ((congrArg _ h).trans L.valueEqZero))
  have a1 := caImpl x j0Impl
  have a2 := caImpl (star x) (by rw [Dt.ofRealIdentity_2, ← aevalEqPolynomial_2, ← mulBoundInProof, ← Dt.ofRealIdentity_2, j0Impl, star_zero])
  have h0 : ∀ a, (ad D.L ℂ a)ᴴ * isKillingDistinct D.L ℂ = -(isKillingDistinct D.L ℂ * ad D.L ℂ (star a)) := fun a =>
    (congrArg (· * _) (by ext p q; simp [ad, Matrix.sum_apply])).trans (L.mulIdentity_13 _)
  have h1 : (D.ofRealIdentity_2 D.y₀)ᴴ * isKillingDistinct D.L ℂ = -(isKillingDistinct D.L ℂ * D.ofRealIdentity_2 D.y₀) := by rw [Dt.ofRealIdentity_2, h0, aevalEqPolynomial_2]
  have h2 : (D.pm D.y₀ + (1 - E))ᴴ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * (D.pm D.y₀ + (1 - E)) := by
    have : Eᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * E := L.mvPolynomialIdentity_4 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, L.traceIdentity, L.traceIdentity, ← (e2 u).2, ← (e2 v).1, mul_assoc]
    simp only [Dt.pm, sq, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one, e4, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, this, mul_neg, ← mul_assoc _ (isKillingDistinct D.L ℂ), neg_mul, neg_neg]
    simp
  have epImpl : E * D.pm D.y₀ = D.pm D.y₀ := by simp only [Dt.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, finiteIndexInProof_19]
  have valuationLtOne_3 := (cp E subringInProof_20.symm).trans epImpl
  have id := L.mulIdentity_150 (D := D) D.mem
  have tr := t (star x)
  rw [j0Impl, mulVec_zero, map_zero, mul_zero, add_zero, detBound, L.traceIdentity, sub_mulVec, one_mulVec, L.subIdentity, ← (e2 x).2, ← trace_add] at tr
  have p1 := cp _ a1
  have p2 := cp _ a2
  have h3 := h0 x
  have q1Impl := cm x
  have q2Impl := cm (star x)
  have z0 : ad D.L ℂ x * (D.pm D.y₀ + (1 - E)) = 0 := by
    refine tendstoGtAtTop_2 (L.ofRealPosDef (M := D.summableGtExp D.y₀) D.mem.2) ?_ ((trace_neg _).trans (neg_eq_zero.2 tr))
    have isPrimeInProof_24 := cp _ rfl
    rw [matrixInProof_8, conjTranspose_mul]
    generalize ad D.L ℂ x = A, ad D.L ℂ (star x) = A', D.ofRealIdentity_2 D.y₀ = J, D.pm D.y₀ = P, isKillingDistinct D.L ℂ = K at *
    have c1 : Commute (P + (1 - E)) (A' * (1 + (J * J + J * J)) * A) := by
      have : ∀ X, P * X = X * P → E * X = X * E → Commute (P + (1 - E)) X := fun X (a : Commute _ _) (b : Commute _ _) =>
        a.add_left ((Commute.one_left X).sub_left b)
      have j := (this J isPrimeInProof_24 subringInProof_20).mul_right (this J isPrimeInProof_24 subringInProof_20)
      exact ((this _ p2 q2Impl).mul_right ((Commute.one_right _).add_right (j.add_right j))).mul_right (this _ p1 q1Impl)
    have c2 : Commute A' (1 + (J * J + J * J)) :=
      have j := (Commute.symm a2).mul_right (Commute.symm a2)
      (Commute.one_right _).add_right (j.add_right j)
    have c3Impl : (P + (1 - E)) * (P + (1 - E)) = P + (1 - E) := by linear_combination (norm := noncomm_ring) id + eeImpl - epImpl - valuationLtOne_3
    have ofNatCond : P * A' * P * A + A' * (A - A * E) = A' * A * (P + (1 - E)) := by
      linear_combination (norm := noncomm_ring) p2 * P * A + A' * id * A + A' * p1
    rw [ofNatCond]
    generalize P + (1 - E) = N, 1 + (J * J + J * J) = T at *
    linear_combination (norm := noncomm_ring) -(Nᴴ * h3 * T * A * N) + h2 * A' * T * A * N + K * c1.eq * N + K * A' * T * A * c3Impl +
      K * c2.eq * A * N
  have z1Impl : ad D.L ℂ x * D.pm D.y₀ = 0 := by
    linear_combination (norm := noncomm_ring) z0 * D.pm D.y₀ - ad D.L ℂ x * id + ad D.L ℂ x * epImpl
  have z2Impl : ∀ v, ad D.L ℂ x *ᵥ D.natDegreeNeEval_2 D.y₀ *ᵥ v = 0 := fun v => mvPolynomialInProof fun u => by
    rw [mulIdentityOneMulVecEq, flipCondition, ← mapSmulMapSubEq, mulVec_mulVec, p1, z1Impl, zero_mulVec, map_zero, neg_zero]
  refine x0 (L.xEqZero_2 D.mem ?_)
  have powMemAddSubmonoid := e3Impl (ad D.L ℂ x) fun y h => by
    obtain ⟨β, b, rfl, -⟩ := evalIffAeval hc ce memConnectedComponentInMemMem h
    have k : ad D.L ℂ x *ᵥ comapIdentity β = 0 := by
      have := congrArg (ad D.L ℂ x *ᵥ ·) (pp (comapIdentity β))
      simp only [mulVec_add, z2Impl, mulVec_mulVec _ _ (D.pm _), z1Impl, zero_mulVec, add_zero, Dt.ofRealIdentity_2, comapIdentityIdentity_10, idealIffPow.1 b.1] at this
      rwa [comapIdentityIdentity_25, map_neg, neg_neg, eq_comm] at this
    have c : ad D.L ℂ x * ad D.L ℂ (comapIdentity β) = ad D.L ℂ (comapIdentity β) * ad D.L ℂ x :=
      sub_eq_zero.1 ((L.mulIdentity_3 x _).symm.trans ((congrArg _ k).trans L.valueEqZero))
    have n := congrArg ofRealHom.mapMatrix (nonsing_inv_mul _ (mvPolynomialIdentity b).isUnit)
    rw [Lie.polynomialInProof_2, L.comapIdentityEqOfReal, mulVec_mulVec]
    show (_ * ofRealHom.mapMatrix _) *ᵥ _ = _
    simp only [map_mul, map_sub, map_add, map_one, ← comapIdentityEqOfRealHom_2] at n ⊢
    have n' := mul_eq_one_comm.1 n
    generalize ofRealHom.mapMatrix (1 - ad D.L ℝ β)⁻¹ = N at *
    rw [show ad D.L ℂ x * (N * (1 + ad D.L ℂ (comapIdentity β))) = N * (1 + ad D.L ℂ (comapIdentity β)) * ad D.L ℂ x by
      linear_combination (norm := noncomm_ring) -(n * ad D.L ℂ x * N * (1 + ad D.L ℂ (comapIdentity β))) + N * c * N * (1 + ad D.L ℂ (comapIdentity β)) +
        N * ad D.L ℂ x * n' * (1 + ad D.L ℂ (comapIdentity β)) + N * c, ← mulVec_mulVec, L.mulVecDotProductEq, show ad D.L ℂ _ *ᵥ x = _ from j0Impl, neg_zero, mulVec_zero]
  linear_combination (norm := noncomm_ring) z0 - z1Impl + powMemAddSubmonoid

end PureShimuraBounds.AppendBijTheory.hMap_21
