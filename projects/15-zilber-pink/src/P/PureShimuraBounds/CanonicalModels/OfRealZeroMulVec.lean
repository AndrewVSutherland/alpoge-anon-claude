import P.PureShimuraBounds.CanonicalModels.MulLinearMapHd

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.DetZeroAddEqZeroIffNegEqTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.MatrixPosDefCondition Function LeOfAddLeLeftIffOfFalseTheory
open W (IsStarProjectionCondition)
open InvariantKernel (isAlgebraicIff mvPowerSeries_2 MatrixZModCondition ModelClosedConditionCondition mvPolynomialInProof_22)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition StarCastGtCondition)
open AutomorphicForms.P (mvPolynomialEqSum arithmeticActionMembership normLeC)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open Z.submonoidCondition (ofRealInProof ofRealInProof_2 mulIdentity_64 idealIdentity_7 ofRealEqOne_2)
section
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : MatrixMvPolynomialCondition D.n ℝ} {x y : MatrixMvPolynomialCondition H.n ℝ}
structure addCasesSym (H D : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : MatrixMvPolynomialCondition D.n ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  zeroLocusGt : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
namespace addCasesSym
variable (h : addCasesSym H D φ z)
include h
theorem pm (y : MatrixMvPolynomialCondition H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  have a : D.ofRealIdentity_2 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.ofRealIdentity_2 y := by
    rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, ← ofRealIdentity_7, ← ofRealIdentity_7, addIdentity_2, Matrix.add_mul, h.hom, h.zeroLocusGt, add_zero]
  mulIdentity_90 _ (mulIdentity_153 (mulIdentity_90 I a) (powIdentity_80 a))
theorem comapIdentityIdentity_39 (y : MatrixMvPolynomialCondition H.n ℝ) : D.ofRealIdentity_2 (φ *ᵥ y + z) *ᵥ comapIdentity z = (0 : ℂ) • comapIdentity z := by
  rw [comapIdentityIdentity_4, addIdentity_2, add_mulVec, mulVecDotProductEq (φ *ᵥ y), mulVec_mulVec, h.zeroLocusGt, zero_mulVec, neg_zero, valueEqZero_5, add_zero, continuousComapIdentity, map_zero, zero_smul]
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := subalgebraInProof_49 (addIdentity_74 (subalgebraInProof_34 (h.pm x) (h.pm y)) (subalgebraInProof_34 (mulIdentity_153 mulIdentity_156 (h.pm x)) (mulIdentity_153 mulIdentity_156 (h.pm y))))
    (((continuousContinuous D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((continuousContinuous H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [Dt.co, Dt.co, matrixInProof_97.comapIdentityEqOfReal_2, mulVec_add, (addIdentity_175 (h.comapIdentityIdentity_39 x)).1, mulVecMulVecCharZeroEq (h.pm x), mulVec_smul, ← mulVecMulVecCharZeroEq k]
  simp
theorem castGtDet (k : ModelClosedConditionCondition) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : f ∈ D.castGtDet) : (fun y => f (φ *ᵥ y + z)) ∈ H.castGtDet := by
  obtain ⟨a, C, c, b⟩ := a
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ mvPolynomialEqSum)).1 f).1 a
  refine ⟨⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co mvPolynomialEqSum hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co mvPolynomialEqSum hx))⟩,
    |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem memInProof_2 : addCasesSym H (normLeC (h.mem _ mvPolynomialEqSum)) φ z := ⟨h.hom, h.zeroLocusGt, fun y hy => (AutomorphicForms.P.connectedComponentInEqCastGtEq _).ge (h.mem y hy)⟩
end addCasesSym

theorem mvPolynomialDistinct_32 (cn : BasisAevalIdentityCondition) (hz : z ∈ D.X) : ∃ u ∈ D.castGtDet, ∀ y ∈ D.X, u y ≠ 0 ∧ ∀ g, StarCastGtCondition D g →
    u (g *ᵥ y) * mvPolynomialInProof_22 D g y = mvPolynomialInProof_22 (normLeC hz) g y * u y := by
  obtain ⟨G, G', r, r', e, f⟩ := mulIdentity_64 hz
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ z := by rw [← f, i.symm.submatrixIdentity]
  have j : ∀ M y, (normLeC hz).castGt M y = D.castGt (i.cjImpl M) (G' *ᵥ y) := fun M y => (i.castGt (m := AutomorphicForms.P.mvPolynomialEqAeval hz) (m' := D.mem) f' M y).symm
  have o : ∀ y ∈ D.X, ∀ M, (normLeC hz).castGt M y * mvPolynomialInProof_22 D G' y = D.castGt (G'.map ofReal * M) y := fun y m M => by
    rw [j, ← castGtIdentity_4 r' m, i.ofRealIdentity_8, mul_assoc, ofRealEqOne_2 e, mul_one]
  exact ⟨mvPolynomialInProof_22 D G', AutomorphicForms.P.castGtMembership cn (G'.map ofReal), fun y m => ⟨((cn D).1 _ (ofRealInProof r'.1) _ m _ (ofRealInProof_2 r' m)).1, fun g p =>
    (castGtIdentity_4 p m _).symm.trans (o y m _).symm⟩⟩

theorem mvPolynomialEqOne_18 (cn : BasisAevalIdentityCondition) (hz : z ∈ D.X) : mvPolynomialInProof_22 D 1 z = 1 := by
  rw [mvPolynomialInProof_22, Matrix.map_one _ ofReal_zero ofReal_one, AutomorphicForms.P.castGtEqOne cn hz]
theorem valueEqZero_208 : D.co z z = 0 := by
  rw [Dt.co, (addIdentity_175 (s := 0) (by rw [comapIdentityIdentity_4, valueEqZero_5, continuousComapIdentity, map_zero, zero_smul])).1]; simp

theorem vEqAlgebraicIndependent (cn : BasisAevalIdentityCondition) {t₀ t u v : MatrixMvPolynomialCondition D.n ℝ} {g : FlipCondition D.n ℝ} (c₀ : ad D.L ℝ t₀ * φ = 0) (c : ad D.L ℝ t * φ = 0)
    (b : D.y₀ = φ *ᵥ y + t₀) (m : φ *ᵥ y + t ∈ D.X) (m₀ : φ *ᵥ x + t₀ ∈ D.X) (m₁ : φ *ᵥ x + t ∈ D.X)
    (w : D.co D.y₀ (φ *ᵥ y + t) = comapIdentity u + I • comapIdentity v) (isUnitComap : ad D.L ℝ u * φ = 0) (comapIffValuation : ad D.L ℝ v * φ = 0) (a : IsUnitCondition D g)
    (f : ∀ s, ad D.L ℝ s * φ = 0 → g *ᵥ s = s) : mvPolynomialInProof_22 D g (φ *ᵥ x + t) = mvPolynomialInProof_22 D g (φ *ᵥ x + t₀) := by
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := AutomorphicForms.P.chartImpl continuousContinuous comapIdentityConnectedComponentIn m
  have w1Impl : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * φ.map ofReal = 0 := by
    rw [w, addIdentity_2, matrixMapSmulEq, Matrix.add_mul, Matrix.smul_mul, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, ← ofRealIdentity_7, ← ofRealIdentity_7, isUnitComap, comapIffValuation, Matrix.map_zero _ ofReal_zero,
      smul_zero, add_zero]
  have w2Impl : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * g.map ofReal = g.map ofReal * ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) := by
    rw [(ofRealInProof a).2, w, mulVec_add, mulVec_smul, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, f u isUnitComap, f v comapIffValuation]
  have e1 : AutomorphicForms.P.E D (φ *ᵥ y + t) * φ.map ofReal = φ.map ofReal := by
    rw [AutomorphicForms.P.E, Dt.e2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, pow_two, Matrix.mul_assoc, w1Impl]; simp
  have e2 : AutomorphicForms.P.E D (φ *ᵥ y + t) * g.map ofReal = g.map ofReal * AutomorphicForms.P.E D (φ *ᵥ y + t) :=
    addIdentity_74 (addIdentity_74 mulIdentity_156 w2Impl) (mulIdentity_90 _ (powIdentity_80 w2Impl))
  generalize AutomorphicForms.P.E D (φ *ᵥ y + t) = N at n1 n2Impl toNNRealSubmodule e1 e2
  have k : ∀ M y, D.castGt (N * M) y = D.castGt M y := fun M y => by rw [Dt.castGt, Dt.castGt, ← mul_assoc _ N, toNNRealSubmodule]
  have d : ∀ y, comapIdentity (φ *ᵥ y + t) - N *ᵥ comapIdentity (φ *ᵥ y + t₀) = comapIdentity t - N *ᵥ comapIdentity t₀ := fun y => by
    rw [matrixInProof_97.comapIdentityEqOfReal_2, matrixInProof_97.comapIdentityEqOfReal_2, mulVec_add, mulVec_mulVec, e1, add_sub_add_left_eq_sub]
  have o : ∀ {s}, ad D.L ℝ s * φ = 0 → ∀ y, ad D.L ℂ (comapIdentity (φ *ᵥ y)) *ᵥ comapIdentity s = 0 := fun e y => by
    rw [comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, mulVecDotProductEq, mulVec_mulVec, e, zero_mulVec, neg_zero, continuousComapIdentity, map_zero]
  have r : ∀ y, D.ofRealIdentity_2 (φ *ᵥ y + t) *ᵥ (comapIdentity t - N *ᵥ comapIdentity t₀) = D.ofRealIdentity_2 t *ᵥ (comapIdentity t - N *ᵥ comapIdentity t₀) := fun y => by
    have := n1.2 (comapIdentity (φ *ᵥ y))
    rw [show N *ᵥ comapIdentity (φ *ᵥ y) = comapIdentity (φ *ᵥ y) by rw [comapIdentityEqOfReal, mulVec_mulVec, e1]] at this
    rw [Dt.ofRealIdentity_2, matrixInProof_97.comapIdentityEqOfReal_2, ← comapIdentityEqOfReal, addIdentity_2, add_mulVec, mulVec_sub, o c, mulVecMulVecCharZeroEq this.symm, o c₀, mulVec_zero, sub_zero, zero_add, Dt.ofRealIdentity_2]
  have p := n2Impl.2
  rw [b, d] at p
  have q : D.ofRealIdentity_2 (φ *ᵥ y + t) *ᵥ (comapIdentity t - N *ᵥ comapIdentity t₀) = I • (comapIdentity t - N *ᵥ comapIdentity t₀) := by
    rw [← p, mulVec_mulVec, AutomorphicForms.P.mulIdentity_232 m, smul_mulVec]
  have := AutomorphicForms.P.castGtIdentity continuousContinuous comapIdentityConnectedComponentIn m₀ n1 (y' := φ *ᵥ x + t) ⟨m₁, by
    rw [d, (addIdentity_175 ((r x).trans ((r y).symm.trans q))).2, ← (addIdentity_175 q).2, p]⟩ (g.map ofReal)
  rw [← e2, k, ← mul_one N, k, AutomorphicForms.P.castGtEqOne cn m₀, mul_one] at this
  exact this.symm

theorem matrixNeg (hz : z ∈ D.X) {v : MatrixMvPolynomialCondition D.n ℝ} (e : ad D.L ℝ z *ᵥ v = 0) (n : v ≠ 0) : v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v < 0 := by
  have := (AutomorphicForms.P.mvPolynomialEqAeval hz).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_zero,
    smul_zero, add_zero, dotProduct_neg, neg_pos] at this
theorem qPos_2 {q : ℝ} (h : matrixInProof_97 H D φ z q) (n : H.y₀ ≠ 0) : 0 < q := by
  have a := matrixNeg (h.mem _ mvPolynomialEqSum) (v := φ *ᵥ H.y₀) (by rw [mulVecMulVecCharZeroEq (h.addEqMul_13 _), valueEqZero_5, mulVec_zero])
    fun e => n (h.inj (e.trans (mulVec_zero φ).symm))
  rw [← vecMul_transpose φ, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h.isKillingDistinct, smul_mulVec, dotProduct_smul] at a
  exact pos_of_mul_neg_left a (matrixNeg mvPolynomialEqSum (valueEqZero_5 _) n).le
end

section
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : memPts D.n}
theorem vMemSubmodule_3 (f : ∀ t, ad D.L ℚ t * φ = 0 → algebraMapIffMul γ *ᵥ t = t) (t : MatrixMvPolynomialCondition D.n ℝ) (c : ad D.L ℝ t * matrixInProof_4 φ = 0) : idealIdentity ℝ γ *ᵥ t = t :=
  (submoduleIff (U := LinearMap.eqLocus (isAlgebraicIff γ).mulVecLin LinearMap.id) (W := LinearMap.eqLocus (idealIdentity ℝ γ).mulVecLin LinearMap.id)).2
    (fun x (e : isAlgebraicIff γ *ᵥ x = x) => show idealIdentity ℝ γ *ᵥ isAdicCompleteIdeal x = isAdicCompleteIdeal x by rw [← castIdentity, matrixIdentity_8, e]) (toRMemSubmodule.2 fun l => f _ (Matrix.ext fun i j => by
      have := congrFun (matrixIdentityMapNegEq (L := D.L) l t (φ *ᵥ Pi.single j 1)) i
      rw [← matrixIdentity_8, mulVec_mulVec, c, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero l)))
theorem cardIdentity_35 (s : IsStarProjectionCondition H) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (n : φ ≠ 0) : φ.rank = H.n := by
  have k : LinearMap.ker φ.mulVecLin = ⊥ := (s.2 _ fun x y (e : φ *ᵥ y = 0) => show φ *ᵥ _ = 0 by
    rw [← mulVecMulVecCharZeroEq (a x).symm, e, mulVec_zero]).resolve_right fun t => n (mulVec_injective (funext fun v =>
      (show φ *ᵥ v = 0 from t.ge Submodule.mem_top).trans (zero_mulVec v).symm))
  have := φ.mulVecLin.finrank_range_add_finrank_ker
  rwa [k, finrank_bot, add_zero, Module.finrank_fin_fun] at this
theorem valueEqZero_59 (s : IsStarProjectionCondition H) {q : ℚ} (n : φ = 0) (k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ) : q = 0 := by
  have : NeZero H.n := ⟨(FixedLocusForms.Bc.valuationIdentity_7 s).ne'⟩
  rw [n, Matrix.mul_zero] at k
  exact (smul_eq_zero.1 k.symm).resolve_right fun e => detNeZero (R := ℚ) H.mem (by rw [e, det_zero])
end

variable {D D' : Dt} {m : ℕ} {E : Fin m → Dt} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : MatrixMvPolynomialCondition D'.n ℝ} {y : MatrixMvPolynomialCondition D.n ℝ} {j : Fin m} {q : ℚ}
variable (π ι α z j) in
def fderivEqAdd (y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D'.n ℝ := matrixInProof_4 α *ᵥ (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y) + z
theorem intermediateFieldBound (y x) : matrixInProof_4 α *ᵥ (matrixInProof_4 (ι j) *ᵥ x + (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y)) + z = matrixInProof_4 (α * ι j) *ᵥ x + fderivEqAdd π ι α z j y := by
  rw [mulVec_add, mulVec_mulVec x, mulIdentity_4, add_assoc, fderivEqAdd]
variable (π ι j) in
theorem valuationBound_18 (y) : matrixInProof_4 α *ᵥ y + z = matrixInProof_4 (α * ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y + fderivEqAdd π ι α z j y := by rw [← intermediateFieldBound, add_sub_cancel]
variable (c : commuteInProof D E π ι)
include c
theorem inlEqA (x y) : matrixInProof_4 (π j) *ᵥ (matrixInProof_4 (ι j) *ᵥ x + (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y)) = x := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (matrixInProof_4 (π j)), c.o', one_mulVec, one_mulVec, sub_self, add_zero]
theorem inrEqB {i} (n : i ≠ j) (x y) : matrixInProof_4 (π i) *ᵥ (matrixInProof_4 (ι j) *ᵥ x + (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y)) = matrixInProof_4 (π i) *ᵥ y := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (matrixInProof_4 (π i)), c.z' i j n, zero_mulVec, zero_mulVec, sub_zero, zero_add]
theorem lieSub (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (j x) :
    α * ι j * ad (E j).L ℚ x = ad D'.L ℚ ((α * ι j) *ᵥ x) * (α * ι j) := by
  rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← l, Matrix.mul_assoc, Matrix.mul_assoc, c.k2Impl, mulVec_mulVec, c.o, one_mulVec]
variable (h : addCasesSym D D' (matrixInProof_4 α) z)
include h
theorem coeffEqConstantCoeff {u} (e : matrixInProof_4 (π j) *ᵥ u = 0) : ad D'.L ℝ (matrixInProof_4 α *ᵥ u) * matrixInProof_4 (α * ι j) = 0 := by
  rw [mulIdentity_4, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, c.matrixIdentity_41, e, valueEqZero, Matrix.mul_zero, Matrix.mul_zero]
theorem gam_2 (j y) : ad D'.L ℝ (fderivEqAdd π ι α z j y) * matrixInProof_4 (α * ι j) = 0 := by
  rw [fderivEqAdd, addIdentity_2, Matrix.add_mul, coeffEqConstantCoeff c h (by simpa using inlEqA c (j := j) 0 y), mulIdentity_4, ← Matrix.mul_assoc, h.zeroLocusGt, Matrix.zero_mul, add_zero]
theorem addMembership (hy : y ∈ D.X) (x) (hx : x ∈ (E j).X) : matrixInProof_4 (α * ι j) *ᵥ x + fderivEqAdd π ι α z j y ∈ D'.X := by
  rw [← intermediateFieldBound]; exact h.mem _ ((c.auxData hy j).mem x hx)
variable (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : (α * ι j)ᵀ * isKillingDistinct D'.L ℚ * (α * ι j) = q • isKillingDistinct (E j).L ℚ)
include l k
theorem matrixInProof_660 (n : α * ι j ≠ 0) : matrixInProof_97 (E j) D' (matrixInProof_4 (α * ι j)) (fderivEqAdd π ι α z j D.y₀) q :=
  matrixInProof_592 (cardIdentity_35 (c.s j) (lieSub c l j) n) (lieSub c l j) (fun x => by rw [← matrixIdentity_8, mulVec_mulVec, gam_2 c h, zero_mulVec]) (addMembership c h mvPolynomialEqSum) k
theorem valueNonneg_12 : 0 ≤ q := by
  by_cases n : α * ι j = 0
  · exact (valueEqZero_59 (c.s j) n k).ge
  · exact_mod_cast (qPos_2 (matrixInProof_660 c h l k n) (c.s j).1).le
theorem ackMembership (cn : BasisAevalIdentityCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (bs : D'.y₀ = matrixInProof_4 α *ᵥ D.y₀ + z) {γ : memPts D'.n} {δ : memPts (E j).n} {a b n : ℕ} (differentiableOnIdentity : (b : ℝ) * q = a)
    (totalDegreeIffEval : D'.n ≤ n) (g : γ ∈ D'.subMembership 3) (d : δ ∈ (E j).subMembership 3) (e : algebraMapIffMul γ * (α * ι j) = α * ι j * algebraMapIffMul δ)
    (f : ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → algebraMapIffMul γ *ᵥ t = t) (hy : y ∈ D.X) :
    idealIdentity ℝ γ *ᵥ (matrixInProof_4 α *ᵥ y + z) = matrixInProof_4 α *ᵥ (matrixInProof_4 (ι j) *ᵥ arithmeticAction δ (matrixInProof_4 (π j) *ᵥ y) + (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y)) + z ∧
      mvPolynomialInProof_22 D' (idealIdentity ℝ γ) (matrixInProof_4 α *ᵥ y + z) ^ (b * n.factorial) = mvPolynomialInProof_22 (E j) (idealIdentity ℝ δ) (matrixInProof_4 (π j) *ᵥ y) ^ (a * n.factorial) := by
  have e' := idealIdentityEqMatrix (D := E j) (D' := D') e
  refine ⟨by rw [intermediateFieldBound, valuationBound_18 π ι j]; exact arithmeticActionBij ⟨e', vMemSubmodule_3 f _ (gam_2 c h j y)⟩ _, ?_⟩
  by_cases n0 : α * ι j = 0
  · rw [n0] at f
    rw [valueEqZero_59 (c.s j) n0 k, Rat.cast_zero, mul_zero] at differentiableOnIdentity
    rw [show idealIdentity ℝ γ = 1 from valuationBound fun v => (vMemSubmodule_3 f v (by
      rw [show matrixInProof_4 (0 : Matrix (Fin D'.n) (Fin (E j).n) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, Matrix.mul_zero])).trans
        (one_mulVec v).symm, mvPolynomialEqOne_18 cn (h.mem y hy), Nat.cast_eq_zero.1 differentiableOnIdentity.symm, one_pow, zero_mul, pow_zero]
  have b' : D'.y₀ = matrixInProof_4 (α * ι j) *ᵥ (E j).y₀ + fderivEqAdd π ι α z j D.y₀ := by rw [bs, valuationBound_18 π ι j, c.b j]
  have hx := mvPolynomialIsHomogeneous_2 (c.h j) hy
  have y1Impl := (c.auxData hy j).mem _ mvPolynomialEqSum
  obtain ⟨u, v, w⟩ := oneLtLog (D.co D.y₀ (matrixInProof_4 (ι j) *ᵥ (E j).y₀ + (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y)))
  have o := hcoImpl (c.h j) mvPolynomialEqSum y1Impl
  rw [inlEqA c, ← c.b j, valueEqZero_208, w, mulVec_add, mulVec_smul, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal] at o
  rw [valuationBound_18 π ι j, vEqAlgebraicIndependent cn (gam_2 c h j _) (gam_2 c h j y) b' (addMembership c h hy _ mvPolynomialEqSum) (addMembership c h mvPolynomialEqSum _ hx) (addMembership c h hy _ hx)
    (u := matrixInProof_4 α *ᵥ u) (v := matrixInProof_4 α *ᵥ v) (by rw [bs, ← intermediateFieldBound, h.co mvPolynomialEqSum y1Impl, w, mulVec_add, mulVec_smul, comapIdentityEqOfReal, comapIdentityEqOfReal])
    (coeffEqConstantCoeff c h (funext fun i => by simpa [comapIdentity] using congrArg re (congrFun o.symm i)))
    (coeffEqConstantCoeff c h (funext fun i => by simpa [comapIdentity] using congrArg im (congrFun o.symm i))) (idealIdentity_7 (la g)).1 (vMemSubmodule_3 f)]
  exact charPIsLocalRing (matrixInProof_660 c h l k n0) cn b' differentiableOnIdentity g (transitionMapImpl withLpEqStar (c.s j) (cardIdentity_35 (c.s j) (lieSub c l j) n0) (lieSub c l j) g e fun y t => arithmeticActionMembership (la d) t)
    ⟨e', vMemSubmodule_3 f _ (gam_2 c h j _)⟩ totalDegreeIffEval hx
omit l k in
theorem all (cn : BasisAevalIdentityCondition) {K : Subgroup (memPts D'.n)} (aevalMemSubmodule : ∀ β ∈ K, StarCastGtCondition D' (idealIdentity ℝ β)) {b : ℕ} {a : Fin m → ℕ} {γ : Fin m → memPts D'.n}
    {δ : ∀ j, memPts (E j).n} (g : ∀ j, γ j ∈ K) (d : ∀ j, δ j ∈ (E j).subMembership 3) (o : ∀ j, ∀ y ∈ D.X, idealIdentity ℝ (γ j) *ᵥ (matrixInProof_4 α *ᵥ y + z) =
      matrixInProof_4 α *ᵥ (matrixInProof_4 (ι j) *ᵥ arithmeticAction (δ j) (matrixInProof_4 (π j) *ᵥ y) + (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y)) + z ∧
      mvPolynomialInProof_22 D' (idealIdentity ℝ (γ j)) (matrixInProof_4 α *ᵥ y + z) ^ b = mvPolynomialInProof_22 (E j) (idealIdentity ℝ (δ j)) (matrixInProof_4 (π j) *ᵥ y) ^ a j) (hy : y ∈ D.X) (s : Finset (Fin m)) :
    ∃ β ∈ K, ∃ x ∈ D.X, (∀ j, matrixInProof_4 (π j) *ᵥ x = if j ∈ s then arithmeticAction (δ j) (matrixInProof_4 (π j) *ᵥ y) else matrixInProof_4 (π j) *ᵥ y) ∧
      idealIdentity ℝ β *ᵥ (matrixInProof_4 α *ᵥ y + z) = matrixInProof_4 α *ᵥ x + z ∧
      mvPolynomialInProof_22 D' (idealIdentity ℝ β) (matrixInProof_4 α *ᵥ y + z) ^ b = ∏ j ∈ s, mvPolynomialInProof_22 (E j) (idealIdentity ℝ (δ j)) (matrixInProof_4 (π j) *ᵥ y) ^ a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, y, hy, by simp, by rw [idealIdentityEqOne, one_mulVec], by rw [idealIdentityEqOne, mvPolynomialEqOne_18 cn (h.mem y hy), one_pow]; rfl⟩
  | insert j s n ih =>
    obtain ⟨β, b1Impl, x, hx, p, r, t⟩ := ih
    have pj := (p j).trans (if_neg n)
    refine ⟨γ j * β, mul_mem (g j) b1Impl, _, (c.auxData hx j).mem _ (arithmeticActionMembership (la (d j)) (mvPolynomialIsHomogeneous_2 (c.h j) hx)), fun i => ?_,
      by rw [idealIdentityIdentity_2, ← mulVec_mulVec, r, (o j x hx).1], ?_⟩
    · by_cases e : i = j
      · subst e; rw [inlEqA c, pj, if_pos (Finset.mem_insert_self _ _)]
      · rw [inrEqB c e, p i]; simp [e]
    · rw [Finset.prod_insert n, ← t, ← pj, ← (o j x hx).2, ← r, ← mul_pow, mvPolynomialInProof_22, idealIdentityIdentity_2, ofRealIdentity_7, castGtIdentity_4 (aevalMemSubmodule β b1Impl) (h.mem y hy)]
      rfl
omit k in
theorem sMemEval (cn : BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) {M b n T W : ℕ} (M3Impl : 3 ∣ M) {q : Fin m → ℚ} {a : Fin m → ℕ}
    (matrixInProof_58 : ∀ j, (α * ι j)ᵀ * isKillingDistinct D'.L ℚ * (α * ι j) = q j • isKillingDistinct (E j).L ℚ) (differentiableOnIdentity : ∀ j, (b : ℝ) * q j = a j) (totalDegreeIffEval : D'.n ≤ n)
    (tMembership : ∀ j, a j * n.factorial ≤ T) {Γ : Subgroup (memPts D.n)} (t : ∀ β ∈ Γ, ArithmeticActionCondition_2 D.L D.y₀ β ∧ ∀ j, ∃ δ ∈ (E j).subMembership 3,
      isAlgebraicIff δ * π j = π j * isAlgebraicIff β ∧ ∃ γ ∈ D'.subMembership M, algebraMapIffMul γ * (α * ι j) = α * ι j * algebraMapIffMul δ ∧ ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → algebraMapIffMul γ *ᵥ t = t)
    {Ξ : Set (MatrixMvPolynomialCondition D.n ℝ)} (s : Ξ ⊆ D.X) (isHomogeneousIdentity : ∀ j, ∃ g ∈ submoduleInProof_158 (E j) ((E j).subMembership 3) W, ∀ y ∈ Ξ, g (matrixInProof_4 (π j) *ᵥ y) ≠ 0) :
    ∃ G, D.OpensDifferentiableAtToMulData G ∧ (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.subringInProof_4 M (b * n.factorial * W * w) f →
      mvPowerSeries_2 D Γ 1 (T * W * w) fun y => G y ^ w * f (matrixInProof_4 α *ᵥ y + z) := by
  choose g g1 g2 using isHomogeneousIdentity
  obtain ⟨u, u1, primrecGtUnpair⟩ := mvPolynomialDistinct_32 cn (h.mem _ mvPolynomialEqSum)
  have G : ((fun y => u (matrixInProof_4 α *ᵥ y + z)) ^ (b * n.factorial * W) * ∏ j, (fun y => g j (matrixInProof_4 (π j) *ᵥ y)) ^ (T - a j * n.factorial)) ∈
      AutomorphicForms.P.subalgebraInProof_6 D := mul_mem (pow_mem (h.castGtDet kroneckerMapEqTrace u1) _) (prod_mem fun j _ => pow_mem (matrixMembership_12 (c.h j) (c.b j) (g1 j).1) _)
  refine ⟨_, G.1, fun y m => ?_, fun w f p => equivPerm.2 ⟨mul_mem (s := AutomorphicForms.P.subalgebraInProof_6 D) (pow_mem G w) (h.castGtDet kroneckerMapEqTrace p.1), fun β i y hy => ?_⟩⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    exact mul_ne_zero (pow_ne_zero _ (primrecGtUnpair _ (h.mem y (s m))).1) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (g2 j y m))
  choose δ d r γ i1Impl i2Impl i3Impl using (t β i).2
  obtain ⟨β', b1Impl, x, hx, e1, e2, e3Impl⟩ := all c h.memInProof_2 cn (K := D'.subMembership M) (fun β i => idealIdentity_7 (la (subringMembership_27 _ i))) i1Impl d (fun j y hy =>
    ackMembership c h.memInProof_2 l (matrixInProof_58 j) cn withLpEqStar rfl (differentiableOnIdentity j) totalDegreeIffEval (subringMembership_27 _ (subMembershipLePow M3Impl (i1Impl j))) (d j) (i2Impl j) (i3Impl j) hy) hy Finset.univ
  simp only [Finset.mem_univ, if_true] at e1
  obtain rfl : x = arithmeticAction β y := (c.p x hx).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [e1 j]).trans (c.arithmeticActionIdentity_52 (t β i).1 r hy).symm)
  replace e2 : idealIdentity ℝ β' *ᵥ (matrixInProof_4 α *ᵥ y + z) = matrixInProof_4 α *ᵥ arithmeticAction β y + z := e2
  have f1 : f (idealIdentity ℝ β' *ᵥ (matrixInProof_4 α *ᵥ y + z)) = D'.castGt (adjoinEqA D' β') _ ^ _ * _ := p.2 β' b1Impl _ (h.mem y hy)
  have f2 := congrArg (· ^ (b * n.factorial)) ((primrecGtUnpair _ (h.mem y hy)).2 _ (idealIdentity_7 (la b1Impl)))
  simp only [mul_pow] at f2
  replace f2 := f2.trans (congrArg (· * _) e3Impl)
  have f3Impl := fun j => (g1 j).2 _ (d j) _ (mvPolynomialIsHomogeneous_2 (c.h j) hy)
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, e1, f3Impl, c.castGtIdentity_7 r hy, ← e2, f1]
  simp only [idealIdentityIdentity_7, mvPolynomialInProof_22] at f2 ⊢
  generalize D'.castGt _ (matrixInProof_4 α *ᵥ y + z) = J at f2 ⊢
  have f4 : ∀ v : Fin m → ℂ, (∏ j, v j ^ (a j * n.factorial)) ^ W * ∏ j, (v j ^ W) ^ (T - a j * n.factorial) = (∏ j, v j) ^ (T * W) :=
    fun v => by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [pow_right_comm, ← pow_add, Nat.add_sub_cancel' (tMembership j), ← pow_mul, mul_comm]
  rw [pow_mul J _ w, pow_mul _ (T * W) w, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← f4]
  simp only [mul_pow _ (g _ _), Finset.prod_mul_distrib]
  rw [mul_right_comm (u _ ^ _), pow_mul (u _) _ W, pow_mul J _ W, ← mul_pow, f2]
  congr 2
  ring
end PureShimuraBounds.CanonicalModels.DetZeroAddEqZeroIffNegEqTheory
