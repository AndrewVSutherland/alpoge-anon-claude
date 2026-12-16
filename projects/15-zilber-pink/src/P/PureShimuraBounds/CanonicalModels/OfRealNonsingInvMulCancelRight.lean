import P.PureShimuraBounds.CanonicalModels.Lift
import P.SiegelThetaBounds.ThetaMapImages.Subalgebra
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (subgroupInProof_4)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition adjoinEqA)
open AutomorphicForms.P (renameEqCoeff E mvPolynomialEqSum)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open Z.submonoidCondition (ofRealInProof ofRealInProof_2 detMulMulVecMulVec mulIdentity_64 idealIdentity_7 ofRealEqOne_2)
open scoped ComplexOrder

theorem small {β : ℂ} (i : IsIntegral ℤ β) (h : ∀ σ : ℂ ≃+* ℂ, ‖σ β‖ < 1) : β = 0 := by
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have r : ∀ b, b ∈ ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots ↔ Polynomial.aeval b (minpoly ℤ β) = 0 := fun b => by
    rw [Polynomial.mem_roots m.ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ((r β).2 (minpoly.aeval ℤ β))
  have k := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic m)
  have l : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) t (fun a b p q => (norm_mul a b).trans_le (mul_le_one₀ p (norm_nonneg _) q))
    norm_one.le fun b hb => by
      obtain ⟨s, rfl⟩ := PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory.aIdentity_48 i ((r b).1 (e ▸ Multiset.mem_cons_of_mem hb))
      simpa using (h s.symm).le
  rw [e, Multiset.prod_cons, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Polynomial.coeff_map, eq_intCast,
    norm_intCast] at k
  have z : (minpoly ℤ β).coeff 0 = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast k.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (h (.refl ℂ))))
  obtain ⟨s, e⟩ := PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory.aIdentity_48 i (b := 0) (by rw [← Polynomial.coeff_zero_eq_aeval_zero', z, map_zero])
  rw [← e, map_zero]
theorem mvPolynomialMembership_43 {n : ℕ} {P A A' : FlipCondition n ℂ} (p : P * P = P) (a : P * A * P = A * P) (d : (renameEqCoeff P A).det = 1) (e : A' * A = 1) :
    P * A' * P = A' * P := by
  have k : A' * P = P * (renameEqCoeff P A)⁻¹ := by
    have := congrArg (A' * P * ·) (mul_nonsing_inv (renameEqCoeff P A) (d ▸ isUnit_one))
    simp only [← mul_assoc, mul_one] at this
    rw [← this, mul_assoc A', renameEqCoeff, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, p, a, mul_one, sub_self, add_zero, ← mul_assoc, e, one_mul]
  rw [mul_assoc, k, ← mul_assoc, p]
theorem proj {n : ℕ} (V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) : ∃ P : FlipCondition n ℂ, (∀ v, P *ᵥ v = v ↔ v ∈ V) ∧
    ∀ T : FlipCondition n ℂ, (∀ v ∈ V, T *ᵥ v ∈ V) → P * T * P = T * P := by
  obtain ⟨r, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have a : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v ∈ V := fun v => by rw [LinearMap.toMatrix'_mulVec]; exact (r v).2
  have b : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v = v := fun v m => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)
  exact ⟨_, fun v => ⟨fun k => k ▸ a v, b v⟩, fun T t => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b _ (t _ (a v))])⟩

variable {H D : Dt} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℝ} {x y : MatrixMvPolynomialCondition H.n ℝ} {a b : ℕ} {c : FlipCondition D.n ℝ} {g' : FlipCondition H.n ℝ} {γ : memPts D.n}
theorem matrixInProof_637 (r : StarCastGtCondition D c) : matrixInProof_97 D D c 0 1 := ⟨fun x => (r.1.2 x).symm, by rw [valueEqZero, zero_mul], fun y m => by simpa using r.2 y m,
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det c).2 r.1.1), by rw [one_smul, (mulNonsingInvAddBound r).isKillingDistinct]⟩
theorem mvPolynomialIdentity (r : StarCastGtCondition D c) (f : c *ᵥ D.y₀ = D.y₀) {μ : ℂ} {v : MatrixMvPolynomialCondition D.n ℂ} (v0 : v ≠ 0) (e : c.map ofReal *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have p := (ofRealPosDef (show (D.summableGtExp D.y₀).PosDef from D.mem.2)).dotProduct_mulVec_pos v0
  have k : cᵀ * D.summableGtExp D.y₀ * c = D.summableGtExp D.y₀ := by
    have := AutomorphicForms.P.matrixIdentity_77 r.1 D.y₀
    rw [f] at this
    rw [this, ← mul_assoc, ← transpose_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ r.1.1, nonsing_inv_mul _ r.1.1, transpose_one,
      one_mul, ← this]
  have t : star (μ • v) ⬝ᵥ (D.summableGtExp D.y₀).map ofReal *ᵥ μ • v = star v ⬝ᵥ (D.summableGtExp D.y₀).map ofReal *ᵥ v := by
    rw [← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show (c.map ofReal)ᴴ = cᵀ.map ofReal from
      Matrix.ext fun _ _ => conj_ofReal _, ← ofRealIdentity_7, ← ofRealIdentity_7, k]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ p.ne'] at t
  have := congrArg norm t
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg μ]
theorem aevalIdentity_8 (m : γ ∈ D.subMembership 3) : ∃ B : FlipCondition D.n ℤ, γ.1 = 1 + (3 : ℤ) • B := by
  choose B e using (((canonicalHeights D 3).1 γ).1 m).2
  exact ⟨of B, eq_add_of_sub_eq' (Matrix.ext fun i j => (e i j).trans (by simp))⟩
theorem castGtEqSubring {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : matrixInProof_97 H D φ z q) (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) : ∃ u ∈ H.castGtDet, (fun y => (u y)⁻¹) ∈ H.castGtDet ∧
    ∀ x ∈ H.X, u x ≠ 0 ∧ ‖u x‖ ^ 2 * cardEqT (AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)) (φ *ᵥ x + z) = cardEqT D (φ *ᵥ x + z) ∧ ∀ g y, IsUnitCondition D g →
      ComapIdentitySubmoduleCondition D g (φ *ᵥ x + z) (φ *ᵥ y + z) → u y * D.castGt g (φ *ᵥ x + z) = (AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)).castGt g (φ *ᵥ x + z) * u x := by
  obtain ⟨G, G', r, r', e, f⟩ := mulIdentity_64 (h.mem _ mvPolynomialEqSum)
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ (φ *ᵥ H.y₀ + z) := by rw [← f, i.symm.submatrixIdentity]
  have j : ∀ M x, (AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)).castGt M x = D.castGt (i.cjImpl M) (G' *ᵥ x) := fun M x =>
    (i.castGt (m := AutomorphicForms.P.mvPolynomialEqAeval (h.mem _ mvPolynomialEqSum)) (m' := D.mem) f' M x).symm
  have j' : ∀ x, kroneckerMapEqTrace D (G' *ᵥ x) = i.cjImpl (kroneckerMapEqTrace (AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)) x) := i.kroneckerMapEqTrace (m := AutomorphicForms.P.mvPolynomialEqAeval (h.mem _ mvPolynomialEqSum)) (m' := D.mem) f'
  have o : ∀ x ∈ D.X, ∀ M, (AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)).castGt M x * mvPolynomialInProof_22 D G' x = D.castGt (G'.map ofReal * M) x := fun x m M => by
    rw [j, ← castGtIdentity_4 r' m, i.ofRealIdentity_8, mul_assoc, ofRealEqOne_2 e, mul_one]
  have oneMemPow : ∀ x ∈ D.X, (AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)).castGt (G.map ofReal) x * mvPolynomialInProof_22 D G' x = 1 := fun x m => by
    rw [o x m, i.polynomialEqMvPolynomial, AutomorphicForms.P.castGtEqOne cn m]
  refine ⟨fun y => mvPolynomialInProof_22 D G' (φ *ᵥ y + z), h.castGtDet k (AutomorphicForms.P.castGtMembership cn (G'.map ofReal)), AutomorphicForms.P.powGtMem
    (h.normLeC.castGtDet k (AutomorphicForms.P.castGtMembership (D := AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)) cn (G.map ofReal)))
    fun y m => inv_eq_of_mul_eq_one_left (oneMemPow _ (h.mem y m)), fun x m => ⟨right_ne_zero_of_mul_eq_one (oneMemPow _ (h.mem x m)), ?_,
      fun g y p t => ?_⟩⟩
  · rw [← mvPolynomialIdentity_37 r' (h.mem x m), AutomorphicForms.cardEqT, AutomorphicForms.cardEqT, j, j']
  · rw [o _ (h.mem x m), ((cn D).1 _ p _ (h.mem x m) _ t).2.1]
    rfl
theorem charPIsLocalRing {φ : Matrix (Fin D.n) (Fin H.n) ℚ} (h : matrixInProof_97 H D (matrixInProof_4 φ) z q) (cn : BasisAevalIdentityCondition) (bs : D.y₀ = matrixInProof_4 φ *ᵥ H.y₀ + z) (differentiableOnIdentity : b * q = a)
    (m : γ ∈ D.subMembership 3) (m' : g' ∈ subgroupInProof_4 H) (i : idealIdentity ℝ γ * matrixInProof_4 φ = matrixInProof_4 φ * g' ∧ idealIdentity ℝ γ *ᵥ z = z) {n : ℕ} (l : D.n ≤ n) (hy : y ∈ H.X) :
    mvPolynomialInProof_22 D (idealIdentity ℝ γ) (matrixInProof_4 φ *ᵥ y + z) ^ (b * n.factorial) = mvPolynomialInProof_22 H g' y ^ (a * n.factorial) := by
  classical
  obtain ⟨g, L⟩ := h.lift cn bs differentiableOnIdentity m'
  obtain ⟨B, hB⟩ := aevalIdentity_8 m
  have u := L.aevalMemSubmodule.1.1.1
  have r := detMulMulVecMulVec (idealIdentity_7 (((canonicalHeights D 3).1 γ).1 m).1) (AutomorphicForms.P.fderivIdentityMulNonsingInv L.aevalMemSubmodule.1)
  have c1 : idealIdentity ℝ γ * g⁻¹ * matrixInProof_4 φ = matrixInProof_4 φ * (1 : FlipCondition H.n ℝ) ∧ (idealIdentity ℝ γ * g⁻¹) *ᵥ z = z := ⟨mul_nonsing_inv g' L.aevalMemSubmodule.2.1.1 ▸
    subalgebraInProof_34 i.1 (subalgebraInProof_49 L.submoduleInProof_59.1 u L.aevalMemSubmodule.2.1.1), by rw [← L.submoduleInProof_59.2, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ u, i.2, L.submoduleInProof_59.2]⟩
  have c0 := nonsing_inv_mul_cancel_right g (idealIdentity ℝ γ) u
  have ofNatCond_2 := ofRealIdentity_7 (idealIdentity ℝ γ) g⁻¹
  generalize idealIdentity ℝ γ * g⁻¹ = c at r c1 c0 ofNatCond_2
  have c2 : c *ᵥ D.y₀ = D.y₀ := by rw [bs, arithmeticActionBij c1, one_mulVec]
  have c3Impl : ∀ Z, c.map ofReal *ᵥ (matrixInProof_4 φ).map ofReal *ᵥ Z = (matrixInProof_4 φ).map ofReal *ᵥ Z := fun Z => by
    rw [mulVec_mulVec, ← ofRealIdentity_7, c1.1, Matrix.mul_one]
  have ofNatCond := (congrArg (Matrix.map · ofReal) c0).symm.trans (ofRealIdentity_7 c g)
  generalize hG : (idealIdentity ℝ γ).map ofReal = G at ofNatCond ofNatCond_2
  have continuousLinearMapInProof : G = 1 + (3 : ℂ) • B.map (Int.castRingHom ℂ) := hG ▸ Matrix.ext fun i j => by simp [idealIdentity, hB, one_apply, apply_ite, -zsmul_eq_mul]
  have d1 : ∀ P, SubalgebraInsertCondition D ((matrixInProof_4 φ).map ofReal) P → P * G * P = G * P → ‖(renameEqCoeff P G).det‖ = 1 := fun P p s => by
    have t := mvPolynomialMembership_43 p.1 (L.st P p).1 (L.st P p).2 (ofRealEqOne_2 (nonsing_inv_mul g u))
    rw [ofNatCond, linearMapEqDet p.1 (L.st P p).1, (L.st P p).2, mul_one, ← mem_sphere_zero_iff_norm]
    exact detMemS (Submonoid.unitSphere ℂ) p.1 (by rw [ofNatCond_2, mul_assoc, mul_assoc, ← t]; simp only [← mul_assoc, s])
      fun μ v v0 e => mem_sphere_zero_iff_norm.2 (mvPolynomialIdentity r c2 v0 e)
  have d2 : ∀ P, SubalgebraInsertCondition D ((matrixInProof_4 φ).map ofReal) P → P * G * P = G * P → (renameEqCoeff P G).det = 1 := fun P p s => by
    obtain ⟨β, i, e⟩ := detMemS
      { carrier := {μ | ∃ β, IsIntegral ℤ β ∧ μ = 1 + 3 * β}
        one_mem' := ⟨0, isIntegral_zero, by ring⟩
        mul_mem' := fun ⟨β, i, e⟩ ⟨β', i', e'⟩ => ⟨_, (i.add i').add ((i.mul i').nsmul 3), by rw [e, e']; ring⟩ } p.1 s
      fun μ v v0 e => ⟨(μ - 1) / 3, ⟨_, B.charpoly_monic, by
        have := pNeNatDegree.2 ⟨v, v0, show B.map (Int.castRingHom ℂ) *ᵥ v = ((μ - 1) / 3) • v by
          rw [continuousLinearMapInProof, add_mulVec, one_mulVec, smul_mulVec] at e
          linear_combination (norm := module) (3⁻¹ : ℂ) • e⟩
        rw [charpoly_map] at this
        exact (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots this)⟩, by ring⟩
    rw [e, small i fun σ => ?_, mul_zero, add_zero]
    have s1 : σ.mapMatrix G = G := hG ▸ Matrix.ext fun i j => by simp [idealIdentity]
    have := d1 (σ.mapMatrix P) ⟨by rw [← map_mul, p.1], fun Z => by
      have t : σ.mapMatrix (ad D.L ℂ ((matrixInProof_4 φ).map ofReal *ᵥ (σ.symm ∘ Z))) = ad D.L ℂ ((matrixInProof_4 φ).map ofReal *ᵥ Z) :=
        Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mulVec, dotProduct, matrixInProof_4]
      rw [← t, ← map_mul, ← map_mul, p.2, map_mul]⟩ (by rw [← s1, ← map_mul, ← map_mul, s, map_mul])
    rw [← s1, renameEqCoeff, ← map_one σ.mapMatrix, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← RingEquiv.map_det, ← renameEqCoeff, e, map_add, map_one,
      map_mul, map_ofNat] at this
    have t := norm_sub_le (1 + 3 * σ β) 1
    rw [this, add_sub_cancel_left, norm_mul, norm_one, Complex.norm_ofNat] at t
    linarith
  have d3 : (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) (c.map ofReal)).det ^ n.factorial = 1 :=
    detMemS (MonoidHom.mker (powMonoidHom n.factorial)) (AutomorphicForms.P.interIdentity mvPolynomialEqSum) (by
      have := (matrixInProof_637 r).natDegreeNeEval_2 D.y₀
      rw [add_zero, c2] at this
      rw [this, mul_assoc, AutomorphicForms.P.interIdentity mvPolynomialEqSum]) fun μ v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj (LinearMap.eqLocus (c.map ofReal).mulVecLin (μ • LinearMap.id))
      replace p2 : ∀ T, T * c.map ofReal = c.map ofReal * T → P * T * P = T * P := fun T t => p2 T fun w (k : _ = μ • w) =>
        show c.map ofReal *ᵥ T *ᵥ w = μ • T *ᵥ w by rw [← mulVecMulVecCharZeroEq t, ← mulVec_smul, ← k]; rfl
      have p : SubalgebraInsertCondition D ((matrixInProof_4 φ).map ofReal) P := ⟨by simpa using p2 1, fun Z => p2 _ (by rw [← ((matrixInProof_637 r).ofRealIdentity_20 _).1, c3Impl])⟩
      have s := p2 _ rfl
      have t := d2 P p (by rw [ofNatCond, mul_assoc, mul_assoc, ← (L.st P p).1]; simp only [← mul_assoc, s])
      rw [ofNatCond, linearMapEqDet p.1 (L.st P p).1, (L.st P p).2, mul_one, det_eq_prod_roots_charpoly, Multiset.prod_eq_pow_single μ
        fun ν d k => (mulVecMulVecMulAddNe p.1 s k).resolve_right fun ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ => d (smul_left_injective ℂ finsuppStrictBound (w2Impl.symm.trans ((p1 w).1 w1Impl)))] at t
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Multiset.count_pos.2 (pNeNatDegree.2 ⟨v, v0, show renameEqCoeff P (c.map ofReal) *ᵥ v = μ • v by
        rw [renameEqCoeff, s, add_mulVec, sub_mulVec, ← mulVec_mulVec, (p1 v).2 e, one_mulVec, sub_self, add_zero, e]⟩))
        ((Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans (by simpa using l)))
      exact show μ ^ _ = 1 by rw [hk, pow_mul, t, one_pow]
  have y1Impl := L.aevalMemSubmodule.2.2 y hy
  rw [mvPolynomialInProof_22, hG, ofNatCond, castGtIdentity_4 L.aevalMemSubmodule.1 (h.mem y hy), mul_pow, pow_mul (mvPolynomialInProof_22 _ _ _), L.j y hy, ← pow_mul, arithmeticActionBij L.submoduleInProof_59, AutomorphicForms.P.castGtEqDet,
    AutomorphicForms.P.addSubCancelAevalElimEq (N := c.map ofReal) (by
      have := (AutomorphicForms.P.chartImpl continuousContinuous comapIdentityConnectedComponentIn (h.mem _ y1Impl)).2.2
      rw [E, congrArg D.co bs, h.co mvPolynomialEqSum y1Impl] at this ⊢
      rw [← (matrixInProof_637 r).e2, c3Impl, ← mul_assoc, this]), pow_mul', d3, one_pow, one_mul]
end PureShimura.FixedLocusForms.MatrixPosDefCondition
