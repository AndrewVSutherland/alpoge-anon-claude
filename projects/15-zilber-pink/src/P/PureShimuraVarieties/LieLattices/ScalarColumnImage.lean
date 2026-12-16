import P.PureShimuraVarieties.LieLattices.CanonicalHeights
import P.PureShimuraVarieties.LieLattices.BallX

set_option autoImplicit false
noncomputable section
namespace PureShimura.SubmoduleCondition_4
open Matrix Complex PureShimura.Dt

section
variable {n : ℕ} (L : LieLattice n) {R S : Type} [CommRing R] [CommRing S]
def matrixInProof_14 (R : Type) [CommRing R] : MatrixMvPolynomialCondition n R →ₗ[R] FlipCondition n R := Fintype.linearCombination R fun i => (L.c i).map Int.cast
theorem addIdentity_2 (x y : MatrixMvPolynomialCondition n R) : ad L R (x + y) = ad L R x + ad L R y := map_add (matrixInProof_14 L R) x y
theorem subIdentity (x y : MatrixMvPolynomialCondition n R) : ad L R (x - y) = ad L R x - ad L R y := map_sub (matrixInProof_14 L R) x y
theorem matrixMapSmulEq (c : R) (x : MatrixMvPolynomialCondition n R) : ad L R (c • x) = c • ad L R x := map_smul (matrixInProof_14 L R) c x
theorem xEqZero_2 : ad L R 0 = 0 := map_zero (matrixInProof_14 L R)
theorem algebraMapIdentity_2 (φ : R →+* S) (x : MatrixMvPolynomialCondition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem colIdentityEqAlgebraMap (φ : R →+* S) (x y : MatrixMvPolynomialCondition n R) : ad L S (φ ∘ x) *ᵥ (φ ∘ y) = φ ∘ (ad L R x *ᵥ y) :=
  funext fun i => by rw [← algebraMapIdentity_2]; exact (φ.map_mulVec _ _ i).symm
theorem evalEqCoeff_2 (x y : MatrixMvPolynomialCondition n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring
theorem arithmeticEqMvPolynomial (x y : MatrixMvPolynomialCondition n R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have h : ∀ i j, (L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast =
      ∑ k, (L.c i k j : R) • (L.c k).map Int.cast := fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have e : ∀ x y : MatrixMvPolynomialCondition n R, ad L R x * ad L R y = ∑ i, ∑ j, (x i * y j) • ((L.c i).map Int.cast * (L.c j).map Int.cast) :=
    fun x y => by simp only [ad, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, e, Finset.sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [mul_comm (y _), ← Finset.sum_sub_distrib, ← smul_sub, h, Finset.smul_sum, smul_smul]
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  simp only [mul_right_comm]

theorem submoduleMembership_17 {U U' : CoeffConstantZeroCondition n} {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} (h : ∀ a ∈ U, ∀ b ∈ U', isAdicCompleteIdeal (ad L ℚ a *ᵥ b) ∈ W) {x y : MatrixMvPolynomialCondition n ℝ}
    (hx : x ∈ submoduleInProof_2 U) (hy : y ∈ submoduleInProof_2 U') : ad L ℝ x *ᵥ y ∈ W :=
  by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine (Submodule.span_le (p := W.comap (ad L ℝ (isAdicCompleteIdeal a)).mulVecLin)).2 ?_ hy
    rintro _ ⟨b, hb, rfl⟩
    have e : ad L ℝ (isAdicCompleteIdeal a) *ᵥ isAdicCompleteIdeal b = isAdicCompleteIdeal (ad L ℚ a *ᵥ b) := colIdentityEqAlgebraMap L (Rat.castHom ℝ) a b
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, e]
    exact h a ha b hb
  | zero => rw [xEqZero_2, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ a b => rw [addIdentity_2, add_mulVec]; exact add_mem a b
  | smul _ _ _ a => rw [matrixMapSmulEq, smul_mulVec]; exact W.smul_mem _ a
theorem submoduleBound {U U' : CoeffConstantZeroCondition n} (h : U ≤ U') : submoduleInProof_2 U ≤ submoduleInProof_2 U' := Submodule.span_mono (Set.image_mono h)
theorem submoduleMembership {U : CoeffConstantZeroCondition n} {x : MatrixMvPolynomialCondition n ℚ} (h : x ∈ U) : isAdicCompleteIdeal x ∈ submoduleInProof_2 U := Submodule.subset_span ⟨x, h, rfl⟩
end

variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {u ξ η : MatrixMvPolynomialCondition D.n ℂ} {a b : ℂ} {N : ℕ} {v : FlipCondition D.n ℤ}

theorem cardEqMinpoly (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem submoduleSubmoduleIdentity (h : D.IntegralIdentityLogCondition U y) : D.SubSubmoduleCondition U y :=
  ⟨h.1, h.2.1, fun _ hx => submoduleMembership_17 D.L (fun a u b w => submoduleMembership (h.2.1 a u b w)) h.2.2 (submoduleMembership hx)⟩
theorem mulMemSubmodule_2 (h : D.SubSubmoduleCondition U y) (hx : x ∈ submoduleInProof_2 U) : ad D.L ℝ y *ᵥ x ∈ submoduleInProof_2 U :=
  (Submodule.span_le (p := (submoduleInProof_2 U).comap (ad D.L ℝ y).mulVecLin)).2 (Set.forall_mem_image.2 h.2.2) hx

theorem submoduleSubmoduleIff (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (h : D.IntegralIdentityLogCondition U y) (hx : D.SubSubmoduleCondition U x) : x ∈ D.submoduleSubmodule U y := by
  have n1 := submoduleSubmoduleIdentity h
  have n2Impl := (addBound_3 D U y n1).2.2.2.1
  obtain ⟨a, a1, a2⟩ := (addBound_3 D U x hx).2.2.1
  have z : ∀ a ∈ U, ∀ b ∈ D.cenImpl U, ad D.L ℚ a *ᵥ b = 0 := fun a u b w =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w a) u
  have s : submoduleInProof_2 (U ⊔ D.cenImpl U) ≤ submoduleInProof_2 U ⊔ submoduleInProof_2 (D.cenImpl U) := Submodule.span_le.2 (Set.forall_mem_image.2 fun c w => by
    obtain ⟨p, p1, q, q1Impl, rfl⟩ := Submodule.mem_sup.1 w
    exact Submodule.mem_sup.2 ⟨_, submoduleMembership p1, _, submoduleMembership q1Impl, funext fun i => (Rat.cast_add _ _).symm⟩)
  refine (((dimInProof_3 D U y n1).2.1 (U ⊔ D.cenImpl U) ⟨h.1, fun c w c' w' => ?_, fun c w => ?_⟩ fun c w =>
    ⟨w.1, submoduleBound le_sup_left w.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun c w => ⟨?_, w.2⟩))).ge ⟨hx.1, ?_⟩
  · obtain ⟨p, p1, q, q1Impl, rfl⟩ := Submodule.mem_sup.1 w
    obtain ⟨p', p2, q', q2Impl, rfl⟩ := Submodule.mem_sup.1 w'
    rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, z p p1 q' q2Impl, evalEqCoeff_2 _ q p', z p' p2 q q1Impl, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (h.2.1 p p1 p' p2) (n2Impl.2.1 q q1Impl q' q2Impl)
  · obtain ⟨p, p1, q, q1Impl, e⟩ := Submodule.mem_sup.1 (s (submoduleMembership w))
    rw [← e, mulVec_add]
    exact add_mem (submoduleBound le_sup_left (mulMemSubmodule_2 n1 p1)) (submoduleBound le_sup_right (mulMemSubmodule_2 n2Impl q1Impl))
  · obtain ⟨p, p1, q, q1Impl, e⟩ := Submodule.mem_sup.1 (s w.1)
    obtain ⟨t, rfl⟩ := w.2
    have q2Impl : ad D.L ℝ y *ᵥ q = 0 := submoduleMembership_17 D.L (W := ⊥) (fun a u b w => by
      rw [z a u b w]; exact funext fun _ => Rat.cast_zero) h.2.2 q1Impl
    have := congrArg (fun c => ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ c)) e
    simp only [mulVec_add, q2Impl, add_zero, mulVecLin_apply] at this
    rw [mulVec_mulVec t, mulVec_mulVec t, ← pow_three, (cardEqMinpoly h.1).1, neg_mulVec] at this
    exact neg_mem_iff.1 (this ▸ mulMemSubmodule_2 n1 (mulMemSubmodule_2 n1 p1))
  · rw [← sub_add_sub_cancel x a y]
    exact add_mem (submoduleBound le_sup_right a2) (submoduleBound le_sup_left (sub_mem a1 h.2.2))

def renameEqCoeff (N : ℕ) (v : FlipCondition D.n ℂ) : FlipCondition D.n ℂ := (N : ℂ) • 1 - v

theorem scalarColumnImage (v : FlipCondition D.n ℤ) {R : Type} [CommRing R] (x : MatrixMvPolynomialCondition D.n R) :
    v.map Int.cast *ᵥ x = ∑ j, x j • fun i => (((v *ᵥ Pi.single j 1) i : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem integralBoundMembership_9 (h : D.AddSubmonoidFormIsHomogeneousData U N v) (e : renameEqCoeff N (v.map Int.cast) *ᵥ ξ = 0) : ξ ∈ integralBound U := by
  rw [renameEqCoeff, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, scalarColumnImage] at e
  rw [← (integralBound U).smul_mem_iff (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.2 h.1.ne'), e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span 
    ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]⟩)

theorem castEqZero (h : D.AddSubmonoidFormIsHomogeneousData U N v) (hy : D.SubSubmoduleCondition U y) (hx : x ∈ submoduleInProof_2 U) : renameEqCoeff N (v.map Int.cast) *ᵥ comapIdentity x = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (N : ℝ) • x - v.map Int.cast *ᵥ x := ⟨_, rfl⟩
  have r1 : r ∈ submoduleInProof_2 U := by
    rw [hr, scalarColumnImage]
    exact sub_mem (Submodule.smul_mem _ _ hx) (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt]⟩))
  have r2 : ∀ z ∈ submoduleInProof_2 U, r ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = 0 := fun z hz => (Submodule.span_le (p := LinearMap.ker
    ((dotProductBilin ℝ ℝ r).comp (isKillingDistinct D.L ℝ).mulVecLin))).2 (Set.forall_mem_image.2 fun c w => by
      have e : r = ∑ j, x j • isAdicCompleteIdeal ((N : ℚ) • zeroLocusGt (Pi.single j 1) - zeroLocusGt (v *ᵥ Pi.single j 1)) := by
        rw [hr, scalarColumnImage]; ext i; simp [isAdicCompleteIdeal, zeroLocusGt, mul_sub, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), mul_comm]
      change r ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal c = 0
      rw [e, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      have := (h.2 (Pi.single j 1)).2 c w
      generalize (N : ℚ) • zeroLocusGt (Pi.single j 1) - zeroLocusGt (v *ᵥ Pi.single j 1) = t at this ⊢
      simp only [dotProduct, mulVec, isAdicCompleteIdeal, isKillingDistinct, of_apply] at this ⊢
      exact_mod_cast this) hz
  have tendstoGtAtTop : r = 0 := by_contra fun e => ((cardEqMinpoly hy.1).2.dotProduct_mulVec_pos e).ne' (by
    rw [neg_mulVec, ← mulVec_mulVec, dotProduct_neg, star_trivial, r2 _, neg_zero]
    rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem r1 (Submodule.smul_mem _ _ (mulMemSubmodule_2 hy (mulMemSubmodule_2 hy r1))))
  rw [renameEqCoeff, sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  have := congrFun (hr.symm.trans tendstoGtAtTop) i
  simp only [mulVec, dotProduct, comapIdentity, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_apply, Pi.zero_apply] at this ⊢
  exact_mod_cast this

theorem comapIdentityEqOfRealHom_2 (y : MatrixMvPolynomialCondition D.n ℝ) : D.ofRealIdentity_2 y = ofRealHom.mapMatrix (ad D.L ℝ y) := (algebraMapIdentity_2 D.L ofRealHom y).symm

theorem castIdentity_10 (auImpl : PureShimura.N.SubfieldCountableCondition) (hx : x ∈ D.X) (h : D.DifferentiableOnIccCondition (v.map Int.cast) x) :
    renameEqCoeff N (v.map Int.cast) * D.ofRealIdentity_2 x = D.ofRealIdentity_2 x * renameEqCoeff N (v.map Int.cast) := by
  have e : ofRealHom.mapMatrix (v.map (Int.cast : ℤ → ℝ)) = v.map Int.cast := by ext i j; simp
  have := congrArg ofRealHom.mapMatrix (((auImpl D).2.2 x hx).2.2.1 (v.map Int.cast) ((congrArg (D.DifferentiableOnIccCondition · x) e).mpr h))
  rw [map_mul, map_mul, e, ← comapIdentityEqOfRealHom_2] at this
  rw [renameEqCoeff, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def submoduleInProof_3 (y : MatrixMvPolynomialCondition D.n ℝ) (a : ℂ) (u : MatrixMvPolynomialCondition D.n ℂ) : Prop := D.ofRealIdentity_2 y *ᵥ u = a • u

theorem expIdentity (h : y ∈ D.X) : D.ofRealIdentity_2 y * (D.ofRealIdentity_2 y * D.ofRealIdentity_2 y) = -D.ofRealIdentity_2 y := by
  rw [← pow_three, comapIdentityEqOfRealHom_2, ← map_pow, (cardEqMinpoly h).1, map_neg]
theorem mulIdentity_354 (h : y ∈ D.X) : D.ofRealIdentity_2 y * D.pm y = -I • D.pm y ∧ D.pm y * D.ofRealIdentity_2 y = -I • D.pm y ∧
    D.ofRealIdentity_2 y * D.natDegreeNeEval_2 y = I • D.natDegreeNeEval_2 y := by
  simp only [pm, natDegreeNeEval_2, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, mul_neg, mul_assoc, expIdentity h]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> first | ring1 | linear_combination (1 / 2) * I_mul_I
theorem submoduleInProof_230 (h : y ∈ D.X) (u : MatrixMvPolynomialCondition D.n ℂ) : submoduleInProof_3 y (-I) (D.pm y *ᵥ u) := by
  rw [submoduleInProof_3, mulVec_mulVec, (mulIdentity_354 h).1, smul_mulVec]
theorem submoduleInProof_178 (h : y ∈ D.X) (u : MatrixMvPolynomialCondition D.n ℂ) : submoduleInProof_3 y I (D.natDegreeNeEval_2 y *ᵥ u) := by
  rw [submoduleInProof_3, mulVec_mulVec, (mulIdentity_354 h).2.2, smul_mulVec]
theorem submoduleInProof_3.smul (h : submoduleInProof_3 y a u) (c : ℂ) : submoduleInProof_3 y a (c • u) := by rw [submoduleInProof_3, mulVec_smul, h, smul_comm]
theorem submoduleInProof_3.existsCharZeroIsAlgClosed (h : submoduleInProof_3 y a u) : submoduleInProof_3 y a (-u) := by rw [submoduleInProof_3, mulVec_neg, h, smul_neg]
theorem submoduleInProof_3.pm (h : submoduleInProof_3 y a u) (e : I * a = a * a) : D.pm y *ᵥ u = 0 := by
  rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, smul_smul, e,
    sub_self, smul_zero]
theorem submoduleInProof_3.shift (h : submoduleInProof_3 y a ξ) : D.ofRealIdentity_2 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.ofRealIdentity_2 y + a • ad D.L ℂ ξ := by
  rw [← matrixMapSmulEq, ← h, ofRealIdentity_2, arithmeticEqMvPolynomial, add_sub_cancel]
theorem submoduleInProof_3.colIdentity (h : submoduleInProof_3 y a ξ) (h' : submoduleInProof_3 y b u) : submoduleInProof_3 y (a + b) (ad D.L ℂ ξ *ᵥ u) := by
  rw [submoduleInProof_3, mulVec_mulVec, h.shift, add_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_mulVec, add_smul, add_comm]
theorem submoduleInProof_3.aevalIff (hy : y ∈ D.X) (k : ℤ) (h : submoduleInProof_3 y a u) (e : a = k * I) (e' : k - k ^ 3 ≠ 0) : u = 0 := by
  have := congrArg (· *ᵥ u) (expIdentity hy)
  simp only [← mulVec_mulVec, neg_mulVec, show D.ofRealIdentity_2 y *ᵥ u = a • u from h, mulVec_smul, smul_smul] at this
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at this
  refine (smul_eq_zero.1 this).resolve_left fun z => mul_ne_zero (Int.cast_ne_zero.2 e') I_ne_zero ?_
  rw [e] at z
  push_cast
  linear_combination z - k ^ 3 * I * I_mul_I
theorem submoduleComapIdentity (y : MatrixMvPolynomialCondition D.n ℝ) : submoduleInProof_3 y 0 (comapIdentity y) :=
  (self_eq_neg.1 (evalEqCoeff_2 D.L (comapIdentity y) (comapIdentity y))).trans (zero_smul ℂ (comapIdentity y)).symm

theorem triImpl (hy : y ∈ D.X) {ζ : MatrixMvPolynomialCondition D.n ℂ} (h1 : submoduleInProof_3 y (-I) ξ) (h2 : submoduleInProof_3 y (-I) η) (h3 : submoduleInProof_3 y (-I) ζ) :
    ad D.L ℂ ξ * (ad D.L ℂ η * ad D.L ℂ ζ) = 0 := ext_iff_mulVec.2 fun u => by
  have h0 : submoduleInProof_3 y 0 ((1 + D.ofRealIdentity_2 y * D.ofRealIdentity_2 y) *ᵥ u) := by
    rw [submoduleInProof_3, mulVec_mulVec, mul_add, expIdentity hy, mul_one, add_neg_cancel, zero_mulVec, zero_smul]
  have e : u = (1 + D.ofRealIdentity_2 y * D.ofRealIdentity_2 y) *ᵥ u + D.pm y *ᵥ u + D.natDegreeNeEval_2 y *ᵥ u := by
    rw [← add_mulVec, ← add_mulVec, show 1 + D.ofRealIdentity_2 y * D.ofRealIdentity_2 y + D.pm y + D.natDegreeNeEval_2 y = 1 by rw [Dt.pm, natDegreeNeEval_2, sq]; module,
      one_mulVec]
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simp only [mulVec_add]
  rw [(h1.colIdentity (h2.colIdentity (h3.colIdentity h0))).aevalIff hy (-3) (by push_cast; ring) (by norm_num),
    (h1.colIdentity (h2.colIdentity (h3.colIdentity (submoduleInProof_230 hy u)))).aevalIff hy (-4) (by push_cast; ring) (by norm_num),
    (h1.colIdentity (h2.colIdentity (h3.colIdentity (submoduleInProof_178 hy u)))).aevalIff hy (-2) (by push_cast; ring) (by norm_num), add_zero, add_zero]

theorem addEqMul_10 (hy : y ∈ D.X) (h1 : submoduleInProof_3 y (-I) ξ) (h2 : submoduleInProof_3 y (-I) η) : D.e2 (ξ + η) = D.e2 ξ * D.e2 η := by
  have c := arithmeticEqMvPolynomial D.L η ξ
  rw [(h2.colIdentity h1).aevalIff hy (-2) (by push_cast; ring) (by norm_num), xEqZero_2, eq_comm, sub_eq_zero] at c
  simp only [e2, addIdentity_2, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, c,
    triImpl hy h1 h1 h2, triImpl hy h1 h2 h2, mul_zero, smul_zero]
  module
theorem mulEqOne_11 (hy : y ∈ D.X) (h : submoduleInProof_3 y (-I) ξ) : D.e2 (-ξ) * D.e2 ξ = 1 ∧ D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [← addEqMul_10 hy h.existsCharZeroIsAlgClosed h, ← addEqMul_10 hy h h.existsCharZeroIsAlgClosed, neg_add_cancel, add_neg_cancel]
  simp [e2, xEqZero_2]
theorem addIdentity_155 (ξ u : MatrixMvPolynomialCondition D.n ℂ) :
    D.e2 ξ *ᵥ u = u + ad D.L ℂ ξ *ᵥ u + (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ u) := by
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem comapIdentityIdentity_22 (h : submoduleInProof_3 y (-I) ξ) : D.e2 ξ *ᵥ comapIdentity y = comapIdentity y + I • ξ := by
  have e : ad D.L ℂ ξ *ᵥ comapIdentity y = I • ξ := (evalEqCoeff_2 _ _ _).trans ((congrArg Neg.neg h).trans (by rw [neg_smul, neg_neg]))
  rw [addIdentity_155, e, mulVec_smul, self_eq_neg.1 (evalEqCoeff_2 D.L ξ ξ), smul_zero, smul_zero, add_zero]

end PureShimura.SubmoduleCondition_4
