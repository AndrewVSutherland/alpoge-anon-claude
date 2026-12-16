import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.LieLattices.BallX
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : Dt} {y y' b v : MatrixMvPolynomialCondition D.n ℝ} {w ξ : MatrixMvPolynomialCondition D.n ℂ}

def ofRealAmToLinearMap (n : ℕ) : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition n ℂ := ofRealAm.toLinearMap.compLeft _
theorem continuousComapIdentity (x : MatrixMvPolynomialCondition n ℝ) : comapIdentity x = ofRealAmToLinearMap n x := rfl
theorem comapIdentityIdentity_4 (x z : MatrixMvPolynomialCondition D.n ℝ) : D.ofRealIdentity_2 x *ᵥ comapIdentity z = comapIdentity (ad D.L ℝ x *ᵥ z) := by rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, comapIdentityEqOfReal]
theorem yMemPts (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem connectedComponentInEqPtsEq (h : y ∈ D.X) : hermitianDomain D.L y = D.X := (connectedComponentIn_eq h).symm
theorem iffMulVecLinApplyMulVecNeg (h : y ∈ pts D.L) : b ∈ D.pp y ↔ PpImpl D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ mulVecMulVecNegMulVec h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, iffMatrixAddMulVec.1 p, neg_neg]⟩⟩
theorem lieIff_2 : b ∈ Lie.pp D.L y ↔ PpImpl D.L y b := by
  rw [iffMatrixAddMulVec, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem lieIdentity_4 (h : y ∈ pts D.L) : Lie.tailGt D.L y = fromBlocksIdentity D.L y := Set.ext fun b => (and_congr_left' lieIff_2).trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.mulEqDiagonal_2 a m
        have := aPosInProof (a := 1 - a * a) (matrixPosDef h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        aPosInProof (matrixPosDef h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.mulEqDiagonal_2 a m
        have := mul_pos (l a v k d) (l _ _ (p.mulEqDiagonal_2 h k) fun q => d (by rw [← sumIffAeval h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem addIdentity_175 {s : ℂ} (e : D.ofRealIdentity_2 y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.natDegreeNeEval_2 y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [Dt.pm, Dt.natDegreeNeEval_2, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem continuousInProof_10 (e : D.ofRealIdentity_2 y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.natDegreeNeEval_2 y *ᵥ w = w :=
  ⟨by rw [(addIdentity_175 e).1, sub_self, mul_zero, zero_smul], by rw [(addIdentity_175 e).2, I_mul_I]; module⟩
theorem wIdentity_4 (e : D.ofRealIdentity_2 y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(addIdentity_175 e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem comapIdentityIdentity_29 (p : PpImpl D.L y v) : D.ofRealIdentity_2 y *ᵥ (comapIdentity (ad D.L ℝ y *ᵥ v) + I • comapIdentity v) = I • (comapIdentity (ad D.L ℝ y *ᵥ v) + I • comapIdentity v) := by
  rw [mulVec_add, mulVec_smul, comapIdentityIdentity_4, comapIdentityIdentity_4, iffMatrixAddMulVec.1 p, smul_add, smul_smul, I_mul_I, continuousComapIdentity (-v), map_neg, continuousComapIdentity v]; module
theorem lieIdentity_2 (p : PpImpl D.L y b) : D.ofRealIdentity_2 y *ᵥ Lie.xiImpl D.L y b = -I • Lie.xiImpl D.L y b := by
  rw [Lie.xiImpl, Lie.colIdentity, mulVec_add, mulVec_smul, comapIdentityIdentity_4, comapIdentityIdentity_4, iffMatrixAddMulVec.1 p, smul_add, smul_smul, neg_mul, I_mul_I, continuousComapIdentity (-b), map_neg,
    continuousComapIdentity b]
  module
theorem continuousInProof_5 (e : D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ comapIdentity y = comapIdentity y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ comapIdentity y = I • ξ := by rw [mulVecDotProductEq, show ad D.L ℂ (comapIdentity y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [Dt.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, valueEqZero_5, one_mulVec]; simp
theorem expInProof_50 {Y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ pts D.L) (p : PpImpl D.L y Y) (q : PpImpl D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    PpImpl D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [iffMatrixAddMulVec, ← k, ← (p.ex h).1.colIdentity, ← (p.ex h).1.colIdentity, iffMatrixAddMulVec.1 q, mulVec_neg]
theorem comapIdentityIdentity_16 (h : y ∈ pts D.L) (m : b ∈ fromBlocksIdentity D.L y) : D.ofRealIdentity_2 (primrecGtUnpair_2 D.L y b) *ᵥ (comapIdentity (primrecGtUnpair_2 D.L y b) - (comapIdentity y + I • Lie.xiImpl D.L y b)) =
    I • (comapIdentity (primrecGtUnpair_2 D.L y b) - (comapIdentity y + I • Lie.xiImpl D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := expIdentity_27 h m
  have q := comapIdentityIdentity_29 (expInProof_50 h p m.1 k)
  have r := congrArg (ofRealAmToLinearMap _) ((evalIff_5 m).1 (rfl : primrecGtUnpair_2 D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(comapIdentity (ad D.L ℝ (primrecGtUnpair_2 D.L y b) *ᵥ b) + I • comapIdentity b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVecDotProductEq b, map_sub, map_add, map_neg] at r
  simp only [Lie.xiImpl, Lie.colIdentity, continuousComapIdentity]
  linear_combination (norm := module) r - I_mul_I • ofRealAmToLinearMap _ (ad D.L ℝ y *ᵥ b)
theorem ofRealPosDef {M : FlipCondition n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := mulEqDiagonal_3 h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem valueEqZero_1047 {Q G G' P : FlipCondition n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : MatrixMvPolynomialCondition n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem mulIdentity_150 (h : y ∈ pts D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.ofRealIdentity_2 y * D.ofRealIdentity_2 y ^ 2 = -D.ofRealIdentity_2 y := (pow_succ' _ 2).symm.trans (comapIdentityIdentity h)
  have a' : D.ofRealIdentity_2 y ^ 2 * D.ofRealIdentity_2 y = -D.ofRealIdentity_2 y := (pow_succ _ 2).symm.trans (comapIdentityIdentity h)
  have a2 : D.ofRealIdentity_2 y ^ 2 * D.ofRealIdentity_2 y ^ 2 = -D.ofRealIdentity_2 y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.ofRealIdentity_2 y
  simp only [Dt.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.ofRealIdentity_2 y ^ 2
theorem detNeZero_11 (h : y ∈ pts D.L) (m : b ∈ fromBlocksIdentity D.L y) :
    (D.pm (primrecGtUnpair_2 D.L y b) * D.pm y + (1 - D.pm (primrecGtUnpair_2 D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := expIdentity_27 h m
  have e := congrArg ofRealHom.mapMatrix (expEqOne_4 (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := ofRealPosDef (p.ex h).2.2.1
  have a : D.ofRealIdentity_2 (primrecGtUnpair_2 D.L y b) = _ := (comapIdentityEqOfRealHom _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.singleIdentity_3 (expEqOne_4 _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * matrixInProof_17 D.L y = -(matrixInProof_17 D.L y * ad D.L ℝ y) by
    rw [matrixInProof_17]
    linear_combination (norm := noncomm_ring) isKillingDistinct D.L ℝ * matrixIdentity_511 h.1 - isKillingDistinct D.L ℝ * matrixIdentity_213 h.1 - mulIdentity_13 (L := D.L) y * matrixInProof_21 D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.ofRealIdentity_2 y := (comapIdentityEqOfRealHom y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.ofRealIdentity_2 y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (matrixInProof_17 D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := mulIdentity_150 h
  have c : D.pm (primrecGtUnpair_2 D.L y b) = G * D.pm y * G' := by
    simp only [Dt.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.ofRealIdentity_2 y * e' * D.ofRealIdentity_2 y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.ofRealIdentity_2 y)ᴴ ^ 2 * Q = Q * D.ofRealIdentity_2 y ^ 2 := by linear_combination (norm := noncomm_ring) (D.ofRealIdentity_2 y)ᴴ * s - s * D.ofRealIdentity_2 y
    simp [Dt.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have z1Impl := valueEqZero_1047 q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have z2Impl := valueEqZero_1047 q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, z1Impl, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, z1Impl, one_mulVec, sub_zero] at z2Impl
  exact d z2Impl
theorem lieIdentity (h : y ∈ pts D.L) (m : b ∈ fromBlocksIdentity D.L y) : D.co y (primrecGtUnpair_2 D.L y b) = Lie.xiImpl D.L y b := by
  have a := (continuousInProof_10 (comapIdentityIdentity_16 h m)).1
  have c := (addIdentity_175 (D := D) (y := primrecGtUnpair_2 D.L y b) ((valueEqZero_5 _).trans (zero_smul ℂ _).symm)).1
  have x := wIdentity_4 (lieIdentity_2 m.1)
  rw [Dt.co, ← mulVec_smul, show I • _ = (D.pm (primrecGtUnpair_2 D.L y b) * D.pm y + (1 - D.pm (primrecGtUnpair_2 D.L y b)) * (1 - D.pm y)) *ᵥ Lie.xiImpl D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (detNeZero_11 h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (primrecGtUnpair_2 D.L y b) *ᵥ Lie.xiImpl D.L y b
theorem xMembership_20 (h : y ∈ pts D.L) (m : b ∈ fromBlocksIdentity D.L y) : {x | PpImpl D.L y x → x ∈ fromBlocksIdentity D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : MatrixMvPolynomialCondition D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (matrixInProof_17 D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (matrixInProof_17 D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (matrixInProof_17 D.L y)ᵀ = matrixInProof_17 D.L y from (matrixPosDef h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem lieEqB (y b : MatrixMvPolynomialCondition D.n ℝ) : (fun i => (Lie.xiImpl D.L y b i).re) = b := funext fun i => by simp [Lie.xiImpl, comapIdentity]
theorem subringLie_3 (h : y ∈ D.X) (m : b ∈ fromBlocksIdentity D.L y) : D.subringInProof_7 (Lie.xiImpl D.L y b) y (primrecGtUnpair_2 D.L y b) :=
  ⟨(connectedComponentInEqPtsEq h).le ((isClosedIdentity (yMemPts h)).1.ge ⟨b, m, rfl⟩), by rw [continuousInProof_5 (lieIdentity_2 m.1)]; exact (continuousInProof_10 (comapIdentityIdentity_16 (yMemPts h) m)).2⟩
theorem lieInProof_6 : Lie.TailGtPolynomialCondition := fun _ _ h => ⟨connectedComponentInEqPtsEq h, Submodule.ext fun _ => lieIff_2.trans (iffMulVecLinApplyMulVecNeg (yMemPts h)).symm, fun _ m =>
  ⟨lieIdentity (yMemPts h) ((lieIdentity_4 (yMemPts h)).le m), subringLie_3 h ((lieIdentity_4 (yMemPts h)).le m)⟩⟩

end PureShimura.L
