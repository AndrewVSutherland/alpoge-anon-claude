import P.MixedShimuraVarieties.MixedShimuraData.DiagPosNormReal
import P.MixedShimuraVarieties.MixedShimuraData.BinaryPolynomial
import P.MixedShimuraVarieties.LieAlgebraLifts.SubfieldIff
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.ComapIdentityIsGaloisCondition
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.ModelSequenceOfBlowupsCondition
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl matrixInProof_36 matrixInProof_37)
open SiegelModularVarieties.SequenceOfBlowupsCondition (isTranscendenceBasisEqTrdeg sym)
open OptimalSubvarieties (analyticAtIdentity bkImpl SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition matrixInProof_12 rankLeMinpoly morGt ssImpl detEqUniv subringInProof_9 subalgebraInProof_3 e3Impl)
section
variable {ι a b : Type} {R : Subalgebra ℂ (ι → ℂ)} {F : ι → Matrix a b ℂ}
theorem valuationBound (h : ConstAlgebraMapMemCondition R F) : PrimrecConstCondition R F := fun i j => h (entryLinearMap ℂ ℂ i j)
theorem PrimrecConstCondition.zMod_7 [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (h : PrimrecConstCondition R F) : ConstAlgebraMapMemCondition R F :=
  ConstAlgebraMapMemCondition.productSubmodules (E := b → ℂ) fun i => .productSubmodules fun j => .subringLinearMap (h i j)
end
variable {n g r : ℕ} {D : Datum n} {μ₀ μ s ξ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) {F : FrameMatrix D μ₀}
section
variable (R : Type) [Field R] [CharZero R] {R' : Type} [Field R'] [CharZero R']
def toPArithmeticAction : MatrixMvPolynomialCondition n R →ₗ[R] matrixSymplecticGroup (g + r) R := Fintype.linearCombination R fun i => mvPolynomialInProof_5 R (e.ρ (Pi.single i 1))
variable {R}
theorem convRhsPiEqSumUnivEq (x : MatrixMvPolynomialCondition n ℚ) : toPArithmeticAction e ℚ x = e.ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [toPArithmeticAction, Fintype.linearCombination_apply, mvPolynomialEqA]
theorem linearCombinationApplyMatrixEq (f : R →+ R') (x : MatrixMvPolynomialCondition n R) : (toPArithmeticAction e R x).map f = toPArithmeticAction e R' (f ∘ x) := by
  ext; simp [toPArithmeticAction, Fintype.linearCombination_apply, Matrix.sum_apply, mvPolynomialInProof_5, mul_comm (x _), ← Rat.smul_def, mul_comm (f _), map_rat_smul]
theorem mvPolynomialIdentity_400 (x : MatrixMvPolynomialCondition n ℚ) : toPArithmeticAction e R (ofRealIdentity_3 R x) = mvPolynomialInProof_5 R (e.ρ x) := convRhsPiEqSumUnivEq e x ▸ (linearCombinationApplyMatrixEq e (Rat.castHom R).toAddMonoidHom x).symm
theorem mulIdentity_775 (x y : MatrixMvPolynomialCondition n R) : toPArithmeticAction e R (ad D.L R x *ᵥ y) = toPArithmeticAction e R x * toPArithmeticAction e R y - toPArithmeticAction e R y * toPArithmeticAction e R x := sumIdentity_20 _ (fun i j => by
  rw [← mvPolynomialIdentity_15, ← mvPolynomialIdentity_15, ← show ∀ P Q : matrixSymplecticGroup (g + r) ℚ, mvPolynomialInProof_5 R (P - Q) = mvPolynomialInProof_5 R P - mvPolynomialInProof_5 R Q from map_sub (Rat.castHom R).mapMatrix,
    ← (e.colIdentity _).2.2, ← mvPolynomialIdentity_400]
  exact congrArg (toPArithmeticAction e R) (funext fun k => by simp [ofRealIdentity_3, ad, Pi.single_apply])) x y
theorem mulVecMulVecColIdentityEq (x y : MatrixMvPolynomialCondition n R) : mvPolynomialInProof_5 R e.α *ᵥ ad D.L R x *ᵥ y = ad B.D.L R (mvPolynomialInProof_5 R e.α *ᵥ x) *ᵥ mvPolynomialInProof_5 R e.α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, show mvPolynomialInProof_5 R e.α * ad D.L R x = ad B.D.L R (mvPolynomialInProof_5 R e.α *ᵥ x) * mvPolynomialInProof_5 R e.α from
    mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, S.matrixIdentityMapNegEq, S.matrixIdentityMapNegEq, castHomIdentity_2, (e.colIdentity _).2.1]]
theorem inj {x : MatrixMvPolynomialCondition n R} (h : toPArithmeticAction e R x = 0) (h' : mvPolynomialInProof_5 R e.α *ᵥ x = 0) : x = 0 := xEqZero_5 fun φ => e.inj.2.1 _
  ((convRhsPiEqSumUnivEq e _).symm.trans ((linearCombinationApplyMatrixEq e φ.toAddMonoidHom x).symm.trans (by rw [h]; exact Matrix.map_zero _ φ.map_zero)))
  (by rw [← castHomIdentity_2, h']; exact funext fun _ => φ.map_zero)
theorem mulIdentity_807 (x : MatrixMvPolynomialCondition n R) : toPArithmeticAction e R (W D R *ᵥ x) = toPArithmeticAction e R x * analyticAtIdentity 1 0 0 0 - analyticAtIdentity 1 0 0 0 * toPArithmeticAction e R x := by
  rw [W, mulIdentity_775, mvPolynomialIdentity_400, e.inj.2.2.1, show mvPolynomialInProof_5 R (-OptimalSubvarieties.submatrixIdentity_2 g r) = -analyticAtIdentity 1 0 0 0 from (map_neg (Rat.castHom R).mapMatrix _).trans
    (congrArg _ ((auxData (Rat.castHom R) _ _ _ _).trans (by simp))), neg_mul, mul_neg, neg_sub_neg]
theorem top {s : MatrixMvPolynomialCondition n R} (h : s ∈ G D R 2) (x : MatrixMvPolynomialCondition n R) : ad D.L R s *ᵥ x ∈ G D R 2 := by
  rw [← mulEqSubring (D := D) x, mulVec_add, mulVec_add, valueEqZero_108 h (matrixEqOne_4 x), valueEqZero_90 h (prodEqMul x), add_zero, add_zero]
  exact addMembership_2 h (matrixEqZero_4 x)
end
theorem hm2Impl (h : s ∈ G D ℂ 2) : MvPolynomialIsHomogeneousCondition D.L (1 + ad D.L ℂ s) ∧ (1 + ad D.L ℂ s) * (1 + ad D.L ℂ (-s)) = 1 := by
  have z : ∀ u ∈ G D ℂ 2, ad D.L ℂ u * ad D.L ℂ s = 0 := fun u m => aEqB_2 fun v => by rw [← mulVec_mulVec, valueEqZero_90 m (top h v), zero_mulVec]
  refine ⟨fun x => ?_, by rw [matrixMapNegEq, add_mul, mul_add, mul_add, mul_neg (ad D.L ℂ s), z s h]; simp⟩
  rw [add_mulVec, one_mulVec, addIdentity_2, add_mul (ad D.L ℂ x), mul_add (ad D.L ℂ (_ *ᵥ _)), z _ (top h x), mulIdentity_3]
  noncomm_ring
theorem hmcImpl {a : FlipCondition n ℝ} (h : ArithmeticActionCondition_2 D μ₀ a) : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_12 a) ∧ matrixInProof_12 a * matrixInProof_12 a⁻¹ = 1 := by
  refine ⟨fun x => ?_, by rw [← zMod_10, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
  have k : ∀ u, matrixInProof_12 a * ad D.L ℂ (comapIdentity u) = ad D.L ℂ (matrixInProof_12 a *ᵥ comapIdentity u) * matrixInProof_12 a := fun u => by
    rw [matrixInProof_12, ← comapIdentityEqOfReal, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]; exact (zMod_10 _ _).symm.trans ((congrArg matrixInProof_12 (h.2.1 u)).trans (zMod_10 _ _))
  rw [show x = comapIdentity (re ∘ x) + I • comapIdentity (im ∘ x) from funext fun i => by simp [comapIdentity, mul_comm I], mulVec_add, mulVec_smul, addIdentity_2, addIdentity_2,
    matrixMapSmulEq, matrixMapSmulEq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k, k]
theorem finrankIdentity {a a' : FlipCondition n ℂ} (h : MvPolynomialIsHomogeneousCondition D.L a ∧ a * a' = 1) (f : IsFrame D μ₀ μ F) (m : a' *ᵥ μ ∈ hermitianDomain D μ₀) :
    IsFrame D μ₀ (a' *ᵥ μ) (aᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose a ▸ isUnit_det_of_right_inverse h.2)).trans f.2.2⟩
  change _ * (aᵀ * of F) = -(aᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.1, mulVec_mulVec, h.2, one_mulVec, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem mvPolynomialEqAeval (m : μ ∈ hermitianDomain D μ₀) : (e.σ μ).1 ∈ detEqUniv g r ∧ (e.σ μ).2 ∈ B.D.X ∧ comapIdentity (e.σ μ).2 = I • mvPolynomialInProof_5 ℂ e.α *ᵥ μ ∧
    OptimalSubvarieties.grImpl (e.σ μ).1 = (2 * I) • toPArithmeticAction e ℂ μ := have := (e.pt μ _).1 ⟨m, rfl⟩; ⟨this.1.1, this.1.2, this.2⟩
variable (l : coefficientNormImpl) (M : SubringSubalgebraCondition) (NumberFieldValuationCondition : DetMatrixCondition) (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D)
include auImpl h₀ in
theorem cardEqLinearMap (f : IsFrame D μ₀ μ F) {x} (h : (of F)ᵀ *ᵥ x = 0) : ∃ z, x = ad D.L ℂ μ *ᵥ z + z := by
  obtain ⟨a, s, ha, hs, q⟩ := ((auImpl n D μ₀ h₀).2.1 μ f.1).2.1
  have i : matrixInProof_12 a * (1 + ad D.L ℂ s) * ((1 + ad D.L ℂ (-s)) * matrixInProof_12 a⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 + _), (hm2Impl hs).2, one_mul, (hmcImpl ha).2]
  have k : (ad D.L ℂ μ + 1).rank = (ad D.L ℂ μ₀ + 1).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse i), ← rank_mul_eq_right_of_isUnit_det _ (ad D.L ℂ μ₀ + 1)
      (isUnit_det_of_right_inverse i), add_mul, mul_add _ (ad D.L ℂ μ₀), (hmcImpl ha).1.mul (hm2Impl hs).1 μ₀, one_mul, mul_one, q]
    rfl
  have d := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have b := (ad D.L ℂ μ₀ + 1).rank_le_width
  obtain ⟨z, e⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.range (ad D.L ℂ μ + 1).mulVecLin) (S₂ := LinearMap.ker (of F)ᵀ.mulVecLin)
    (by
      rintro _ ⟨z, rfl⟩
      change (of F)ᵀ *ᵥ _ *ᵥ z = 0
      rw [mulVec_mulVec, Matrix.mul_add, show (of F)ᵀ * ad D.L ℂ μ = -(of F)ᵀ by
        rw [← transpose_neg, ← f.2.1, transpose_mul, transpose_transpose], Matrix.mul_one, neg_add_cancel, zero_mulVec]) (by
      rw [← Matrix.rank, rank_transpose, f.2.2, Module.finrank_fin_fun] at d
      rw [← Matrix.rank, k]
      have : complexDimension D μ₀ = n - (ad D.L ℂ μ₀ + 1).rank := rfl
      omega)).ge h
  exact ⟨z, by rw [← e, mulVecLin_apply, add_mulVec, one_mulVec]⟩
include l M NumberFieldValuationCondition
theorem matrixIdentity_139 {a} (ha : ArithmeticActionCondition_2 D μ₀ a) (m : μ ∈ hermitianDomain D μ₀) : (ssImpl (e.σ (matrixInProof_12 a *ᵥ μ)).1).map im = (ssImpl (e.σ μ).1).map im := by
  have k : ∀ μ ∈ hermitianDomain D μ₀, toPArithmeticAction e ℝ (ad D.L ℝ (im ∘ ((2 * I) • μ)) *ᵥ (re ∘ ((2 * I) • μ))) = analyticAtIdentity 0 0 0 ((4 : ℝ) • (ssImpl (e.σ μ).1).map im) :=
    fun μ m => by
      rw [← mulIdentity_238 l M NumberFieldValuationCondition (mvPolynomialEqAeval e m).1, (mvPolynomialEqAeval e m).2.2.2, ← map_smul, mulIdentity_775]
      exact congrArg₂ (fun P Q => P * Q - Q * P) (linearCombinationApplyMatrixEq e imAddGroupHom _).symm (linearCombinationApplyMatrixEq e reAddGroupHom _).symm
  have z : mvPolynomialInProof_5 ℝ e.α *ᵥ (im ∘ ((2 * I) • μ)) = 0 := funext fun i => by
    simpa [comapIdentity, mvPolynomialInProof_5, mulVec, dotProduct, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg im (congrFun (mvPolynomialEqAeval e m).2.2.1 i).symm
  have c : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ ((2 * I) • matrixInProof_12 a *ᵥ μ) = a *ᵥ (f ∘ ((2 * I) • μ)) := fun f => by
    rw [← mulVec_smul]
    generalize (2 * I) • μ = ν
    exact funext fun i => by simp [matrixInProof_12, mulVec, dotProduct, ← real_smul]
  have k' := k _ (ha.2.2.2.le ⟨μ, m, rfl⟩)
  erw [c imLm, c reLm, ← MvPolynomialIsHomogeneousCondition.colIdentity ha.2.1, ha.2.2.1 _ (sub_eq_zero.1 (inj e ?_ ?_)), k μ m] at k'
  · have := congrArg constantCoeffEqAdd k'
    rw [sIdentity_22, sIdentity_22] at this
    exact smul_right_injective _ (by norm_num) this.symm
  · erw [map_sub, map_smul, mulIdentity_807, k μ m, ringHomEqSupport.2 (by rw [sIdentity_22])]
    simp
  · erw [mulVec_sub, mulVec_smul, mulVecMulVecColIdentityEq, mulVecMulVecColIdentityEq e (im ∘ _), z]
    simp [valueEqZero]
include auImpl h₀
theorem shift (m : μ ∈ hermitianDomain D μ₀) (h : s ∈ G D ℂ 2) : let x := e.σ ((1 + ad D.L ℂ s) *ᵥ μ)
    x.2 = (e.σ μ).2 ∧ rankLeMinpoly x.1 = rankLeMinpoly (e.σ μ).1 ∧ morGt x.1 = morGt (e.σ μ).1 ∧ ssImpl x.1 = ssImpl (e.σ μ).1 + constantCoeffEqAdd (toPArithmeticAction e ℂ s) := by
  have d := ((auImpl n D μ₀ h₀).2.1 μ m).1
  refine ⟨funext fun i => ?_, morGtIdentity_14 l M NumberFieldValuationCondition (mvPolynomialEqAeval e m).1 (mvPolynomialEqAeval e (d s h)).1 ?_⟩
  · have k : ∀ s ∈ G D ℂ 2, ((e.σ ((1 + ad D.L ℂ s) *ᵥ μ)).2 i : ℂ) = (e.σ μ).2 i + I * (mvPolynomialInProof_5 ℂ e.α *ᵥ ad D.L ℂ s *ᵥ μ) i := fun s h => by
      have := (mvPolynomialEqAeval e (d s h)).2.2.1
      conv_rhs at this => rw [add_mulVec, one_mulVec, mulVec_add, smul_add, ← (mvPolynomialEqAeval e m).2.2.1]
      exact congrFun this i
    have a := congrArg im (k _ ((G D ℂ 2).smul_mem I h))
    conv_rhs at a => rw [matrixMapSmulEq, smul_mulVec, mulVec_smul]
    have b := congrArg re (k s h)
    simp only [Pi.smul_apply, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] at a b
    linarith
  · rw [← ringHomEqSupport.1 ((mulIdentity_807 e s).symm.trans ((congrArg _ h).trans (map_smul _ _ _))), (mvPolynomialEqAeval e (d s h)).2.2.2, (mvPolynomialEqAeval e m).2.2.2, add_mulVec, one_mulVec,
      map_add, mulIdentity_775, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
theorem sMemEval (f : IsFrame D μ₀ μ F) (x : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (c : ℂ) (h : (of F)ᵀ *ᵥ (c • μ₀ + ξ) = 0) :
    let H := OptimalSubvarieties.grImpl (e.σ μ₀).1; let X := (2 * I) • toPArithmeticAction e ℂ ξ; let y := (e.σ μ).2; let y₁ := (e.σ μ₀).2
    (H + I • 1) * X = 0 ∧ (OptimalSubvarieties.grImpl (e.σ μ).1 - I • 1) * (c • (H + I • 1) + X) = 0 ∧
      (B.D.pm y * B.D.pm y₁ + (1 - B.D.pm y) * (1 - B.D.pm y₁)) *ᵥ mvPolynomialInProof_5 ℂ e.α *ᵥ ξ = (c * I) • B.D.pm y *ᵥ comapIdentity y₁ := by
  intro H X y y₁
  obtain ⟨z, q⟩ := cardEqLinearMap auImpl h₀ f h
  obtain ⟨a1, a2, a3, a4Impl⟩ := mvPolynomialEqAeval e f.1
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := mvPolynomialEqAeval e (mem_connectedComponentIn h₀)
  obtain ⟨c1, c2⟩ := k2Impl (X := X) (mulEqMatrix NumberFieldValuationCondition b1Impl).1 (by
    rw [b4Impl, smul_mul_assoc, mul_smul_comm _ X, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← mulIdentity_775, x, map_neg, smul_neg, smul_neg,
      neg_smul])
  refine ⟨by rw [add_mul, c1, smul_one_mul, neg_smul, neg_add_cancel], k3 (mulEqMatrix NumberFieldValuationCondition a1).1 (mulEqMatrix NumberFieldValuationCondition b1Impl).1 (isUnitInProof_52 l M NumberFieldValuationCondition a1 b1Impl) c2 ?_, ?_⟩
  · rw [← k1Impl (mulEqMatrix NumberFieldValuationCondition a1).1 (toPArithmeticAction e ℂ z), b4Impl, smul_comm, ← map_smul _ c, ← smul_add, ← map_add, q, map_add, mulIdentity_775]
    congr 2
    rw [a4Impl, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · have w : B.D.ofRealIdentity_2 y₁ *ᵥ mvPolynomialInProof_5 ℂ e.α *ᵥ ξ = -I • mvPolynomialInProof_5 ℂ e.α *ᵥ ξ := by
      rw [Dt.ofRealIdentity_2, b3Impl, matrixMapSmulEq, smul_mulVec, ← mulVecMulVecColIdentityEq, x, mulVec_neg, smul_neg, neg_smul]
    have p : B.D.pm y₁ *ᵥ mvPolynomialInProof_5 ℂ e.α *ᵥ ξ = mvPolynomialInProof_5 ℂ e.α *ᵥ ξ := by
      rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w, mulVec_smul, w]
      match_scalars; simp; norm_num
    have p' : I • B.D.pm y *ᵥ mvPolynomialInProof_5 ℂ e.α *ᵥ (c • μ₀ + ξ) = 0 := by
      rw [q, mulVec_add, mulVecMulVecColIdentityEq, ← mulVec_smul, smul_add, ← smul_mulVec, ← matrixMapSmulEq, ← a3, mulVec_add, mulVec_mulVec _ (B.D.pm y)]
      erw [(SubmoduleCondition_4.mulIdentity_354 a2).2.1]
      rw [smul_mulVec, mulVec_smul, neg_smul, neg_add_cancel]
    rw [smul_eq_zero_iff_right I_ne_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at p'
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm y₁), one_mulVec, p, sub_self, mulVec_zero, add_zero, b3Impl,
      mulVec_smul, smul_smul, mul_assoc, I_mul_I, mul_neg_one, neg_smul]
    exact eq_neg_of_add_eq_zero_right p'
theorem evalIdentity_58 (ch : N.EqvSymCondition) (polynomialInProof : N.SubfieldCountableCondition) : let R := totalDegreeEqAeval {z : MatrixMvPolynomialCondition n ℂ × FrameMatrix D μ₀ | IsFrame D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2
    PrimrecConstCondition R (fun z => (e.σ z.1).1) ∧ ConstAlgebraMapMemCondition R fun z => B.D.co B.D.y₀ (e.σ z.1).2 := by
  intro R
  obtain ⟨b1Impl, b2Impl, -⟩ := mvPolynomialEqAeval e (mem_connectedComponentIn h₀)
  have b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (n := complexDimension D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
  obtain ⟨A, hA⟩ := toLin'.surjective ((Submodule.subtype _).comp b.equivFun.symm.toLinearMap)
  have eA : ∀ c, A *ᵥ c = b.equivFun.symm c := LinearMap.congr_fun hA
  have a1 : ∀ c, ad D.L ℂ μ₀ *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => eq_neg_of_add_eq_zero_left (by
    rw [eA]; simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec] using (b.equivFun.symm c).2)
  have dt := fun y m => (((ch B.D).1 _ b2Impl).2 y m).2.2.1
  have u : ∀ z : MatrixMvPolynomialCondition n ℂ × FrameMatrix D μ₀, IsFrame D μ₀ z.1 z.2 → ((of z.2)ᵀ * A).det ≠ 0 := fun z f d => by
    obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 d
    obtain ⟨p1, p2, p3Impl⟩ := sMemEval e l M NumberFieldValuationCondition auImpl h₀ f (a1 c) 0 (by rwa [zero_smul, zero_add, mulVec_mulVec])
    rw [zero_smul, zero_add] at p2
    rw [zero_mul, zero_smul] at p3Impl
    have := inj e ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1 ((isUnitInProof_52 l M NumberFieldValuationCondition (mvPolynomialEqAeval e f.1).1 b1Impl).mul_right_eq_zero.1
      (by rw [← sub_add_add_cancel (OptimalSubvarieties.grImpl _) (OptimalSubvarieties.grImpl _) (I • 1), add_mul, p2, p1, add_zero]))) (eq_zero_of_mulVec_eq_zero (dt _ (mvPolynomialEqAeval e f.1).2.1) p3Impl)
    exact ne (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((eA c).symm.trans this)))
  have matrixZModEqEval_2 : ConstAlgebraMapMemCondition R fun z => (of z.2)ᵀ := PrimrecConstCondition.zMod_7 fun i j => mapMulExaMem (j, i)
  obtain ⟨η, v⟩ : ∃ η : MatrixMvPolynomialCondition n ℂ × FrameMatrix D μ₀ → MatrixMvPolynomialCondition (complexDimension D μ₀) ℂ, ∀ z, IsFrame D μ₀ z.1 z.2 → ((of z.2)ᵀ * A) *ᵥ η z = (of z.2)ᵀ *ᵥ (-μ₀) :=
    ⟨fun z => ((of z.2)ᵀ * A)⁻¹ *ᵥ (of z.2)ᵀ *ᵥ (-μ₀), fun z f => by rw [mulVec_mulVec, mul_nonsing_inv _ (u z f).isUnit, one_mulVec]⟩
  have mulIdentity_772 : ConstAlgebraMapMemCondition R η := .solve ((valuationBound matrixZModEqEval_2).mul (valuationBound (.const A))).zMod_7 (matrixZModEqEval_2.singleIdentity_8 (.const (-μ₀)) toLin'.toLinearMap) fun z f => ⟨u z f, v z f⟩
  have k := fun z (f : IsFrame D μ₀ z.1 z.2) => sMemEval e l M NumberFieldValuationCondition auImpl h₀ f (a1 (η z)) 1 (by
    rw [one_smul, mulVec_add, mulVec_mulVec, v z f, mulVec_neg, add_neg_cancel])
  let V := fun z => (OptimalSubvarieties.grImpl (e.σ μ₀).1 + I • 1 + (2 * I) • toPArithmeticAction e ℂ (A *ᵥ η z)) * matrixInProof_37 (e.σ μ₀).1
  have hValuationBoundIdentity : PrimrecConstCondition R V := (valuationBound ((ConstAlgebraMapMemCondition.const _).add (mulIdentity_772.natDegreeNeEval ((2 * I) • toPArithmeticAction e ℂ ∘ₗ A.mulVecLin)))).mul (valuationBound (.const _))
  refine ⟨fun i j => ConstAlgebraMapMemCondition.solve (M := fun z => (V z).toRows₂ᵀ) (b := fun z => (V z).toRows₁ i) (η := fun z => (e.σ z.1).1 i)
    (PrimrecConstCondition.zMod_7 fun p q => hValuationBoundIdentity (.inr q) p) (.productSubmodules fun p => .subringLinearMap (hValuationBoundIdentity (.inl i) p)) (fun z f => ?_) (LinearMap.proj j),
    matrixLinearMapGt ch polynomialInProof b2Impl (mem_connectedComponentIn B.D.mem) (fun z f => (mvPolynomialEqAeval e f.1).2.1)
      (.solve (.const 1) (mulIdentity_772.natDegreeNeEval ((mvPolynomialInProof_5 ℂ e.α).mulVecLin ∘ₗ A.mulVecLin)) fun z f => ⟨by simp, ?_⟩)⟩
  · exact row NumberFieldValuationCondition (mvPolynomialEqAeval e f.1).1 b1Impl (k z f).1 (by simpa only [one_smul] using (k z f).2.1) i
  · have := (k z f).2.2
    rw [one_mul] at this
    rw [one_mulVec, Dt.co, ← mulVec_smul, ← this, mulVec_mulVec, nonsing_inv_mul _ (dt _ (mvPolynomialEqAeval e f.1).2.1).isUnit, one_mulVec]
    rfl
end MixedShimura.ComapIdentityIsGaloisCondition
