import P.MixedShimuraVarieties.MixedShimuraData.MulSelfPosSumUnivSucc
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.DifferentiableMulVecLin

set_option autoImplicit false
noncomputable section
namespace MixedShimura.C
open Matrix Complex
open PureShimura (LieLattice ad isKillingDistinct comapIdentity arithmeticAction)
open PureShimura.L (MvPolynomialIsHomogeneousCondition mulIdentity_13 detNeZero matrixCastEq comapIdentityEqOfRealHom comapIdentityEqOfReal ofRealIdentity_10 matrixMapSmulEq valueEqZero idealIdentity idealIdentityIdentity idealIdentityIdentity_3)
variable {n : ℕ} {L : LieLattice n} {J₀ J : Fin n → ℝ}

def primrecGtUnpair_2 (J : Fin n → ℝ) : Fin n → ℂ := fun i => -I * J i
def psImpl (μ : Fin n → ℂ) : Fin n → ℝ := fun i => -(μ i).im
theorem jIdentity_9 (J : Fin n → ℝ) : psImpl (primrecGtUnpair_2 J) = J := funext fun i => by simp [psImpl, primrecGtUnpair_2]
theorem injectiveInProof_113 : Function.Injective (primrecGtUnpair_2 (n := n)) := Function.LeftInverse.injective jIdentity_9
theorem inlIdentity_26 (J : Fin n → ℝ) : primrecGtUnpair_2 J = -I • comapIdentity J := rfl
theorem ofRealIdentity_23 (a : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : a.map ofReal *ᵥ primrecGtUnpair_2 J = primrecGtUnpair_2 (a *ᵥ J) := by
  rw [inlIdentity_26, inlIdentity_26, comapIdentityEqOfReal, mulVec_smul]
theorem isDomainIdeal {R : Type} [Field R] [CharZero R] {k : ℕ} (hk : k ≠ 0) {x : Fin n → R} (h : x ∈ grImpl L 0 R k) : x = 0 :=
  (smul_eq_zero.1 ((bEqZero L R k x).1 h)).resolve_left (Nat.cast_ne_zero.2 hk)

theorem ptsIdentity_8 : MixedShimura.pts (degCen L) = primrecGtUnpair_2 '' PureShimura.pts L := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨J, h, rfl⟩; exact mulMemPts L J h)
  rintro _ ⟨J, v, s, p, hvImpl, hs, rfl⟩
  obtain rfl := isDomainIdeal one_ne_zero hvImpl
  obtain rfl := isDomainIdeal two_ne_zero hs
  have q := fun x => p.2.1 x ((bEqZero L ℝ 0 x).2 (by simp))
  refine ⟨J, ⟨Matrix.ext_of_mulVec_single fun i => ?_, PosDef.of_dotProduct_mulVec_pos (IsHermitian.neg ?_) fun x hx => ?_⟩, ?_⟩
  · rw [neg_mulVec]; exact (q _).1
  · show (isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))ᵀ = _
    rw [transpose_mul, matrixCastEq, transpose_add, transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add,
      smul_mul_assoc, mul_assoc, mulIdentity_13, mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, mul_assoc, one_mul, mul_one,
      mul_smul_comm]
  · rw [neg_mulVec, dotProduct_neg, star_trivial]
    refine neg_pos.2 ((q x).2 hx ?_)
    rw [show ofRealIdentity_3 ℝ (degCen L).w = 0 from funext fun i => by simp [ofRealIdentity_3, degCen], mulVec_zero, dotProduct_zero]
  · funext i; simp [degCen, ad, primrecGtUnpair_2]

theorem isClosedIdentity (h : J₀ ∈ PureShimura.pts L) : MixedShimura.hermitianDomain (degCen L) (primrecGtUnpair_2 J₀) = primrecGtUnpair_2 '' PureShimura.hermitianDomain L J₀ := by
  have c1 : Continuous (primrecGtUnpair_2 (n := n)) := continuous_pi fun i => by unfold primrecGtUnpair_2; fun_prop
  have c2 : Continuous (psImpl (n := n)) := continuous_pi fun i => by unfold psImpl; fun_prop
  unfold MixedShimura.hermitianDomain PureShimura.hermitianDomain
  rw [ptsIdentity_8]
  refine Set.Subset.antisymm (fun μ m => ?_) ((isPreconnected_connectedComponentIn.image _ c1.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _)))
  obtain ⟨J, -, rfl⟩ := connectedComponentIn_subset _ _ m
  refine ⟨J, (isPreconnected_connectedComponentIn.image _ c2.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (Set.mem_image_of_mem _ h), jIdentity_9 _⟩ ?_ ⟨_, m, jIdentity_9 _⟩, rfl⟩
  rintro _ ⟨μ, m, rfl⟩
  obtain ⟨J, j, rfl⟩ := connectedComponentIn_subset _ _ m
  rwa [jIdentity_9]

theorem arithmeticMem (h : J₀ ∈ PureShimura.pts L) : primrecGtUnpair_2 J ∈ MixedShimura.hermitianDomain (degCen L) (primrecGtUnpair_2 J₀) ↔ J ∈ PureShimura.hermitianDomain L J₀ := by
  rw [isClosedIdentity h, injectiveInProof_113.mem_set_image]

theorem degCenIffDet (h : J₀ ∈ PureShimura.pts L) {a : Matrix (Fin n) (Fin n) ℝ} : MixedShimura.ArithmeticActionCondition_2 (degCen L) (primrecGtUnpair_2 J₀) a ↔
    a.det ≠ 0 ∧ MvPolynomialIsHomogeneousCondition L a ∧ a.mulVec '' PureShimura.hermitianDomain L J₀ = PureShimura.hermitianDomain L J₀ := by
  unfold MixedShimura.ArithmeticActionCondition_2
  rw [isClosedIdentity h, Set.image_image, ← injectiveInProof_113.image_injective.eq_iff (a := a.mulVec '' _), Set.image_image]
  simp only [ofRealIdentity_23]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, fun s hs => by rw [isDomainIdeal two_ne_zero hs, mulVec_zero], e.2.2⟩⟩

theorem iffDegCenCast (h : J₀ ∈ PureShimura.pts L) {γ : GL (Fin n) ℤ} :
    MixedShimura.ArithmeticActionCondition_2 (degCen L) (primrecGtUnpair_2 J₀) (γ.1.map (Int.cast : ℤ → ℝ)) ↔ PureShimura.ArithmeticActionCondition_2 L J₀ γ := by
  rw [degCenIffDet h]
  refine ⟨fun e => ⟨fun x => ?_, e.2.2⟩, fun e => ⟨(isUnit_det_of_right_inverse (idealIdentityIdentity (R := ℝ) γ).1).ne_zero, idealIdentityIdentity_3 e, e.2⟩⟩
  have a : ∀ x : Fin n → ℤ, ad L ℝ (fun i => x i) = (ad L ℤ x).map (Int.castRingHom ℝ) := fun x => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
  have b := e.2.1 fun i => x i
  rw [show γ.1.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) = fun i => ((γ.1 *ᵥ x) i : ℝ) from
    funext fun i => by simp [mulVec, dotProduct], a, a] at b
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  simp only [Matrix.map_mul]
  exact b

theorem algebraMapIdentity_18 {a a' : Matrix (Fin n) (Fin n) ℝ} (m : MvPolynomialIsHomogeneousCondition L a) (e : a * a' = 1) (h : J ∈ PureShimura.hermitianDomain L J₀) (h' : a *ᵥ J ∈ PureShimura.hermitianDomain L J₀) :
    a.mulVec '' PureShimura.hermitianDomain L J₀ ⊆ PureShimura.hermitianDomain L J₀ := by
  refine subset_of_subset_of_eq ((isPreconnected_connectedComponentIn.image _
    a.mulVecLin.continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn ⟨_, h, rfl⟩ ?_)
    (connectedComponentIn_eq h').symm
  rintro _ ⟨y, p, rfl⟩
  exact m.pts e (connectedComponentIn_subset _ _ p)

theorem trans (h : J₀ ∈ PureShimura.pts L) (j : J ∈ PureShimura.hermitianDomain L J₀) : ∃ a, MixedShimura.ArithmeticActionCondition_2 (degCen L) (primrecGtUnpair_2 J₀) a ∧ a *ᵥ J = J₀ := by
  obtain ⟨Y, -, ⟨u, m⟩, e⟩ := (PureShimura.L.lieInProof_3 _ L _ h).2.2.2.2.2.1 J j
  generalize NormedSpace.exp (ad L ℝ Y) = a at u m e
  have u' := (isUnit_iff_isUnit_det _).1 u
  have e1 := mul_nonsing_inv a u'
  have e2 := nonsing_inv_mul a u'
  have e' : a⁻¹ *ᵥ J = J₀ := by rw [e, mulVec_mulVec, e2, one_mulVec]
  have j0Impl : J₀ ∈ PureShimura.hermitianDomain L J₀ := mem_connectedComponentIn h
  refine ⟨a⁻¹, (degCenIffDet h).2 ⟨(isUnit_det_of_right_inverse e2).ne_zero, MvPolynomialIsHomogeneousCondition.fderivIdentity m e1,
    (algebraMapIdentity_18 (MvPolynomialIsHomogeneousCondition.fderivIdentity m e1) e2 j (e' ▸ j0Impl)).antisymm fun y p => ⟨a *ᵥ y, algebraMapIdentity_18 m e1 j0Impl (e ▸ j) ⟨y, p, rfl⟩, ?_⟩⟩, e'⟩
  rw [mulVec_mulVec, e2, one_mulVec]

variable (L J₀) in
def submonoidAbsoluteValue {d : ℕ} (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ PureShimura.hermitianDomain L J₀ ∧ (ad L ℝ J).map ofReal * of B = I • of B ∧ (of B).rank = d

theorem frames (h : J₀ ∈ PureShimura.pts L) {d : ℕ} (hd : d = PureShimura.complexDimension L J₀) (j : J ∈ PureShimura.hermitianDomain L J₀) : ∃ B : Fin n → Fin d → ℂ, submonoidAbsoluteValue L J₀ J B ∧
    ∀ F : Fin n → Fin d → ℂ, submonoidAbsoluteValue L J₀ J F → ((of F)ᴴ * isKillingDistinct L ℂ * of F).det ≠ 0 ∧
      ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of F = of B * u := by
  subst hd
  obtain ⟨B₀, T, d, c, -, -, -, f⟩ := PureShimura.mvPolynomialInProof_2.existsIdealSpan PureShimura.L.lieInProof_3 PureShimura.L.lieInProof_6 ⟨n, L, J₀, h⟩
  obtain ⟨f1, -, -, -, -, f2⟩ := f J j
  exact ⟨_, f1, fun F p => ⟨SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT p, (f2 F p).2.imp fun u q => ⟨q.1, q.2.1⟩⟩⟩

theorem ofRealIdentity_26 (J : Fin n → ℝ) : ad L ℂ (primrecGtUnpair_2 J) = -I • (ad L ℝ J).map ofReal := by rw [inlIdentity_26, matrixMapSmulEq, comapIdentityEqOfRealHom]

theorem mulEqDiagonal_2 {d : Type} (A : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) d ℂ) : (-I • A) * F = F ↔ A * F = I • F := by
  rw [Matrix.smul_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul]; simp⟩
  conv_rhs => rw [← e, smul_smul]
  simp

theorem addEqSub (h : J₀ ∈ PureShimura.pts L) : MixedShimura.complexDimension (degCen L) (primrecGtUnpair_2 J₀) = PureShimura.complexDimension L J₀ := by
  have k := (detNeZero (R := ℂ) h).isUnit
  obtain ⟨B, b, -⟩ := frames h rfl (mem_connectedComponentIn h)
  have e : (ad L ℂ (primrecGtUnpair_2 J₀) + 1).rank = (1 - ad L ℂ (primrecGtUnpair_2 J₀)).rank := by
    rw [← rank_transpose, ← rank_mul_eq_left_of_isUnit_det _ _ k, ← rank_mul_eq_right_of_isUnit_det _ (1 - _) k,
      transpose_add, transpose_one, add_mul, mulIdentity_13, mul_sub, mul_one, one_mul, neg_add_eq_sub]
  have r := (1 - ad L ℂ (primrecGtUnpair_2 J₀)).mulVecLin.finrank_range_add_finrank_ker
  have s : (1 - ad L ℂ (primrecGtUnpair_2 J₀)).mulVecLin.ker = (of B).mulVecLin.range := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hx' : ad L ℂ (primrecGtUnpair_2 J₀) * replicateCol Unit x = replicateCol Unit x := by
        rw [← replicateCol_mulVec]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
        rw [← hx]
      rw [ofRealIdentity_26, mulEqDiagonal_2] at hx'
      have := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.mulEqInter (D := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.matrixInProof_8 (ad L ℝ J₀)) hx'
      rw [SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.addSubgroupPos (B := B) b, ← replicateCol_mulVec, ← mulVec_mulVec] at this
      exact ⟨_, replicateCol_injective this⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, ofRealIdentity_26, (mulEqDiagonal_2 _ _).2 b.2.1,
        Matrix.one_mul, sub_self, zero_mulVec]
  rw [s, show Module.finrank ℂ (of B).mulVecLin.range = _ from b.2.2, Module.finrank_fin_fun] at r
  show n - (ad L ℂ (primrecGtUnpair_2 J₀) + 1).rank = _
  rw [e]
  change (1 - ad L ℂ (primrecGtUnpair_2 J₀)).rank + _ = n at r
  omega

theorem matrixIffMvPolynomial (h : J₀ ∈ PureShimura.pts L) (F : FrameMatrix (degCen L) (primrecGtUnpair_2 J₀)) :
    MixedShimura.IsFrame (degCen L) (primrecGtUnpair_2 J₀) (primrecGtUnpair_2 J) (isKillingDistinct L ℂ * of F :) ↔ submonoidAbsoluteValue L J₀ J F := by
  have k := (detNeZero (R := ℂ) h).isUnit
  refine and_congr (arithmeticMem h) (and_congr ?_ ?_)
  · show (ad L ℂ (primrecGtUnpair_2 J))ᵀ * (isKillingDistinct L ℂ * of F) = -(isKillingDistinct L ℂ * of F) ↔ _
    rw [← Matrix.mul_assoc, mulIdentity_13, Matrix.neg_mul, neg_inj, Matrix.mul_assoc, ← mulEqDiagonal_2, ← ofRealIdentity_26]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [← nonsing_inv_mul_cancel_left _ (ad L ℂ (primrecGtUnpair_2 J) * of F) k, e, nonsing_inv_mul_cancel_left _ _ k]
  · show (isKillingDistinct L ℂ * of F).rank = _ ↔ _
    rw [rank_mul_eq_right_of_isUnit_det _ _ k]

theorem existsFrame (h : J₀ ∈ PureShimura.pts L) {μ : Fin n → ℂ} {B : FrameMatrix (degCen L) (primrecGtUnpair_2 J₀)} (f : MixedShimura.IsFrame (degCen L) (primrecGtUnpair_2 J₀) μ B) :
    ∃ (J : Fin n → ℝ) (F : FrameMatrix (degCen L) (primrecGtUnpair_2 J₀)), submonoidAbsoluteValue L J₀ J F ∧ μ = primrecGtUnpair_2 J ∧ B = (isKillingDistinct L ℂ * of F :) := by
  obtain ⟨J, -, rfl⟩ := (isClosedIdentity h).le f.1
  have e : B = (isKillingDistinct L ℂ * ((isKillingDistinct L ℂ)⁻¹ * of B) :) := (mul_nonsing_inv_cancel_left _ (of B) (detNeZero (R := ℂ) h).isUnit).symm
  refine ⟨J, ((isKillingDistinct L ℂ)⁻¹ * of B :), (matrixIffMvPolynomial h _).1 ?_, rfl, e⟩
  rw [e] at f
  exact f

theorem ofRealIdentity_11 (h : J₀ ∈ PureShimura.pts L) {a : Matrix (Fin n) (Fin n) ℝ} (m : MixedShimura.ArithmeticActionCondition_2 (degCen L) (primrecGtUnpair_2 J₀) a) {d : ℕ}
    {F : Fin n → Fin d → ℂ} (f : submonoidAbsoluteValue L J₀ J F) : ∃ (J' : Fin n → ℝ) (F' : Fin n → Fin d → ℂ), submonoidAbsoluteValue L J₀ J' F' ∧ a *ᵥ J' = J ∧
      of F = a.map ofReal * of F' ∧ (a.map ofReal)ᵀ * (isKillingDistinct L ℂ * of F) = isKillingDistinct L ℂ * of F' ∧
      (of F)ᴴ * isKillingDistinct L ℂ * of F = (of F')ᴴ * isKillingDistinct L ℂ * of F' := by
  obtain ⟨u, m, s⟩ := (degCenIffDet h).1 m
  obtain ⟨J', j, rfl⟩ := s.ge f.1
  have e := mul_nonsing_inv a u.isUnit
  have mm : ∀ x y : Matrix (Fin n) (Fin n) ℝ, (x * y).map ofReal = x.map ofReal * y.map ofReal := fun x y =>
    Matrix.map_mul (f := ofRealHom)
  have e1 : a.map ofReal * a⁻¹.map ofReal = 1 := by rw [← mm, e, Matrix.map_one _ ofReal_zero ofReal_one]
  have e2 := mul_eq_one_comm.1 e1
  have k : (a.map ofReal)ᵀ * isKillingDistinct L ℂ * a.map ofReal = isKillingDistinct L ℂ := by rw [ofRealIdentity_10, ← transpose_map, ← mm, ← mm, m.isKillingDistinct e]
  obtain ⟨F', hF⟩ : ∃ F' : Fin n → Fin d → ℂ, of F = a.map ofReal * of F' :=
    ⟨(a⁻¹.map ofReal * of F :), show _ = a.map ofReal * (a⁻¹.map ofReal * of F) by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]⟩
  obtain ⟨-, f2, f3Impl⟩ := f
  rw [hF] at f2 f3Impl
  refine ⟨J', F', ⟨j, ?_, ?_⟩, rfl, hF, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mm, ← m J', mm, Matrix.mul_assoc, ← Matrix.mul_smul] at f2
    rw [← Matrix.one_mul (_ * of F'), ← e2, Matrix.mul_assoc, f2, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  · rwa [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse e1)] at f3Impl
  · rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k]
  · conv_rhs => rw [← k]
    rw [hF, conjTranspose_mul, show (a.map ofReal)ᴴ = (a.map ofReal)ᵀ from Matrix.ext fun i j => by simp]
    simp only [Matrix.mul_assoc]
end MixedShimura.C
