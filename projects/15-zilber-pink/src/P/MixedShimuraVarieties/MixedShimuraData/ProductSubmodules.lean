import P.MixedShimuraVarieties.MixedShimuraData.PosDefCondition
import P.MixedShimuraVarieties.MixedShimuraData.ReLmImLm

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.SiegelModel
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set
open SiegelModularVarieties (matrixSymplecticGroup SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl Pt)
open OptimalSubvarieties (analyticAtIdentity bkImpl mulMembership coeffMembership matrixInProof_12 detEqUniv rankLeMinpoly morGt ssImpl SubringSubalgebraCondition CharZeroSymplecticGroupCondition MorGtIsSymmCondition DetMatrixCondition subringInProof_9 subalgebraInProof_3)
open NormedSpace (exp)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {τ τ₀ : Pt g} {x y y₀ v t : MatrixMvPolynomialCondition n ℝ} {s μ μ₀ : MatrixMvPolynomialCondition n ℂ}
  {T T₀ : Pt (g + r)} {γ γ' : matrixSymplecticGroup g ℝ} {p p' : matrixSymplecticGroup (g + r) ℝ} {a a' : FlipCondition n ℝ} {b : subringInProof_9 g r ℝ} {c : subalgebraInProof_3 r ℝ}

theorem mulIdentity_875 (l : coefficientNormImpl) (h : τ ∈ pNeEval g) (m : γ ∈ symplecticGroup (Fin g) ℝ) (e : γ * γ' = 1) : ∃ τ' ∈ pNeEval g, ofRealIdentity τ' = γ * ofRealIdentity τ * γ' := by
  obtain ⟨x2Impl, -, normEqCastGt, -⟩ := (l g).1 τ h
  have e' := mul_eq_one_comm.1 e
  have q := SymplecticGroup.mem_iff'.1 m
  have etaleLam := congrArg transpose e
  rw [transpose_mul, transpose_one] at etaleLam
  refine xIdentity_62 (by linear_combination (norm := noncomm_ring) γ * ofRealIdentity τ * e' * ofRealIdentity τ * γ' + γ * x2Impl * γ' - e) ?_
  convert normEqCastGt.conjTranspose_mul_mul_same (B := γ') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e')) using 1
  rw [conjTranspose_eq_transpose_of_trivial, SiegelModularVarieties.matrixInProof_17]
  linear_combination (norm := noncomm_ring) etaleLam * J (Fin g) ℝ * γ * ofRealIdentity τ * γ' - γ'ᵀ * q * ofRealIdentity τ * γ'
open scoped Matrix.Norms.Operator in
theorem mulEqExp_4 {L : LieLattice n} (π : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ) (h : ∀ x y, π (ad L ℝ x *ᵥ y) = π x * π y - π y * π x) {Y : MatrixMvPolynomialCondition n ℝ}
    (s : SubringIsHomogeneousOneData (π Y)) (y : MatrixMvPolynomialCondition n ℝ) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ π (exp (ad L ℝ Y) *ᵥ y) = γ * π y * γ' := by
  have i : exp (-π Y) * exp (π Y) = 1 := expEqOne_5 ℝ (π Y)
  have i' := mul_eq_one_comm.1 i
  have : exp (-π Y) * π (exp ((1 : ℝ) • ad L ℝ Y) *ᵥ y) * exp (π Y) = π (exp ((0 : ℝ) • ad L ℝ Y) *ᵥ y) :=
    expIdentity_11 (𝕂 := ℝ) (π Y) (φ := fun t => π (exp (t • ad L ℝ Y) *ᵥ y)) fun t =>
    ((LinearMap.toContinuousLinearMap (π ∘ₗ (mulVecBilin ℝ ℝ).flip y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (ad L ℝ Y) t)).congr_deriv ((congrArg π (mulVec_mulVec y (ad L ℝ Y) (exp (t • ad L ℝ Y))).symm).trans (h Y _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  refine ⟨exp (π Y), SymplecticGroup.mem_iff'.2 ?_, _, i', by rw [← this, ← mul_assoc, ← mul_assoc, i', one_mul, mul_assoc, i', mul_one]⟩
  have c : SemiconjBy (J (Fin g) ℝ) (-π Y) (π Y)ᵀ := (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left s).symm
  have c' : J (Fin g) ℝ * exp (-π Y) = (exp (π Y))ᵀ * J (Fin g) ℝ := c.exp_right.eq.trans (congrArg (· * _) (Matrix.exp_transpose _))
  rw [← c', mul_assoc, i, mul_one]
theorem isPreconnectedInProof_8 : IsPreconnected (pNeEval g) := Convex.isPreconnected (convex_iff_forall_pos.2 fun A a B b s t hs ht _ =>
  ⟨(a.1.smul s).add (b.1.smul t), by convert (a.2.smul hs).add (b.2.smul ht) using 1; ext; simp⟩)
variable (ρ) in
def productSubmodules : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ where
  toFun x := coeffMembership (finrankLeMinpoly ρ ℝ x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem comapIdentityEqOfRealHom_3 (x : MatrixMvPolynomialCondition n ℝ) : finrankLeMinpoly ρ ℂ (comapIdentity x) = (finrankLeMinpoly ρ ℝ x).map ofRealHom := (finrankIdentity_11 ofRealHom x).symm
theorem imLmIdentity_2 (x : MatrixMvPolynomialCondition n ℂ) : finrankLeMinpoly ρ ℝ (imLm ∘ x) = (finrankLeMinpoly ρ ℂ x).map im := by ext; simp [submoduleIdentity_23, mvPolynomialInProof_5, Matrix.sum_apply]
theorem AdImpl.mul (h : AdImpl ρ ℝ p a) (h' : AdImpl ρ ℝ p' a') : AdImpl ρ ℝ (p * p') (a * a') :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2.1, h.2.1], fun x => by
    rw [← mulVec_mulVec, ← mul_assoc, h.2.2, mul_assoc, h'.2.2, mul_assoc]⟩
theorem AdImpl.mvPolynomialIdentity (h : AdImpl ρ ℝ p a) : IsUnit p := (isUnit_iff_isUnit_det p).2 (SymplecticGroup.symplectic_det h.1)
def LstSubgroupCondition (D : Datum n) (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ) (T : Pt (g + r)) (μ : MatrixMvPolynomialCondition n ℂ) : Prop := ∃ y v s, PosDefCondition ρ (rankLeMinpoly T) y ∧
  finrankLeMinpoly ρ ℝ v = analyticAtIdentity 0 0 (morGt T) 0 ∧ finrankLeMinpoly ρ ℂ s = analyticAtIdentity 0 0 0 (ssImpl T) ∧ μ = matrixMvPolynomial_3 D y v s
namespace PbImpl
variable (P : PbImpl 𝔲 D ρ) (M : SubringSubalgebraCondition) (l : coefficientNormImpl)
include P
theorem toPIdentity (h : AdImpl ρ ℝ p a) (h' : AdImpl ρ ℝ p a') : a = a' :=
  aEqB_2 fun x => P.injectiveInProof_85 (h.mvPolynomialIdentity.mul_left_injective ((h.2.2 x).trans (h'.2.2 x).symm))
theorem mvPolynomialIsHomogeneous_2 (h : AdImpl ρ ℝ p a) : MvPolynomialIsHomogeneousCondition D.L a := fun x => aEqB_2 fun y => P.injectiveInProof_85 (h.mvPolynomialIdentity.mul_left_injective (by
  simp only [← mulVec_mulVec, P.mulIdentity_480, sub_mul, mul_assoc, h.2.2, mul_sub]
  simp only [← mul_assoc, h.2.2]))
include M
theorem productSubmodulesIdentity_6 (x y : MatrixMvPolynomialCondition n ℝ) : productSubmodules ρ (ad D.L ℝ x *ᵥ y) = productSubmodules ρ x * productSubmodules ρ y - productSubmodules ρ y * productSubmodules ρ x := by
  obtain ⟨_, _, _, _, -, -, e⟩ := P.ex M x
  obtain ⟨_, _, _, _, -, -, e'⟩ := P.ex M y
  simp only [productSubmodules, LinearMap.coe_mk, AddHom.coe_mk, P.addIdentity_301 M e e', e, e', coeffMembershipEqA M]
theorem isSymmOneUnivIdentity (h : SubRelCondition D y) (q : τ ∈ pNeEval g) (e : productSubmodules ρ y = (2 : ℝ)⁻¹ • ofRealIdentity τ) : PosDefCondition ρ τ y := by
  obtain ⟨c, a, u⟩ := (P.g0Impl M).1 h.1
  obtain ⟨z, w⟩ := P.gEqInl M (0 : ℝ) spanIdentity_13 0 isSymm_one
  have := P.addIdentity_301 M u w
  rw [h.2.2.2 z ((P.univIdentity_2 M).2 ⟨_, w⟩), map_zero, ← subringEqZero M, bIdentity_2 M] at this
  exact ⟨q, u.trans ((bIdentity_2 M).2 ⟨or_iff_not_imp_left.2 fun tendstoGtAtTop => by
    simpa [bkImpl] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero tendstoGtAtTop⟩) ⟨0, Nat.pos_of_ne_zero tendstoGtAtTop⟩,
      (coeffMembershipEqA M).symm.trans ((congrArg coeffMembership u).symm.trans e), rfl, rfl⟩)⟩
theorem imLmIdentity {S : Pt r} (e : finrankLeMinpoly ρ ℂ s = analyticAtIdentity 0 0 0 S) : finrankLeMinpoly ρ ℝ (imLm ∘ s) = analyticAtIdentity 0 0 0 (S.map im) := by
  obtain ⟨S', q⟩ := (P.univIdentity_2 M).1 (matrixIdentityMatrixMem imLm ((P.univIdentity_2 M).2 ⟨_, e⟩))
  rw [q, show S' = S.map im from Matrix.ext fun i j => by rw [← inrIdentity_20 (c := 0) (a := (0 : matrixSymplecticGroup g ℝ)) (v := 0) (S := S'), ← q, imLmIdentity_2, e, map_apply, inrIdentity_20, map_apply]]
include l
theorem existsTransposeSmulSmulMulAssoc (h : τ ∈ pNeEval g) : ∃ y, PosDefCondition ρ τ y := (P.gEqInl M 0 (by
  rw [SubringIsHomogeneousOneData, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ((l g).1 τ h).2.1, smul_zero]) 0 isSymm_zero).imp fun _ e => ⟨h, e⟩
theorem conj (h₀ : PosDefCondition ρ τ₀ y₀) (m : y ∈ affineHeightIdeal D y₀) :
    ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ productSubmodules ρ y = (2 : ℝ)⁻¹ • (γ * ofRealIdentity τ₀ * γ') := by
  obtain ⟨Y, -, -, rfl⟩ := expIdentity_127 (P.appIdentity_4 M l h₀) m
  obtain ⟨_, _, _, _, s, -, e⟩ := P.ex M Y
  obtain ⟨γ, u, γ', v, w⟩ := mulEqExp_4 (productSubmodules ρ) (P.productSubmodulesIdentity_6 M) (Y := Y) (((congrArg coeffMembership e).trans (coeffMembershipEqA M)).symm ▸ s :) y₀
  exact ⟨γ, u, γ', v, by rw [w, show productSubmodules ρ y₀ = _ from (congrArg coeffMembership h₀.2).trans (coeffMembershipEqA M), mul_smul_comm, smul_mul_assoc]⟩
theorem renameEqCoeff (h₀ : PosDefCondition ρ τ₀ y₀) : y ∈ affineHeightIdeal D y₀ ↔ ∃ τ, PosDefCondition ρ τ y := by
  refine ⟨fun m => ?_, fun ⟨τ, h⟩ => ?_⟩
  · obtain ⟨γ, u, γ', v, w⟩ := P.conj M l h₀ m
    obtain ⟨τ, q, e⟩ := mulIdentity_875 l h₀.1 u v
    exact ⟨τ, P.isSymmOneUnivIdentity M (affineHeightIdeal.appIdentity_4 m) q (e ▸ w)⟩
  obtain ⟨Λ, k⟩ := (finrankLeMinpoly ρ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.injectiveInProof_85)
  let E : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup (g + r) ℝ := ⟨⟨fun a => analyticAtIdentity 0 a 0 0, fun _ _ => by simp [addIdentity_33 M]⟩, fun _ _ => by simp [mulIdentity_42 M]⟩
  have f : ∀ {τ y}, PosDefCondition ρ τ y → (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • ofRealIdentity τ) = y := fun h => (congrArg Λ h.2.symm).trans (LinearMap.congr_fun k _)
  refine (isPreconnectedInProof_8.image (fun τ => (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • ofRealIdentity τ)) ((Λ ∘ₗ E).continuous_of_finiteDimensional.comp_continuousOn
    ((l g).2.2.1.const_smul (2 : ℝ)⁻¹))).subset_connectedComponentIn ⟨τ₀, h₀.1, f h₀⟩ ?_ ⟨τ, h.1, f h⟩
  rintro _ ⟨τ, q, rfl⟩
  obtain ⟨y, h⟩ := P.existsTransposeSmulSmulMulAssoc M l q
  exact (congrArg (SubRelCondition D) (f h)).mpr (P.appIdentity_4 M l h)
variable (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition)
include NumberFieldValuationCondition
theorem centerInvariant (q : T ∈ detEqUniv g r) (h : LstSubgroupCondition D ρ T μ) : ComplexStructureMatchesParam ρ T μ := by
  obtain ⟨y, v, s, h, ev, mvPolynomialSubring, rfl⟩ := h
  have argInProof : finrankLeMinpoly ρ ℂ (comapIdentity y) = analyticAtIdentity 0 ((2 : ℂ)⁻¹ • matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) 0 0 := by
    rw [comapIdentityEqOfRealHom_3, h.2, mulIdentitySurjectiveEq, bIdentity_2 M]; exact ⟨by simp, by ext; simp [matrixInProof_12], by simp, by simp⟩
  have euImpl : finrankLeMinpoly ρ ℂ (comapIdentity v) = analyticAtIdentity 0 0 (matrixInProof_12 (morGt T)) 0 := by rw [comapIdentityEqOfRealHom_3, ev, mulIdentitySurjectiveEq, bIdentity_2 M]; exact ⟨by simp, by simp, rfl, by simp⟩
  have b1Impl := P.addIdentity_301 M argInProof euImpl
  refine ⟨q, ?_⟩
  rw [(NumberFieldValuationCondition g r T q).2.2.1, comapIdentityIdentity_26 (P.appIdentity_4 M l h) ((P.cartanMatrixIdentity M).2 ⟨_, ev⟩) ((P.univIdentity_2 M).2 ⟨_, mvPolynomialSubring⟩), m₀, sub_eq_add_neg (_ • comapIdentity y),
    show matrixInProof_12 (bkImpl _ _) = bkImpl (matrixInProof_12 _) (matrixInProof_12 _) from matrixMapSubEq ofRealHom _ _, matrixIdentity_25]
  simp only [map_add, map_neg, map_smul, P.addIdentity_301 M euImpl b1Impl, b1Impl, argInProof, euImpl, mvPolynomialSubring, P.castHomEqIffEq M, mulIdentity_42 M, mulIdentityInjectiveEq M, addIdentity_33 M, bIdentity_2 M]
  simp only [bkImpl, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, smul_zero,
    zero_smul, sub_zero, add_zero, zero_add, neg_zero, mul_zero, sub_self]
  refine ⟨.inr (by ring), ?_, ?_, ?_⟩ <;> match_scalars <;> ring_nf <;> norm_num [I_sq]
include M3Impl
theorem co (h : ComplexStructureMatchesParam ρ T μ) : LstSubgroupCondition D ρ T μ := by
  obtain ⟨y, a⟩ := P.existsTransposeSmulSmulMulAssoc M l h.1.2
  obtain ⟨v, b⟩ := P.gEqInl M (0 : ℝ) spanIdentity_13 (morGt T) isSymm_zero
  obtain ⟨s, c⟩ := P.gEqInl M (0 : ℂ) spanIdentity_13 0 ((M3Impl g r).1 T h.1).2.1
  exact ⟨y, v, s, a, b, c, P.injectiveInProof_85 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (h.2.symm.trans (P.centerInvariant M l NumberFieldValuationCondition h.1 ⟨y, v, s, a, b, c, rfl⟩).2))⟩
theorem pts (h₀ : ComplexStructureMatchesParam ρ T₀ μ₀) : μ₀ ∈ pts D ∧ ∀ μ, μ ∈ hermitianDomain D μ₀ ↔ ∃ T, ComplexStructureMatchesParam ρ T μ := by
  obtain ⟨y₀, v₀, s₀, h, hvImpl, hs, rfl⟩ := P.co M l M3Impl NumberFieldValuationCondition h₀
  have u := (P.cartanMatrixIdentity M).2 ⟨_, hvImpl⟩
  have w := (P.univIdentity_2 M).2 ⟨_, hs⟩
  refine ⟨⟨_, _, _, P.appIdentity_4 M l h, u, w, rfl⟩, fun μ => (normLeExp (P.appIdentity_4 M l h) u w).trans ⟨?_, fun ⟨T, q⟩ => ?_⟩⟩
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    obtain ⟨τ, a⟩ := (P.renameEqCoeff M l h).1 a
    obtain ⟨V, b⟩ := (P.cartanMatrixIdentity M).1 b
    obtain ⟨S, c⟩ := (P.univIdentity_2 M).1 c
    obtain ⟨q, e1, e2, e3Impl, -⟩ := (M3Impl g r).2.1 τ a.1 V S (P.aevalIdentity_2 M c).2
    exact ⟨_, P.centerInvariant M l NumberFieldValuationCondition q ⟨y, v, s, by rwa [e1], by rwa [e2], by rwa [e3Impl], rfl⟩⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := P.co M l M3Impl NumberFieldValuationCondition q
    exact ⟨y, (P.renameEqCoeff M l h).2 ⟨_, a⟩, v, (P.cartanMatrixIdentity M).2 ⟨_, b⟩, s, (P.univIdentity_2 M).2 ⟨_, c⟩, rfl⟩
end PbImpl
theorem pts (A : SubmoduleFrameSubalgebraEmbGraphData) : FamIsAlgClosedCondition := fun _ _ _ _ _ _ _ _ P h => P.pts A.l.extInProof_7 A.G.f.coefficientNormInProof_4 A.l.extInProof_8 A.l.extInProof_9 h
end MixedShimura.SiegelModel
