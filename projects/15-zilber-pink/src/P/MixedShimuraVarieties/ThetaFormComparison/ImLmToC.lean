import P.MixedShimuraVarieties.MixedShimuraData.CastAddToLinToMatrix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarietiesImpl
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open SiegelModularVarieties (idealMvPowerSeries_2 SubringIsHomogeneousOneData matrixSymplecticGroup ofRealIdentity derivationInProof submoduleAddSubmonoid)
open OptimalSubvarieties (analyticAtIdentity bkImpl detEqFromCols mulMembership e3Impl subringInProof_9 subalgebraInProof_3 rankLeMinpoly matrixInProof_12 baseVarInProof mapMatrixIdentity_2)
variable {n g r : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)

theorem mvPolynomialEqCast {R : Type} [Field R] [CharZero R] (γ : memPts n) : mvPolynomialInProof_5 R (algebraMapIffMul γ) = γ.1.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem invEqRightInvMemPtsEq (γ : memPts n) : algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 ∧ algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 := idealIdentityIdentity γ
theorem logBoundIdentity {G : ℕ} (β β' : submoduleAddSubmonoid G) : derivationInProof (β * β').1 = derivationInProof β.1 * derivationInProof β'.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem oneIdentity_18 {G : ℕ} : derivationInProof (1 : submoduleAddSubmonoid G).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem logBoundEqOne {G : ℕ} (β : submoduleAddSubmonoid G) : derivationInProof β.1 * derivationInProof β⁻¹.1 = 1 ∧ derivationInProof β⁻¹.1 * derivationInProof β.1 = 1 := by
  rw [← logBoundIdentity, ← logBoundIdentity, mul_inv_cancel, inv_mul_cancel, oneIdentity_18, and_self]
theorem hmqImpl {L : LieLattice n} {G : FlipCondition n ℚ} : MvPolynomialIsHomogeneousCondition L G ↔ MvPolynomialIsHomogeneousCondition L (mvPolynomialInProof_5 ℝ G) :=
  ⟨fun h x => mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, S.matrixIdentityMapNegEq, S.matrixIdentityMapNegEq, castHomIdentity_2, h], fun h x => aEqB_29 (R := ℝ) (by
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, show mvPolynomialInProof_5 ℝ (ad L ℚ x) = _ from algebraMapIdentity_2 (Rat.castHom ℝ) x, show mvPolynomialInProof_5 ℝ (ad L ℚ _) = _ from algebraMapIdentity_2 (Rat.castHom ℝ) _, h,
      show (Rat.castHom ℝ ∘ x) = ofRealIdentity_3 ℝ x from rfl, mvPolynomialIdentity_34]; rfl)⟩
theorem charZeroSubEqZero {E : Dt} {δ : memPts E.n} (h : PureShimura.ArithmeticActionCondition_2 E.L E.y₀ δ) : MvPolynomialIsHomogeneousCondition E.L (algebraMapIffMul δ) := idealIdentityIdentity_3 h
theorem charZeroSubEqZeroMem {R : Type} [Field R] [CharZero R] {s : MatrixMvPolynomialCondition n R} (h : s ∈ G D R 2) (φ : R →ₗ[ℚ] ℚ) : φ ∘ s ∈ G D ℚ 2 := by
  rw [← (mulEqE h).2.2, ← mvPolynomialEqBinaryPolynomial, castHomIdentity_2]; exact prodEqMul _
theorem xEqY_38 {R a : Type} [Field R] [CharZero R] {x y : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y :=
  sub_eq_zero.1 (xEqZero_5 fun φ => funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem castRingHomIdentity_3 {x : B.P r} : (μ ∈ hermitianDomain D μ₀ ∧ x = e.σ μ) ↔
    x ∈ B.X r ∧ comapIdentity x.2 = mvPolynomialInProof_5 ℂ e.α *ᵥ (I • μ) ∧ OptimalSubvarieties.grImpl x.1 = ex ℂ e.ρ ((2 * I) • μ) := by
  rw [e.pt, mulVec_smul, map_smul]; rfl
theorem vMembership_4 (m : μ ∈ hermitianDomain D μ₀) : e.σ μ ∈ B.X r ∧ comapIdentity (e.σ μ).2 = mvPolynomialInProof_5 ℂ e.α *ᵥ (I • μ) ∧ OptimalSubvarieties.grImpl (e.σ μ).1 = ex ℂ e.ρ ((2 * I) • μ) :=
  (castRingHomIdentity_3 e).1 ⟨m, rfl⟩
theorem vMembershipMulVecSmulEq (m : μ ∈ hermitianDomain D μ₀) (m' : μ' ∈ hermitianDomain D μ₀) (h : e.σ μ = e.σ μ') : μ = μ' := by
  obtain ⟨-, p, q⟩ := vMembership_4 e m
  obtain ⟨-, p', q'⟩ := vMembership_4 e m'
  rw [h, p', mulVec_smul, mulVec_smul] at p
  rw [h, q', map_smul, map_smul] at q
  refine xEqY_38 fun φ => inj e ?_ ?_
  · rw [← piEqSumUnivMapSumEq, ← piEqSumUnivMapSumEq, smul_right_injective _ (by simp) q]
  · rw [← castHomIdentity_2, ← castHomIdentity_2, smul_right_injective _ I_ne_zero p]
theorem integralBoundEqSubmodule : OptimalSubvarieties.integralBound (OptimalSubvarieties.detNeAlgebraMap g 𝔲) = (OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ))).map (ex ℂ e.ρ) := by
  rw [OptimalSubvarieties.submoduleInProof_88, Submodule.map_span, Set.image_image, OptimalSubvarieties.integralBound, show (OptimalSubvarieties.detNeAlgebraMap g 𝔲 : Set _) = e.ρ '' D.u from
    Set.ext fun A => (e.subIsSymm.2 A).trans (by simp [eq_comm]), Set.image_image]
  refine congrArg _ (Set.image_congr fun x _ => mEqN fun φ => ?_)
  rw [piEqSumUnivMapSumEq, ← one_smul ℂ (OptimalSubvarieties.toC _), show OptimalSubvarieties.toC (e.ρ x) = mvPolynomialInProof_5 ℂ _ from rfl, mvPolynomialIdentity_39, ← map_smul]
  exact congrArg _ (funext fun i => by simpa [mul_comm] using (φ.map_smul (x i) 1).symm)
theorem existsAevalIff {s} (h : s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact generalLinearGroupMembership (Rat.castHom ℂ) (D.low m)) h
theorem arrIdentity {s} (h : s ∈ G D ℂ 2) : mvPolynomialInProof_5 ℂ e.α *ᵥ s = 0 := xEqZero_5 fun φ => by rw [castHomIdentity_2, valueEqZero_280 e (charZeroSubEqZeroMem h φ)]
def mvPolynomialInProof_22 (μ : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℝ := fun i => (2 * I * μ i).re
theorem iioInProof (m : μ ∈ hermitianDomain D μ₀) : mvPolynomialInProof_5 ℝ e.α *ᵥ mvPolynomialInProof_22 μ = (2 : ℝ) • (e.σ μ).2 := xEqY_38 fun φ => by
  have := castHomIdentity_2 (φ ∘ₗ reLm.restrictScalars ℚ) e.α ((2 * I) • μ)
  rw [castHomIdentity_2]
  refine this.symm.trans ?_
  rw [mul_smul, mulVec_smul, ← (vMembership_4 e m).2.1]
  exact funext fun i => by simp [comapIdentity]

def ValuationSubmonoidCondition (β : matrixSymplecticGroup (g + r) ℚ) (δ : FlipCondition B.D.n ℚ) (γ : FlipCondition n ℚ) : Prop := e.α * γ = δ * e.α ∧ ∀ x, e.ρ (γ *ᵥ x) * β = β * e.ρ x
theorem pMembership : ValuationSubmonoidCondition e 1 1 1 := ⟨by simp, by simp⟩
section
variable {e} {β β' : matrixSymplecticGroup (g + r) ℚ} {δ δ' : FlipCondition B.D.n ℚ} {γ γ' : FlipCondition n ℚ}
theorem ValuationSubmonoidCondition.ackMembership (h : ValuationSubmonoidCondition e 1 1 γ) : γ = 1 := aEqB_2 fun v => inj e (by simpa using h.2 v) (by rw [mulVec_mulVec, h.1]; simp)
variable (h : ValuationSubmonoidCondition e β δ γ)
include h
theorem ValuationSubmonoidCondition.coeffGt (x : MatrixMvPolynomialCondition n ℚ) : e.α *ᵥ γ *ᵥ x = δ *ᵥ e.α *ᵥ x := by rw [mulVec_mulVec, h.1, mulVec_mulVec]
theorem ValuationSubmonoidCondition.mul (h' : ValuationSubmonoidCondition e β' δ' γ') : ValuationSubmonoidCondition e (β * β') (δ * δ') (γ * γ') :=
  ⟨by rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc],
    fun x => by rw [← mulVec_mulVec, ← mul_assoc, h.2, mul_assoc, h'.2, mul_assoc]⟩
theorem ValuationSubmonoidCondition.fderivIdentity (i : β' * β = 1) (j : δ' * δ = 1) (k : γ * γ' = 1) : ValuationSubmonoidCondition e β' δ' γ' := by
  refine ⟨by rw [← Matrix.one_mul e.α, ← j, Matrix.mul_assoc δ', ← h.1, Matrix.mul_assoc, Matrix.mul_assoc, k, h.1, ← Matrix.mul_assoc δ' δ, j]; simp,
    fun x => ?_⟩
  have := h.2 (γ' *ᵥ x)
  rw [mulVec_mulVec, k, one_mulVec] at this
  rw [← one_mul (_ * β'), ← i, mul_assoc, ← mul_assoc β, ← this, mul_assoc, mul_eq_one_comm.1 i, mul_one]
theorem ValuationSubmonoidCondition.ext (i : β * β' = 1) {x y} (p : e.ρ y * β = β * e.ρ x) (q : e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : γ *ᵥ x = y :=
  inj e (by rw [← mul_one (e.ρ _), ← i, ← mul_assoc, h.2, ← p, mul_assoc, i, mul_one]) (by rw [h.coeffGt, q])
theorem ValuationSubmonoidCondition.mvPolynomialIsHomogeneous_2 (i : β * β' = 1) (j : MvPolynomialIsHomogeneousCondition B.D.L δ) : MvPolynomialIsHomogeneousCondition D.L γ := fun x => aEqB_2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.ext i ?_ (by rw [mvPolynomialIdentity_56, mvPolynomialIdentity_56, h.coeffGt, h.coeffGt, j.colIdentity])
  simp only [(e.colIdentity _).2.2, sub_mul, mul_sub, mul_assoc, h.2]
  simp only [← mul_assoc, h.2]
end
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem cjImpl {γ₀ : matrixSymplecticGroup g ℚ} (s : γ₀ ∈ symplecticGroup (Fin g) ℚ) (b : subringInProof_9 g r ℚ) (c t) {A} (v S) (h : SubringIsHomogeneousOneData A) :
    mulMembership γ₀ b c * analyticAtIdentity t A v S = analyticAtIdentity t (γ₀ * A * γ₀⁻¹) (γ₀ * v - γ₀ * A * γ₀⁻¹ * b + t • b)
      (S + bkImpl b (γ₀ * v) - (2 : ℚ)⁻¹ • bkImpl b (γ₀ * A * γ₀⁻¹ * b) + (2 * t) • c) * mulMembership γ₀ b c :=
  (((a.l.extInProof_10 g r).1 ℚ).2.2 γ₀ s b c).2.2 t A v S h
section
variable {e} {β : submoduleAddSubmonoid (g + r)} {δ : memPts B.D.n} (p : baseVarInProof β) (q : PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ)
include p
theorem arithmeticActionEqMvPolynomial {T} (m : T ∈ OptimalSubvarieties.detEqUniv g r) : SiegelModularVarieties.arithmeticActionImpl β.1 T ∈ OptimalSubvarieties.detEqUniv g r ∧ OptimalSubvarieties.grImpl (SiegelModularVarieties.arithmeticActionImpl β.1 T) * mvPolynomialInProof_5 ℂ (derivationInProof β.1) = mvPolynomialInProof_5 ℂ (derivationInProof β.1) * OptimalSubvarieties.grImpl T := by
  obtain ⟨u, v, -⟩ := (a.l.extInProof_9 g r T m).2.2.2 _ ((a.l.extInProof_10 g r).2.2.1 β p).1
  rw [(a.G.f.coeffX _).1, v, mul_assoc, show (OptimalSubvarieties.toC _)⁻¹ * mvPolynomialInProof_5 ℂ (derivationInProof β.1) = 1 from nonsing_inv_mul _
    (isUnit_det_of_right_inverse (B := mvPolynomialInProof_5 ℂ (derivationInProof β⁻¹.1)) ((mvPolynomialIdentity_15 _ _).symm.trans (by rw [(logBoundEqOne β).1, mvPolynomialEqOne]))), mul_one]
  exact ⟨u, rfl⟩
include q
theorem ValuationSubmonoidCondition.matrixEqExp {γ} (h : ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) γ) (m : μ ∈ hermitianDomain D μ₀) :
    mvPolynomialInProof_5 ℂ γ *ᵥ μ ∈ hermitianDomain D μ₀ ∧ (SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ).1, arithmeticAction δ (e.σ μ).2) = e.σ (mvPolynomialInProof_5 ℂ γ *ᵥ μ) := by
  obtain ⟨x, u, v⟩ := vMembership_4 e m
  obtain ⟨y, z⟩ := arithmeticActionEqMvPolynomial a p x.1
  refine (castRingHomIdentity_3 e).2 ⟨⟨y, q.2.subset ⟨_, x.2, rfl⟩⟩, ?_, ?_⟩
  · rw [← mulVec_smul, mulVec_mulVec, ← mvPolynomialIdentity_15, h.1, mvPolynomialIdentity_15, ← mulVec_mulVec, ← u, arithmeticAction, comapIdentityEqOfReal, ← mvPolynomialEqCast, ← mapMatrixEqMvPolynomial ofRealHom]; rfl
  · rw [← mul_one (OptimalSubvarieties.grImpl _), ← mul_one (ex _ _ _), ← mvPolynomialEqOne, ← (logBoundEqOne β).1, mvPolynomialIdentity_15, ← mul_assoc, ← mul_assoc, z, v, ← mulVec_smul]
    exact congrArg (· * _) (mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, piEqSumUnivMapSumEq, piEqSumUnivMapSumEq, castHomIdentity_2, h.2])
theorem ValuationSubmonoidCondition.subgroupEquiv_2 {γ : memPts n} (h : ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ)) (p' : baseVarInProof β⁻¹) (q' : PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ⁻¹) :
    ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast) := by
  rw [← mvPolynomialEqCast]
  refine ⟨(isUnit_det_of_right_inverse (B := mvPolynomialInProof_5 ℝ (algebraMapIffMul γ⁻¹)) (by rw [← mvPolynomialIdentity_15, (invEqRightInvMemPtsEq γ).1, mvPolynomialEqOne])).ne_zero,
    hmqImpl.1 (h.mvPolynomialIsHomogeneous_2 (logBoundEqOne β).1 (charZeroSubEqZero q)), fun s m => xEqY_38 fun φ => ?_, ?_⟩
  · obtain ⟨γ₀, u, b, c, -, v⟩ := (((a.l.extInProof_10 g r).1 ℚ).1 _).1 ((a.l.extInProof_10 g r).2.2.1 β p).1
    have m := charZeroSubEqZeroMem m φ
    rw [castHomIdentity_2]
    refine h.ext (logBoundEqOne β).1 ?_ (by rw [valueEqZero_280 e m, mulVec_zero])
    rw [univIdentity_2 e a m, v, cjImpl a u _ _ _ _ _ (by simp [SubringIsHomogeneousOneData])]; simp [bkImpl]
  · rw [show (mvPolynomialInProof_5 ℝ (algebraMapIffMul γ)).map ofReal = _ from mapMatrixEqMvPolynomial ofRealHom _]
    refine Set.Subset.antisymm (by rintro _ ⟨μ, m, rfl⟩; exact (h.matrixEqExp a p q m).1) fun μ m =>
      ⟨_, ((h.fderivIdentity (logBoundEqOne β).2 (invEqRightInvMemPtsEq δ).2 (invEqRightInvMemPtsEq γ).1).matrixEqExp a p' q' m).1, ?_⟩
    simp only [mulVec_mulVec, ← mvPolynomialIdentity_15, (invEqRightInvMemPtsEq γ).1, mvPolynomialEqOne, one_mulVec]
end
variable (m : μ ∈ hermitianDomain D μ₀)
include m
theorem mulEqMatrix_8 (φ : ℂ →ₗ[ℚ] ℚ) : e.ρ (φ ∘ ((2 * I) • μ)) =
    analyticAtIdentity (φ I) ((matrixInProof_12 (ofRealIdentity (rankLeMinpoly (e.σ μ).1))).map φ) (idealSpan e (φ ∘ ((2 * I) • μ))) (psImpl e (φ ∘ ((2 * I) • μ))) := by
  obtain ⟨x, -, v⟩ := vMembership_4 e m
  obtain ⟨t, h⟩ := (idealSpanIdentity_4 e a (φ ∘ ((2 * I) • μ))).1
  have k := piEqSumUnivMapSumEq e.ρ φ ((2 * I) • μ)
  rw [← v, (a.l.extInProof_9 g r _ x.1).2.2.1] at k
  refine h.trans (((a.l.extInProof_7 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨(Nat.eq_zero_or_pos r).imp_right fun o => ?_, ?_, rfl, rfl⟩)
  · have := congrFun (congrFun (k.trans h) (e3Impl g r (.inr (.inr ⟨0, o⟩)))) (e3Impl g r (.inr (.inr ⟨0, o⟩)))
    rwa [map_apply, inrEqT, inrEqT, eq_comm] at this
  · exact (congrArg OptimalSubvarieties.coeffMembership k).symm.trans (congrArg (Matrix.map · φ) ((a.l.extInProof_7 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
theorem mvPolynomialIdentity_70 (φ : ℝ →ₗ[ℚ] ℚ) : (ofRealIdentity (rankLeMinpoly (e.σ μ).1)).map φ = primrecEqAdd e (φ ∘ mvPolynomialInProof_22 μ) :=
  .trans (Matrix.ext fun _ _ => rfl) (evalEqUniv_2 e a (mulEqMatrix_8 e a m (φ ∘ₗ reLm.restrictScalars ℚ))).1.symm
omit m in
theorem mvPolynomialEqMul : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ hermitianDomain D μ₀, ∀ x, x = φ ∘ ((2 * I) • μ) → e.ρ x = analyticAtIdentity 1 0 (idealSpan e x) (psImpl e x) ∧ subgroupEquiv_4 D ℚ *ᵥ x = -D.w := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  replace h : φ 1 = 1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨φ ∘ₗ imLm.restrictScalars ℚ, fun μ m x hx => ?_⟩
  have k := mulEqMatrix_8 e a m (φ ∘ₗ imLm.restrictScalars ℚ)
  rw [← hx, show (matrixInProof_12 _).map (φ ∘ₗ imLm.restrictScalars ℚ) = 0 from Matrix.ext fun _ _ => φ.map_zero, show (φ ∘ₗ imLm.restrictScalars ℚ) I = 1 from h] at k
  refine ⟨k, inj e ?_ ?_⟩
  · rw [show subgroupEquiv_4 D ℚ *ᵥ x = x + (-1 : ℚ) • colIdentityMemValuationSubring D ℚ *ᵥ x + (-1 : ℚ) • BinaryPolynomialImpl D ℚ *ᵥ x by linear_combination (norm := module) mulEqSubring (D := D) x]
    simp only [map_add, map_smul, map_neg, e.inj.2.2.1, neg_neg]
    rw [k, cartanMatrixIdentity e a (matrixEqOne_4 x), univIdentity_2 e a (prodEqMul x), (pPImpl e a x).2.1, (pPImpl e a x).2.2]
    simp only [((a.l.extInProof_7 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp [OptimalSubvarieties.submatrixIdentity_2]
  · rw [subgroupEquivIdentity, mulVec_neg, subringInProof_25, hx, ← castHomIdentity_2, mul_smul, mulVec_smul, ← (vMembership_4 e m).2.1]
    exact funext fun i => by simp [comapIdentity]
include e in
theorem addIdentity_295 (h₀ : μ₀ ∈ pts D) {s} (h : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, mulVecDotProductEq, mulIdentity_77 (idealSpanBinaryPolynomial h₀) μ h]
  by_cases o : r = 0
  · subst o
    rw [show s = 0 from xEqZero_5 fun φ => inj e (by
      rw [univIdentity_2 e a (charZeroSubEqZeroMem h φ), univIdentity_2 e a (G D ℚ 2).zero_mem, Subsingleton.elim (psImpl e _) (psImpl e 0)]) (by rw [valueEqZero_280 e (charZeroSubEqZeroMem h φ), mulVec_zero])]
    simp
  · have : mapDomainEqDegree D ℂ ((2 * I) • μ) + I = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_add, ← (((a.l.extInProof_7 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((natDegreeIdentity e a h₀ _).symm.trans (mulEqMatrix_8 e a m φ))).1.resolve_left o, mapDomainEqDegree, dotProductMulCommEq]
      exact add_neg_cancel _
    rw [mapDomainEqDegree, smul_dotProduct, ← mapDomainEqDegree, smul_eq_mul] at this
    rw [show 2 * mapDomainEqDegree D ℂ μ = -1 from mul_left_cancel₀ I_ne_zero (by linear_combination this)]
    simp
end MixedShimura.ProjectiveVarietiesImpl
