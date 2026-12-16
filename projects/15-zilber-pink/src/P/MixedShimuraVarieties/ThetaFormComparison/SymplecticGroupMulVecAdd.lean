import P.MixedShimuraVarieties.ThetaFormComparison.SubmoduleMatrix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarietiesImpl
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open SiegelModularVarieties (idealMvPowerSeries_2 SubringIsHomogeneousOneData matrixSymplecticGroup ofRealIdentity derivationInProof submoduleAddSubmonoid PrimesPminLogPminData)
open OptimalSubvarieties (analyticAtIdentity bkImpl detEqFromCols mulMembership e3Impl subringInProof_9 subalgebraInProof_3 rankLeMinpoly matrixInProof_12 baseVarInProof mapMatrixIdentity_2)
variable {n g r : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)

theorem injectiveCastRingHom {a b : Type} {A A' : Matrix a b ℤ} (h : A.map (Int.castRingHom ℚ) = A'.map (Int.castRingHom ℚ)) : A = A' :=
  Matrix.map_injective Int.cast_injective h
theorem uIdentity_14 {u u' : FlipCondition n ℚ} (h : subalgebraInProof 1 u) (h' : subalgebraInProof 1 u') (i : u * u' = 1) : ∃ γ : memPts n, algebraMapIffMul γ = u := by
  obtain ⟨Z, rfl⟩ := h.lift
  obtain ⟨Z', rfl⟩ := h'.lift
  have : Z * Z' = 1 := injectiveCastRingHom (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  exact ⟨⟨Z, Z', this, mul_eq_one_comm.1 this⟩, rfl⟩
theorem baseVarIdentity {β : matrixSymplecticGroup (g + r) ℚ} (h : subalgebraInProof 1 β) (p : mapMatrixIdentity_2 β) : ∃ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ ∧ derivationInProof γ.1 = β := by
  obtain ⟨Z, rfl⟩ := h.lift
  have j : (J (Fin (g + r)) ℤ).map (Int.castRingHom ℚ) = J _ ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite]
  refine ⟨⟨Z, SymplecticGroup.mem_iff.2 (injectiveCastRingHom ?_)⟩, fun k => funext fun i => Int.cast_injective (α := ℚ) ?_, rfl⟩
  · rw [Matrix.map_mul, Matrix.map_mul, j]; exact SymplecticGroup.mem_iff.1 p.1
  · simpa [OptimalSubvarieties.low, Pi.single_apply] using congrFun (p.2 k) i
theorem invMemNonunitsIff {E : Dt} {δ : memPts E.n} (h : MvPolynomialIsHomogeneousCondition E.L (algebraMapIffMul δ)) {y} (m : y ∈ E.X) (m' : arithmeticAction δ y ∈ E.X) : PureShimura.ArithmeticActionCondition_2 E.L E.y₀ δ := by
  have sub : ∀ {δ : memPts E.n}, MvPolynomialIsHomogeneousCondition E.L (algebraMapIffMul δ) → ∀ y ∈ E.X, arithmeticAction δ y ∈ E.X → arithmeticAction δ '' E.X ⊆ E.X := fun {δ} h y m m' => by
    refine .trans ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, m, rfl⟩ ?_) (connectedComponentIn_eq m').ge
    rintro _ ⟨x, o, rfl⟩
    exact MvPolynomialIsHomogeneousCondition.pts (by rw [idealIdentity, ← mvPolynomialEqCast]; exact hmqImpl.1 h) (idealIdentityIdentity δ).1 (connectedComponentIn_subset _ _ o)
  refine ⟨fun x => injectiveCastRingHom ?_, (sub h y m m').antisymm fun z o => ⟨arithmeticAction δ⁻¹ z, sub (h.fderivIdentity (invEqRightInvMemPtsEq δ).1) _ m' ?_ ⟨z, o, rfl⟩, ?_⟩⟩
  · have c : ∀ x, (ad E.L ℤ x).map (Int.castRingHom ℚ) = ad E.L ℚ (Int.castRingHom ℚ ∘ x) := fun x => by
      ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; simp
    rw [Matrix.map_mul, Matrix.map_mul, c, c, show Int.castRingHom ℚ ∘ (δ.1 *ᵥ x) = _ from funext (RingHom.map_mulVec _ _ _)]
    exact h _
  · rwa [arithmeticAction, arithmeticAction, mulVec_mulVec, (idealIdentityIdentity δ).2, one_mulVec]
  · rw [arithmeticAction, arithmeticAction, mulVec_mulVec, (idealIdentityIdentity δ).1, one_mulVec]
theorem posDefInProof_2 {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι] {Q : Matrix a a ℝ} {E : ι → Matrix a a ℝ} (p : Q.PosDef)
    (h : ∑ j, E j = 1) : (∑ j, (E j)ᵀ * Q * E j).PosDef :=
  .of_dotProduct_mulVec_pos (show _ᵀ = _ by simp [transpose_sum, transpose_mul, qIdentity_9 p, mul_assoc]) fun x z => by
    simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_trivial, dotProduct_mulVec x, vecMul_transpose]
    obtain ⟨j, o⟩ := not_forall.1 fun c : ∀ j, E j *ᵥ x = 0 => z (by rw [← one_mulVec x, ← h, sum_mulVec]; simp [c])
    exact Finset.sum_pos' (fun j _ => p.posSemidef.dotProduct_mulVec_nonneg _) ⟨j, Finset.mem_univ _, p.dotProduct_mulVec_pos o⟩
theorem isHomogeneousEqEval {a : Type} [Fintype a] [DecidableEq a] {K K' : Matrix a a ℚ} {θ} (s : Kᵀ = -K) (s' : K'ᵀ = -K') (p : (mvPolynomialInProof_5 ℝ K * θ).PosDef)
    (p' : (mvPolynomialInProof_5 ℝ K' * θ).PosDef) : mvPolynomialInProof_5 ℝ (K⁻¹ * K') * θ = θ * mvPolynomialInProof_5 ℝ (K⁻¹ * K') := by
  have k : mvPolynomialInProof_5 ℝ K⁻¹ * mvPolynomialInProof_5 ℝ K = 1 := by rw [← mvPolynomialIdentity_15, detIdentity_3 p, mvPolynomialEqOne]
  have t : ∀ {K : Matrix a a ℚ}, Kᵀ = -K → (mvPolynomialInProof_5 ℝ K * θ).PosDef → mvPolynomialInProof_5 ℝ K * θ = -(θᵀ * mvPolynomialInProof_5 ℝ K) := fun s p => by
    rw [← qIdentity_9 p, transpose_mul, ← mvPolynomialIdentity_111, s, ← mul_neg]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_neg _)
  rw [mvPolynomialIdentity_15]
  linear_combination (norm := noncomm_ring) mvPolynomialInProof_5 ℝ K⁻¹ * t s' p' - mvPolynomialInProof_5 ℝ K⁻¹ * t s p * mvPolynomialInProof_5 ℝ K⁻¹ * mvPolynomialInProof_5 ℝ K' + k * θ * mvPolynomialInProof_5 ℝ K⁻¹ * mvPolynomialInProof_5 ℝ K' +
    mvPolynomialInProof_5 ℝ K⁻¹ * θᵀ * mul_eq_one_comm.1 k * mvPolynomialInProof_5 ℝ K'
theorem ringHomEqSupport (j : Fin r) (x y : MatrixMvPolynomialCondition n ℚ) : (isAlgClosedIsLocalRing e j *ᵥ x) ⬝ᵥ (-J (Fin g) ℚ) *ᵥ isAlgClosedIsLocalRing e j *ᵥ y = 2⁻¹ * bkImpl (idealSpan e x) (idealSpan e y) j j := by
  rw [bkImpl, Matrix.sub_apply, ← transpose_apply ((idealSpan e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, idealSpanIdentity_5, idealSpanIdentity_5, Matrix.neg_apply]
  exact (show ∀ t : ℚ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _

variable (D μ₀) in
structure FixMemMvPolynomialSymplecticGroup (u : FlipCondition n ℚ) : Prop where
  hm : MvPolynomialIsHomogeneousCondition D.L u
  fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s
  hi : ∀ y, subgroupEquiv_4 D ℚ *ᵥ y = 0 → subgroupEquiv_4 D ℚ *ᵥ u *ᵥ y = 0
  w : subgroupEquiv_4 D ℚ *ᵥ u *ᵥ D.w = D.w
  mem : mvPolynomialInProof_5 ℂ u *ᵥ μ₀ ∈ hermitianDomain D μ₀
theorem finrankEqSubmodule : subgroupEquiv_4 D ℚ *ᵥ D.w = D.w := (subgroupEquivEqBinaryPolynomial_2 finsuppStrictBound).1
theorem pW (x : MatrixMvPolynomialCondition n ℚ) : ad D.L ℚ D.w *ᵥ x = colIdentityMemValuationSubring D ℚ *ᵥ x + (2 : ℚ) • BinaryPolynomialImpl D ℚ *ᵥ x := by
  conv_lhs => rw [← mulEqSubring (D := D) x, mulVec_add, mulVec_add, show ad D.L ℚ D.w *ᵥ _ = _ from matrixEqZero_4 x, show ad D.L ℚ D.w *ᵥ _ = _ from matrixEqOne_4 x,
    show ad D.L ℚ D.w *ᵥ _ = _ from prodEqMul x]
  simp
def existsIsUnitFactorial (F : Fin r → Matrix (Fin n) (idealMvPowerSeries_2 g) ℚ) (u : FlipCondition n ℚ) : matrixSymplecticGroup g ℚ := ∑ j, isAlgClosedIsLocalRing e j * u * F j
variable {u u' : FlipCondition n ℚ}
theorem FixMemMvPolynomialSymplecticGroup.mapDomainEqDegree (q : FixMemMvPolynomialSymplecticGroup D μ₀ u) (i : u * u' = 1) (x : MatrixMvPolynomialCondition n ℚ) : mapDomainEqDegree D ℚ (u *ᵥ x) = mapDomainEqDegree D ℚ x := by
  have : isKillingDistinct D.L ℚ *ᵥ D.w = isKillingDistinct D.L ℚ *ᵥ u *ᵥ D.w := by
    have := congrArg (· *ᵥ (colIdentityMemValuationSubring D ℚ *ᵥ u *ᵥ D.w + (2 : ℚ)⁻¹ • BinaryPolynomialImpl D ℚ *ᵥ u *ᵥ D.w)) (valueEqZero_52 (D := D) (R := ℚ))
    simp only [← mulVec_mulVec, mulVec_add (W D ℚ), mulVec_smul (W D ℚ), iffSubmoduleMemIInf.1 (matrixEqOne_4 _), iffSubmoduleMemIInf.1 (prodEqMul _), smul_smul, zero_mulVec] at this
    rw [← mulEqSubring (D := D) (u *ᵥ D.w), q.w, add_assoc, mulVec_add, left_eq_add]
    simpa using this
  rw [tailIdentity, tailIdentity, xIdentity_38, show (u *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ D.w = _ by
    rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, q.hm.isKillingDistinct i]]
theorem FixMemMvPolynomialSymplecticGroup.coeffGt (q : FixMemMvPolynomialSymplecticGroup D μ₀ u) (i : u * u' = 1) {s : Matrix (Fin n) (Fin B.D.n) ℚ} (hs : e.α * s = 1) : e.α * u = e.α * u * s * e.α :=
  aEqB_2 fun v => by
    have := (subgroupEquivIff e).1 (show e.α *ᵥ (v - s *ᵥ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, subgroupEquivIff, q.hm.singleIdentity_3 i]
    exact aEqB_2 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact q.hi _ (by rw [mulVec_mulVec, this, zero_mulVec])
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (h₀ : μ₀ ∈ pts D)
include a h₀
include e in
theorem matrixInProof_10 {γ : memPts n} (h : ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast)) : FixMemMvPolynomialSymplecticGroup D μ₀ (algebraMapIffMul γ) := by
  rw [← mvPolynomialEqCast] at h
  generalize algebraMapIffMul γ = u at h
  have m := mem_connectedComponentIn h₀
  have m' : mvPolynomialInProof_5 ℂ u *ᵥ μ₀ ∈ hermitianDomain D μ₀ := h.2.2.2.subset ⟨_, m, congrArg (· *ᵥ μ₀) (mapMatrixEqMvPolynomial ofRealHom u)⟩
  have hm : MvPolynomialIsHomogeneousCondition D.L u := hmqImpl.2 h.2.1
  have fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s := fun s o => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((mvPolynomialIdentity_34 u s).symm.trans (h.2.2.1 _ (generalLinearGroupMembership (Rat.castHom ℝ) o))) i)
  obtain ⟨φ, q⟩ := mvPolynomialEqMul e a
  have p := (q _ m _ rfl).2
  have p' := (q _ m' _ (by rw [← mulVec_smul, castHomIdentity_2])).2
  generalize φ ∘ ((2 * I) • μ₀) = x at p p'
  have k : ∀ x z, subgroupEquiv_4 D ℚ *ᵥ x = -D.w → subgroupEquiv_4 D ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0 := fun x z p => by
    rw [(singleIdentity_5 x z).1, p, matrixMapNegEq, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from matrixEqZero_4 z]; simp
  have hi : ∀ y, subgroupEquiv_4 D ℚ *ᵥ y = 0 → subgroupEquiv_4 D ℚ *ᵥ u *ᵥ y = 0 := fun y o => by
    have d := mulEqSubring (D := D) (ad D.L ℚ x *ᵥ colIdentityMemValuationSubring D ℚ *ᵥ y)
    rw [k _ _ p, (singleIdentity_5 x _).2.1, p, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).1, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).2.1, matrixMapNegEq, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from matrixEqOne_4 y, mulVec_zero] at d
    have s := add_mem (prodEqMul (D := D) (ad D.L ℚ x *ᵥ colIdentityMemValuationSubring D ℚ *ᵥ y)) (prodEqMul y)
    rw [show y = BinaryPolynomialImpl D ℚ *ᵥ ad D.L ℚ x *ᵥ colIdentityMemValuationSubring D ℚ *ᵥ y + BinaryPolynomialImpl D ℚ *ᵥ y - ad D.L ℚ x *ᵥ colIdentityMemValuationSubring D ℚ *ᵥ y by
      linear_combination (norm := module) o - d - mulEqSubring (D := D) y, mulVec_sub, fix _ s, hm.colIdentity, mulVec_sub, k _ _ p', (mulEqE s).1, sub_zero]
  refine ⟨hm, fix, hi, ?_, m'⟩
  have := hi (x + D.w) (by rw [mulVec_add, p, finrankEqSubmodule, neg_add_cancel])
  rwa [mulVec_add, mulVec_add, p', neg_add_eq_zero, eq_comm] at this
section
variable {e} {F : Fin r → Matrix (Fin n) (idealMvPowerSeries_2 g) ℚ} (hF : submonoidInProof_6 e F)
include hF
omit a h₀ in
theorem submonoidInProof_6.ext {A A' : matrixSymplecticGroup g ℚ} (h : ∀ y, subgroupEquiv_4 D ℚ *ᵥ y = 0 → A * idealSpan e y = A' * idealSpan e y) : A = A' := aEqB_2 fun v => by
  rw [← one_mulVec v, ← hF.1, sum_mulVec, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, idealSpanIdentity_5]
  exact funext fun i => congrFun (congrFun (h _ (subgroupEquivEqBinaryPolynomial (hF.2.1 j v)).1) i) j
omit a h₀ in
theorem submonoidInProof_6.submoduleCompletionEval (j) : existsIsUnitFactorial e F u * isAlgClosedIsLocalRing e j = isAlgClosedIsLocalRing e j * (u * colIdentityMemValuationSubring D ℚ) := by
  rw [existsIsUnitFactorial, Matrix.sum_mul, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, hF.2.2]
  exacts [by rw [if_pos rfl, Matrix.mul_assoc], by simp [o]]
variable (q : FixMemMvPolynomialSymplecticGroup D μ₀ u) (i : u * u' = 1)
include q
omit h₀ in
theorem submonoidInProof_6.inrLeValuation (y) : existsIsUnitFactorial e F u * idealSpan e y = idealSpan e (u *ᵥ colIdentityMemValuationSubring D ℚ *ᵥ y) ∧ (subgroupEquiv_4 D ℚ *ᵥ y = 0 → existsIsUnitFactorial e F u * idealSpan e y = idealSpan e (u *ᵥ y)) := by
  have := (closedIffMvPolynomial e (A := existsIsUnitFactorial e F u) (x := y) (y := u *ᵥ colIdentityMemValuationSubring D ℚ *ᵥ y)).2 fun j => by simp only [mulVec_mulVec, hF.submoduleCompletionEval]
  refine ⟨this, fun o => ?_⟩
  conv_rhs => rw [← mulEqSubring (D := D) y, o, zero_add, mulVec_add, q.fix _ (prodEqMul y), map_add, (evalEqUniv_2 e a (univIdentity_2 e a (prodEqMul y))).2.1, add_zero, ← this]
theorem submonoidInProof_6.dotProductInProof : (existsIsUnitFactorial e F u)ᵀ * (∑ j, (isAlgClosedIsLocalRing e j * F j)ᵀ * -J (Fin g) ℚ * (isAlgClosedIsLocalRing e j * F j)) * existsIsUnitFactorial e F u =
    ∑ j, (isAlgClosedIsLocalRing e j * F j)ᵀ * -J (Fin g) ℚ * (isAlgClosedIsLocalRing e j * F j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => mvPolynomialIdentity_4 fun x y => ?_
  have o := fun x => (subgroupEquivEqBinaryPolynomial (hF.2.1 j x)).1
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (existsIsUnitFactorial e F u), ← (hF.singleEqDiagonal a).1 ⟨_, hF.submoduleCompletionEval⟩]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, (closedIffMvPolynomial e).1 ((hF.inrLeValuation a q _).2 (o _)), ringHomEqSupport]
  rw [sumLeIsNonarchimedean e a h₀ (o _) (o _), sumLeIsNonarchimedean e a h₀ (q.hi _ (o _)) (q.hi _ (o _)), ← q.hm.colIdentity, q.fix _ (addMembership_2 (hF.2.1 j x) (hF.2.1 j y))]
include i
theorem submonoidInProof_6.adjugateEqDet (x) : existsIsUnitFactorial e F u * primrecEqAdd e x = primrecEqAdd e (u *ᵥ x) * existsIsUnitFactorial e F u := hF.ext fun y o => by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, avImpl e a h₀ x o, (hF.inrLeValuation a q y).2 o, avImpl e a h₀ _ (q.hi _ o), q.mapDomainEqDegree i, ← q.hm.colIdentity, ← mulVec_smul, ← mulVec_sub,
    (hF.inrLeValuation a q _).2 (by rw [mulVec_sub, mulVec_smul, (singleIdentity_5 x y).1, o]; simp)]
theorem submonoidInProof_6.rel (s : existsIsUnitFactorial e F u ∈ symplecticGroup (Fin g) ℚ) (x) : e.ρ (u *ᵥ x) * mulMembership (existsIsUnitFactorial e F u) (-idealSpan e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • psImpl e (u *ᵥ D.w)) =
    mulMembership (existsIsUnitFactorial e F u) (-idealSpan e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • psImpl e (u *ᵥ D.w)) * e.ρ x := by
  have w := (natDegreeIdentity e a h₀ (u *ᵥ D.w)).trans (((a.l.extInProof_7 g r).1 ℚ _ (-1) 0 _ _ _ _ _ _).2.1.2 ⟨by
    rw [q.mapDomainEqDegree i]; exact (((a.l.extInProof_7 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((natDegreeIdentity e a h₀ _).symm.trans (opMvPolynomial e a))).1, rfl, rfl, rfl⟩)
  have k := fun x => (evalEqUniv_2 e a (idealSpanIdentity_15 e a w (natDegreeIdentity e a h₀ (u *ᵥ x)))).2
  simp only [← q.hm.colIdentity, q.mapDomainEqDegree i, show primrecEqAdd e (u *ᵥ D.w) = 0 by rw [← (pPImpl e a _).1, q.w, (evalEqUniv_2 e a (opMvPolynomial e a)).1], pW, mulVec_add, mulVec_smul,
    q.fix _ (prodEqMul _), map_add, map_smul, (pPImpl e a _).2.2, (evalEqUniv_2 e a (univIdentity_2 e a (prodEqMul _))).2.1, ← (hF.inrLeValuation a q _).1] at k
  obtain ⟨k1Impl, k2Impl⟩ := k x
  have k3 := (k (colIdentityMemValuationSubring D ℚ *ᵥ x)).2
  rw [(subgroupEquivEqBinaryPolynomial (matrixEqOne_4 x)).2.1, (evalEqUniv_2 e a (cartanMatrixIdentity e a (matrixEqOne_4 x))).2.2, valueEqZero_193 (k := 0) (matrixEqOne_4 x), ← (hF.inrLeValuation a q _).1] at k3
  rw [natDegreeIdentity e a h₀ x, cjImpl a s _ _ _ _ _ (idealSpanIdentity_4 e a x).2.1, natDegreeIdentity e a h₀ (u *ᵥ x), q.mapDomainEqDegree i, hF.adjugateEqDet a h₀ q i,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  replace k1Impl : idealSpan e (u *ᵥ x) = existsIsUnitFactorial e F u * idealSpan e x - primrecEqAdd e (u *ᵥ x) * -idealSpan e (u *ᵥ D.w) + -mapDomainEqDegree D ℚ x • -idealSpan e (u *ᵥ D.w) := by
    rw [Matrix.mul_neg]; rw [Matrix.zero_mul] at k1Impl; linear_combination (norm := module) -k1Impl
  rw [k1Impl] at k2Impl ⊢
  congr 2
  simp only [bkImpl, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    transpose_add, transpose_sub, transpose_neg, transpose_smul] at k2Impl k3 ⊢
  linear_combination (norm := module) -(2 : ℚ)⁻¹ • k2Impl - (2 : ℚ)⁻¹ • k3
end
theorem lift : ∃ N, 0 < N ∧ ∀ γ : memPts n, ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast) → ArithmeticActionCondition_2 D μ₀ (γ⁻¹.1.map Int.cast) → expSym N γ.1 1 →
    ∃ (β : submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), baseVarInProof β ∧ PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ ∧ ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ) := by
  obtain ⟨F, hF⟩ := projectiveVarieties e a
  obtain ⟨s, hs⟩ := freeAlgebraLePow e
  generalize hK : ∑ j, (isAlgClosedIsLocalRing e j * F j)ᵀ * -J (Fin g) ℚ * (isAlgClosedIsLocalRing e j * F j) = K
  have pd : ∀ μ ∈ hermitianDomain D μ₀, (mvPolynomialInProof_5 ℝ K * ofRealIdentity (rankLeMinpoly (e.σ μ).1)).PosDef := fun μ m => by
    convert posDefInProof_2 (mvPolynomialPosDef e a m) (E := fun j => mvPolynomialInProof_5 ℝ (isAlgClosedIsLocalRing e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show mvPolynomialInProof_5 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvPolynomialInProof_5 ℝ _ * _ = _
    rw [mvPolynomialIdentity_15 _ (isAlgClosedIsLocalRing e j * F j), mvPolynomialIdentity_15 _ (-J _ ℚ), mvPolynomialIdentity_111, mul_assoc, hF.mvPolynomialIdentity_103 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ hermitianDomain D μ₀) => isHomogeneousEqEval (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : matrixSymplecticGroup g ℚ)])
    (by simp) (pd μ m) (mvPolynomialPosDef e a m)
  obtain ⟨M, hM, h⟩ := valuePos_95 (mvPolynomialIdentity_30 K (K⁻¹ * -J (Fin g) ℚ))
  have mvPolynomialInProof_15 : IsLinearMap ℚ (existsIsUnitFactorial e F) := ⟨by simp [existsIsUnitFactorial, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [existsIsUnitFactorial, Finset.smul_sum]⟩
  obtain ⟨N, hN, ⟨h1, h2⟩, h3, h4⟩ := valuePos_95 (dvdMulRightDvdMulLeftGt (dvdMulRightDvdMulLeftGt (subalgebraInProof_83 mvPolynomialInProof_15 hM) (subalgebraInProof_83 (f := fun X : FlipCondition n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos)) (dvdMulRightDvdMulLeftGt
    (subalgebraInProof_83 (f := fun X : FlipCondition n ℚ => idealSpan e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)
    (subalgebraInProof_83 (f := fun X : FlipCondition n ℚ => psImpl e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)))
  refine ⟨N, hN, fun γ A A' c => ?_⟩
  have q := matrixInProof_10 e a h₀ A
  have q' := matrixInProof_10 e a h₀ A'
  obtain ⟨i, i'⟩ := invEqRightInvMemPtsEq γ
  have c : subalgebraInProof N (algebraMapIffMul γ - 1) := subalgebraCast_2 c
  have c' : subalgebraInProof N (algebraMapIffMul γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.matrixInProof_6 (B := algebraMapIffMul γ⁻¹) (subalgebraCast _)).existsCharZeroIsAlgClosed
  generalize algebraMapIffMul γ = u, algebraMapIffMul γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, subalgebraInProof N (X - 1) → subalgebraInProof M (existsIsUnitFactorial e F X - 1) ∧ subalgebraInProof 1 (existsIsUnitFactorial e F X) ∧ subalgebraInProof 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [mvPolynomialInProof_15.map_sub, show existsIsUnitFactorial e F 1 = 1 by simpa [existsIsUnitFactorial] using hF.1] at this
    exact ⟨this, by simpa using this.ackMembership.add submoduleEqElim, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).ackMembership.add submoduleEqElim⟩
  have jjImpl : mvPolynomialInProof_22 (mvPolynomialInProof_5 ℂ u *ᵥ μ₀) = mvPolynomialInProof_5 ℝ u *ᵥ mvPolynomialInProof_22 μ₀ := xEqY_38 fun φ => by
    rw [castHomIdentity_2]
    exact .trans (by rw [mulVec_smul]; rfl) (castHomIdentity_2 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : existsIsUnitFactorial e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.dotProductInProof a h₀ q
    have k' := mul_eq_one_comm.1 (detIdentity_3 (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.inrLeValuation a q' y).2 o, (hF.inrLeValuation a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, mvPolynomialIdentity_70 e a m, mvPolynomialIdentity_70 e a q.mem, jjImpl, castHomIdentity_2, hF.adjugateEqDet a h₀ q i])
    linear_combination (norm := noncomm_ring) (existsIsUnitFactorial e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (existsIsUnitFactorial e F u)ᵀ * k' * J (Fin g) ℚ * existsIsUnitFactorial e F u)
  have b := (h3 _ c).existsCharZeroIsAlgClosed
  have d := (h4 _ c).smImpl (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(evalEqUniv_2 e a (opMvPolynomial e a)).2.1, sub_zero] at b
  rw [(evalEqUniv_2 e a (opMvPolynomial e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := baseVarIdentity (by simpa using subalgebraInProof.add (subalgebraMulMembership (h1 _ c).1.ackMembership b.ackMembership ((b.ackMembership.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).matrixInProof_6 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).intermediateFieldGt ((((b.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).matrixInProof_6 b.ackMembership).smImpl _).mono 1 (by simp)))) submoduleEqElim)
    ((((a.l.extInProof_10 g r).1 ℚ).1 _).2 ⟨_, sp, -idealSpan e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • psImpl e (u *ᵥ D.w), (idealSpanIdentity_4 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := uIdentity_14 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.coeffGt e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) u := ⟨e2 ▸ q.coeffGt e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, invMemNonunitsIff (fun x => aEqB_2 fun y => ?_) (vMembership_4 e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← mvPolynomialIdentity_56, ← R.coeffGt, q.hm.colIdentity]
  · convert (vMembership_4 e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [arithmeticAction, ← mvPolynomialEqCast, ← mulVec_smul, ← iioInProof e m, ← iioInProof e q.mem, jjImpl, mulVec_mulVec, ← mvPolynomialIdentity_15, R.1]
end MixedShimura.ProjectiveVarietiesImpl
