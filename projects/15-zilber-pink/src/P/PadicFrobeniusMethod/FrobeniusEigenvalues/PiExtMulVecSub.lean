import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopLie
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.ExpSeriesHasSumExpOperator
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.FlipClosedCondition.K
open Matrix Polynomial PureShimura.L
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)
variable {D : Dt} {x x' y h Z : MatrixMvPolynomialCondition D.n ℂ} {g g' P P' : FlipCondition D.n ℂ}

theorem qNeTotalDegree {c : ℂ} (e : ad D.L ℂ x *ᵥ Z = c • Z) : ad D.L ℂ x * ad D.L ℂ Z = ad D.L ℂ Z * (ad D.L ℂ x + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← matrixMapSmulEq, ← e, mulIdentity_3, add_sub_cancel]
theorem powEqMul_21 (a : MvPolynomialIdealCondition D.L x) (e : ad D.L ℂ x *ᵥ Z = Z) :
    ad D.L ℂ Z ^ 3 = 0 ∧ ad D.L ℂ Z * natDegreeNeEval_2 (ad D.L ℂ x) = 0 ∧ natDegreeNeEval_2 (-ad D.L ℂ x) * ad D.L ℂ Z = 0 :=
  expIdentity a (by simpa using qNeTotalDegree (c := 1) (e.trans (one_smul _ _).symm))
theorem mulGtImp (a : MvPolynomialIdealCondition D.L x) : MvPolynomialIdealCondition D.L (-x) := by rw [MvPolynomialIdealCondition, matrixMapNegEq]; exact valuationSubringInProof_2 a
theorem valuationIdentity_10 (a : MvPolynomialIsHomogeneousCondition D.L g) (e : g * g' = 1) (j : ℕ) : ad D.L ℂ (g *ᵥ x) ^ j = g * ad D.L ℂ x ^ j * g' :=
  (congrArg (· ^ j) (a.singleIdentity_3 e x)).trans (Units.conj_pow ⟨g, g', e, mul_eq_one_comm.1 e⟩ _ j)
theorem traceIdentity_88 (a : MvPolynomialIsHomogeneousCondition D.L g) (e : g * g' = 1) :
    (MvPolynomialIdealCondition D.L x → MvPolynomialIdealCondition D.L (g *ᵥ x)) ∧ (ad D.L ℂ (g *ᵥ x) ^ 2).trace = (ad D.L ℂ x ^ 2).trace :=
  ⟨fun b => (valuationIdentity_10 a e 3).trans (by rw [b, a.singleIdentity_3 e]), by rw [valuationIdentity_10 a e, trace_mul_cycle, mul_eq_one_comm.1 e, one_mul]⟩
theorem mulEqOne_59 (e : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans e
  simp only [Dt.e2, matrixMapNegEq, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc, this, mul_one,
    one_mul, mul_zero]
  module
theorem valuationStrictBound (a : MvPolynomialIdealCondition D.L x) (e : colIdentity D.L ℂ x y = y - x ∨ colIdentity D.L ℂ x y = x - y) :
    ∃ Z, (Z = x - y ∨ Z = y - x) ∧ ad D.L ℂ Z ^ 3 = 0 ∧ y = D.e2 Z *ᵥ x := by
  have k : ∀ Z (c : ℂ), ad D.L ℂ x *ᵥ Z = c • Z → D.e2 Z *ᵥ x = x - c • Z := fun Z c b => by
    simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVecDotProductEq Z x, b, mulVec_neg, mulVec_smul, valueEqZero_5,
      smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  unfold colIdentity at e
  rcases e with e | e
  · have : ad D.L ℂ x *ᵥ (x - y) = x - y := by rw [mulVec_sub, valueEqZero_5, e, zero_sub, neg_sub]
    exact ⟨_, .inl rfl, (powEqMul_21 a this).1, by rw [k _ 1 (by rwa [one_smul]), one_smul, sub_sub_cancel]⟩
  have : ad D.L ℂ x *ᵥ (y - x) = -(y - x) := by rw [mulVec_sub, valueEqZero_5, e, sub_zero, neg_sub]
  exact ⟨_, .inr rfl, (powEqMul_21 (mulGtImp a) (by rw [matrixMapNegEq, neg_mulVec, this, neg_neg])).1, by
    rw [k _ (-1) (by rwa [neg_one_smul]), neg_one_smul, sub_neg_eq_add, add_sub_cancel]⟩
theorem traceIdentity_13 (c : numberFieldHeight (colIdentity D.L ℂ) x x') (a : MvPolynomialIdealCondition D.L x) : MvPolynomialIdealCondition D.L x' ∧ (ad D.L ℂ x' ^ 2).trace = (ad D.L ℂ x ^ 2).trace := by
  induction c with
  | refl => exact ⟨a, rfl⟩
  | tail _ e i =>
    obtain ⟨Z, -, b, rfl⟩ := valuationStrictBound i.1 e
    exact (traceIdentity_88 (powThreeMulVecMulVec b) (mulEqOne_59 b)).imp (· i.1) (·.trans i.2)
theorem derivationInProof_5 (c : numberFieldHeight (colIdentity D.L ℂ) x x') : numberFieldHeight (colIdentity D.L ℂ) x' x := by
  induction c with
  | refl => exact .refl
  | tail _ e i => exact .head (e.imp (fun e => (mulVecDotProductEq _ _).trans ((congrArg _ e).trans (neg_sub _ _)))
      fun e => (mulVecDotProductEq _ _).trans ((congrArg _ e).trans (neg_sub _ _))) i
theorem ofRealIdentity_17 {V W : Type} [Sub V] [Sub W] {B : V → V → V} {B' : W → W → W} (f : V → W) (φ : V → W) (s : ∀ a b, f a - f b = φ (a - b))
    (b : ∀ a b, B' (f a) (f b) = φ (B a b)) {x y : V} (c : numberFieldHeight B x y) : numberFieldHeight B' (f x) (f y) :=
  c.lift f fun _ _ e => by rw [Function.onFun, b, s, s]; exact e.imp (congrArg φ) (congrArg φ)
theorem colIdentity_21 (a : MvPolynomialIsHomogeneousCondition D.L g) (c : numberFieldHeight (colIdentity D.L ℂ) x y) : numberFieldHeight (colIdentity D.L ℂ) (g *ᵥ x) (g *ᵥ y) :=
  ofRealIdentity_17 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (a.colIdentity _ _).symm) c
theorem colIdentity_14 (c : numberFieldHeight (colIdentity D.L ℂ) x y) : numberFieldHeight (colIdentity D.L ℂ) (-x) (-y) := c.lift (- ·) fun _ _ e => by
  simpa only [Function.onFun, colIdentity, matrixMapNegEq, neg_mulVec, mulVec_neg, neg_neg, neg_sub_neg] using e.symm
theorem countableLeIntermediateField (x : MatrixMvPolynomialCondition D.n ℂ) : (natDegreeNeEval_2 (ad D.L ℂ x))ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * natDegreeNeEval_2 (-ad D.L ℂ x) :=
  .trans (by rw [natDegreeNeEval_2, natDegreeNeEval_2, transpose_smul, transpose_add, transpose_pow]) (mulIdentity_483 ((mulIdentity_13 x).trans (mul_neg _ _).symm))

theorem topInProof (a : MvPolynomialIdealCondition D.L x) (a' : MvPolynomialIdealCondition D.L x') (t : (ad D.L ℂ x ^ 2).trace = (ad D.L ℂ x' ^ 2).trace) {S : FlipCondition D.n ℂ}
    (s : natDegreeNeEval_2 (ad D.L ℂ x') = S * (natDegreeNeEval_2 (ad D.L ℂ x) * natDegreeNeEval_2 (ad D.L ℂ x'))) : numberFieldHeight (colIdentity D.L ℂ) x x' := by
  have u := (isUnit_iff_isUnit_det _).2 (detNeZero (R := ℂ) D.mem).isUnit
  obtain ⟨w, e⟩ := mulVec_surjective_iff_isUnit.2 u (Sᵀ *ᵥ isKillingDistinct D.L ℂ *ᵥ x)
  obtain ⟨ξ, e1, e2⟩ : ∃ ξ, ad D.L ℂ (-x) *ᵥ ξ = ξ ∧ natDegreeNeEval_2 (-ad D.L ℂ x') *ᵥ (x - ξ) = 0 := by
    refine ⟨natDegreeNeEval_2 (-ad D.L ℂ x) *ᵥ w, by rw [matrixMapNegEq, mulVec_mulVec, mulIdentity_663 (valuationSubringInProof_2 a)], mulVec_injective_iff_isUnit.2 u ?_⟩
    rw [mulVec_zero, mulVec_mulVec, ← countableLeIntermediateField, mulVec_sub, mulVec_mulVec, mul_assoc, ← countableLeIntermediateField, ← mul_assoc, ← mulVec_mulVec w, e,
      mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← s, mulVec_mulVec, sub_self]
  have p := (powEqMul_21 (mulGtImp a) e1).2.2
  rw [matrixMapNegEq, neg_neg] at p
  rw [matrixMapNegEq, neg_mulVec, neg_eq_iff_eq_neg] at e1
  have c1 : numberFieldHeight (colIdentity D.L ℂ) x (x - ξ) := .single (.inr (by rw [colIdentity, mulVec_sub, valueEqZero_5, e1]; simp))
  replace p : natDegreeNeEval_2 (ad D.L ℂ x) * ad D.L ℂ (x - ξ) = natDegreeNeEval_2 (ad D.L ℂ x) := by rw [subIdentity, mul_sub, p, sub_zero, mulIdentity_402 a]
  generalize x - ξ = y at e2 c1 p
  obtain ⟨Z, z⟩ : ∃ Z, natDegreeNeEval_2 (ad D.L ℂ x') *ᵥ y = Z := ⟨_, rfl⟩
  have z1Impl : ad D.L ℂ x' *ᵥ Z = Z := by rw [← z, mulVec_mulVec, mulIdentity_663 a']
  have cm := qNeTotalDegree (x := x') (Z := y - Z) (c := 0) (by
    rw [mulVec_sub, z1Impl, ← subEqA (ad D.L ℂ x'), sub_mulVec, e2, z, sub_zero, sub_self, zero_smul])
  rw [zero_smul, add_zero] at cm
  have q : ad D.L ℂ (y - Z) * natDegreeNeEval_2 (ad D.L ℂ x') = ad D.L ℂ y * natDegreeNeEval_2 (ad D.L ℂ x') := by rw [subIdentity, sub_mul, (powEqMul_21 a' z1Impl).2.1, sub_zero]
  have q1Impl : natDegreeNeEval_2 (ad D.L ℂ x') * ad D.L ℂ (y - Z) = natDegreeNeEval_2 (ad D.L ℂ x') := (congrArg (· * _) s).trans (by
    rw [mul_assoc, mul_assoc, mulIdentity_483 cm, q, ← mul_assoc (natDegreeNeEval_2 _), p, ← s])
  have c2 : numberFieldHeight (colIdentity D.L ℂ) x (y - Z) := c1.tail (.inl (by
    rw [colIdentity, mulVec_sub, valueEqZero_5, ← congrArg (_ *ᵥ ·) z, mulVec_mulVec, ← q, ← mulIdentity_483 cm, q1Impl, z]; simp))
  obtain ⟨b, t'⟩ := traceIdentity_13 c2 a
  have q2Impl : ad D.L ℂ (y - Z) * natDegreeNeEval_2 (-ad D.L ℂ x') = -natDegreeNeEval_2 (-ad D.L ℂ x') := u.mul_left_cancel (by
    rw [← mul_assoc, neg_eq_iff_eq_neg.1 (mulIdentity_13 (L := D.L) (y - Z)).symm, neg_mul,
      mul_assoc, mul_neg, ← countableLeIntermediateField, ← mul_assoc, ← transpose_mul, q1Impl])
  rw [mulIdentity_483 cm] at q1Impl
  have q3Impl : ad D.L ℂ (y - Z) * ad D.L ℂ x' = ad D.L ℂ x' * ad D.L ℂ x' := by
    linear_combination (norm := noncomm_ring) q1Impl - q2Impl - mulIdentity_663 a' - mulIdentity_663 (valuationSubringInProof_2 a') -
      (ad D.L ℂ (y - Z) - ad D.L ℂ x') * subEqA (ad D.L ℂ x')
  refine injectiveLieAlgebra D.mem (sub_eq_zero.1 ?_ : ad D.L ℂ (y - Z) = ad D.L ℂ x') ▸ c2
  rw [← t'] at t
  unfold MvPolynomialIdealCondition at b a'
  generalize ad D.L ℂ (y - Z) = A, ad D.L ℂ x' = B at *
  have k2Impl : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by linear_combination (norm := noncomm_ring) -(2 * q3Impl + cm)
  have k3 : (A - B) * (A - B) ^ 2 = A - B := by
    rw [k2Impl]
    linear_combination (norm := noncomm_ring) b - a' - q3Impl * B - (cm + q3Impl) * A - B * (cm + q3Impl)
  have := traceEqRank_3 (A := (A - B) ^ 2) (by linear_combination (norm := noncomm_ring) (A - B) * k3)
  rw [congrArg trace k2Impl, trace_sub, t, sub_self, eq_comm, Nat.cast_eq_zero, rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at this
  rw [← k3, toLin'.injective (this.trans (map_zero _).symm), mul_zero]

theorem expMemSubmonoid (a : MatrixMvPolynomialCondition D.n ℂ) : exp (ad D.L ℂ a) ∈ submonoidInProof_4 D.L := by
  unfold submonoidInProof_4; exact Submonoid.subset_closure (Set.mem_range_self a)
theorem intermediateFieldEqTrdeg (a : MatrixMvPolynomialCondition D.n ℂ) : exp (ad D.L ℂ a) * exp (ad D.L ℂ (-a)) = 1 := by
  rw [matrixMapNegEq, ← Matrix.exp_add_of_commute _ _ (Commute.refl (ad D.L ℂ a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem colIdentityExp (a : MvPolynomialIdealCondition D.L x) (y : MatrixMvPolynomialCondition D.n ℂ) : numberFieldHeight (colIdentity D.L ℂ) x (exp (ad D.L ℂ y) *ᵥ x) := by
  obtain ⟨k, t, e, T, u⟩ := small (ad D.L ℂ y) (natDegreeNeEval_2 (ad D.L ℂ x))
  rw [← one_smul ℂ (ad D.L ℂ y), ← e, smul_assoc, Matrix.exp_nsmul]
  rw [← matrixMapSmulEq] at u ⊢
  have b := rangeEqExp (L := D.L) (t • y)
  have i := intermediateFieldEqTrdeg (t • y)
  generalize exp (ad D.L ℂ (t • y)) = g, exp (ad D.L ℂ (-(t • y))) = g' at *
  have c : numberFieldHeight (colIdentity D.L ℂ) x (g *ᵥ x) := topInProof a ((traceIdentity_88 b i).1 a) (traceIdentity_88 (x := x) b i).2.symm (S := g * T⁻¹.1) (by
    rw [show natDegreeNeEval_2 (ad D.L ℂ (g *ᵥ x)) = g * natDegreeNeEval_2 (ad D.L ℂ x) * g' by rw [← mulIdentity_483 (b x).symm, mul_assoc, i, mul_one]]
    have := mulIdentity_73 a
    generalize natDegreeNeEval_2 (ad D.L ℂ x) = π at u this
    linear_combination (norm := noncomm_ring) g * T⁻¹.1 * (u * π - this) * g' - g * T.inv_mul * π * g')
  induction k + 1 with
  | zero => rw [pow_zero, one_mulVec]; exact .refl
  | succ j i => rw [pow_succ', ← mulVec_mulVec]; exact c.trans (colIdentity_21 b i)
theorem withLpEqStar (m : g ∈ submonoidInProof_4 D.L) : MvPolynomialIsHomogeneousCondition D.L g ∧ (∃ g' ∈ submonoidInProof_4 D.L, g * g' = 1) ∧ ∀ x, MvPolynomialIdealCondition D.L x → numberFieldHeight (colIdentity D.L ℂ) x (g *ᵥ x) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨rangeEqExp a, ⟨_, expMemSubmonoid _, intermediateFieldEqTrdeg a⟩, fun x b => colIdentityExp b a⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one _⟩, fun x _ => (one_mulVec x).symm ▸ .refl⟩
  | mul g h _ _ a b =>
    obtain ⟨a1, ⟨g', a2, a3⟩, a4Impl⟩ := a
    obtain ⟨b1Impl, ⟨h', b2Impl, b3Impl⟩, b4Impl⟩ := b
    exact ⟨a1.mul b1Impl, ⟨_, mul_mem b2Impl a2, by rw [mul_assoc, ← mul_assoc h, b3Impl, one_mul, a3]⟩, fun x c =>
      mulVec_mulVec x g h ▸ (a4Impl x c).trans (colIdentity_21 a1 (b4Impl x c))⟩
theorem comapIdentityEqOfRealHom (y : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℂ (comapIdentity y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext i j; simp [ad, comapIdentity, Matrix.sum_apply]
theorem rootSmulPow {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ pts D.L) : MvPolynomialIdealCondition D.L (evalGtIdentity y) := by
  rw [MvPolynomialIdealCondition, evalGtIdentity, matrixMapSmulEq, _root_.smul_pow, comapIdentityEqOfRealHom, ← map_pow, m.1, map_neg, smul_neg, ← neg_smul, Odd.neg_pow (by decide), neg_neg,
    Complex.I_pow_three]

theorem normedSpaceEqExp_2 (hc : Lie.PtsBijOnCondition) : SubmonoidColIdentityCondition := fun D => ⟨fun g m => let ⟨a, ⟨_, b, c⟩, d⟩ := withLpEqStar m
  ⟨⟨.of_mul_eq_one _ c, a⟩, (inv_eq_right_inv c).symm ▸ b, d⟩, fun y m => ⟨rootSmulPow (connectedComponentIn_subset _ _ m), by
    obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y m
    convert colIdentityExp (rootSmulPow D.mem) (comapIdentity Y) using 1
    open scoped Matrix.Norms.Operator in
    rw [evalGtIdentity, evalGtIdentity, mulVec_smul, comapIdentityEqOfRealHom, ← show _ = exp (Complex.ofRealHom.mapMatrix (ad D.L ℝ Y)) from
      NormedSpace.map_exp _ (continuous_id.matrix_map Complex.continuous_ofReal) _]
    exact congrArg _ (funext fun i => Complex.ofRealHom.map_mulVec _ _ i)⟩, fun _ _ c => ⟨derivationInProof_5 c, fun a => (traceIdentity_13 c a).1⟩⟩

theorem tor (u : P' * P = 1) {b c : MatrixMvPolynomialCondition D.n ℂ} (a : MvPolynomialIsHomogeneousCondition D.L (P * diagonal b * P')) (r : ∀ i j l, b i * b j = b l → c i + c j = c l) :
    ∃ h, P * diagonal c * P' = ad D.L ℂ h := by
  have k : ∀ (c : MatrixMvPolynomialCondition D.n ℂ) i, (P * diagonal c * P') *ᵥ P *ᵥ Pi.single i 1 = c i • P *ᵥ Pi.single i 1 := fun c i => by
    rw [mulVec_mulVec, mul_assoc, u, mul_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul']; rfl
  have k' : ∀ c w : MatrixMvPolynomialCondition D.n ℂ, P' *ᵥ (P * diagonal c * P') *ᵥ w = fun l => c l * (P' *ᵥ w) l := fun c w => by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; exact funext (mulVec_diagonal _ _)
  refine existsIsUnitTraceLinearMap D.mem fun x => ?_
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ u) x
  refine LinearMap.congr_fun (f := matrixInProof_14 D.L ℂ ∘ₗ mulVecLin _ ∘ₗ mulVecLin P) (g := (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ
    matrixInProof_14 D.L ℂ ∘ₗ mulVecLin P) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ((IsUnit.of_mul_eq_one_right _ u).mul_right_cancel
      (toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))) x
  change (ad D.L ℂ (_ *ᵥ P *ᵥ Pi.single i 1) * P) *ᵥ Pi.single j 1 =
    ((_ * ad D.L ℂ (P *ᵥ Pi.single i 1) - ad D.L ℂ (P *ᵥ Pi.single i 1) * _) * P) *ᵥ Pi.single j 1
  have e := congrArg (P' *ᵥ ·) (a.colIdentity (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1))
  simp only [k, k', matrixMapSmulEq, smul_mulVec, mulVec_smul] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec _ _ P, sub_mulVec, ← mulVec_mulVec _ _ (ad _ _ _), ← mulVec_mulVec _ (ad _ _ _), k, k, matrixMapSmulEq,
    smul_mulVec, mulVec_smul, eq_sub_iff_add_eq, ← add_smul]
  refine mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ u) ((mulVec_smul _ _ _).trans (.trans (funext fun l => ?_) (k' _ _).symm))
  exact mul_eq_mul_right_iff.2 ((mul_eq_mul_right_iff.1 (show b i * b j * _ = b l * _ by
    linear_combination (norm := skip) -congrFun e l; simp; ring)).imp_left (r i j l))

theorem fromColsGt_2 (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) : SubmonoidInrGtCondition := fun D g a t => by
  obtain ⟨s, e, -, -, b, c, -, d, rfl, f, -⟩ := matrixMvPolynomial _ D.L ℂ (detNeZero D.mem) g a
  refine mul_mem ?_ (isNilpotentEqExp d ▸ expMemSubmonoid e)
  obtain ⟨P, P', v, u, rfl, -⟩ := mulEqDiagonal_5 (A := s) (PerfectField.separable_iff_squarefree.2 c.minpoly_squarefree)
    (by rw [minpoly_toLin', minpoly.aeval])
  have v0 : ∀ i, v i ≠ 0 := fun i z => spectrum.zero_notMem ℂ b.1 ((spectrumEqRange u v).ge ⟨i, z⟩)
  have cm : Commute (P * diagonal v * P') (IsNilpotent.exp (ad D.L ℂ e) - 1) := .sub_right (isNilpotentEqExp d ▸ Commute.exp_right
    (show Commute _ _ from (b.2 e).trans (by rw [f]))) (.one_right _)
  obtain ⟨w, w1Impl, w2Impl⟩ := logLeNatAbs (fun i => .mk0 _ (v0 i)) fun z m => t z (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩ k
    refine (spectrumEqRange u v).ge ⟨i, rfl⟩ (spectrum.mem_resolventSet_iff.2 ?_)
    have := ((Commute.refl _).mul_left cm.symm).add_right (.refl _)
    rw [← mul_one_add, add_sub_cancel] at this
    convert (cm.isNilpotent_mul_left d.isNilpotent_exp_sub_one).isUnit_add_left_of_commute k (.sub_right
      (Algebra.commute_algebraMap_right _ _) this) using 1
    simp [mul_sub]) m)
  obtain ⟨h, k⟩ := tor u b.2 fun i j l k => w2Impl i j l (Units.ext k)
  exact (congrArg exp k).symm.trans ((expEqDiagonal u w).trans (congrArg (P * diagonal · * P') (funext w1Impl))) ▸ expMemSubmonoid h

end PureShimura.FlipClosedCondition.K
