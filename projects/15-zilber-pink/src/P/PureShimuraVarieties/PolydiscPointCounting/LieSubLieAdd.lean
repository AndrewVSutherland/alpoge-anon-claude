import P.PureShimuraVarieties.HermitianSymmetricDomains.LieAddLieSkew
import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.HermitianSymmetricDomains.SemiconjByMulVecMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.EvalSubmoduleCondition
open PureShimura PureShimura.Dt PureShimura.L Matrix Complex Filter Topology
open PureShimura.N.A (AddSubgroupIsOpenDifferentiableOn matrixInProof_56)
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.N.endInProof (mvPolynomialIff matrixGtEval detNeSingle idealIdentity_4)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt rootMultiplicityEqD)
open PureShimura.AutomorphicForms.Y (epsilonEpsilonSpec epsilonSpecOfReal matrixEqExp trdegIdentity mulIdentity_6 oneIdentity_12 yIdentity_3 grw ofRealEqComapIdentity_3 coeffEqZero)
open scoped PureShimura.N.endInProof
variable {D : Dt} {x y e h f a b a' b' : MatrixMvPolynomialCondition D.n ℝ} {t : ℝ}

abbrev Q (y : MatrixMvPolynomialCondition D.n ℝ) := matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y)
theorem c3Impl {A : FlipCondition D.n ℝ} (m : ad D.L ℝ y ^ 3 = A) (u : MatrixMvPolynomialCondition D.n ℝ) : ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = A *ᵥ u := by
  rw [← m, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
theorem mvPolynomialEqAeval (m : y ∈ pts D.L) : Pt (mvPolynomialIff D) (matrixGtEval D y) y := { detNeSingle m with
  polynomialMvPolynomial := fun u => by
    show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = u + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ u
    rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  cbImpl := fun u => (c3Impl m.1 u).trans (neg_mulVec _ _) }
theorem t3Impl (T : ConstVarSaturationData e h f) : SpanBoundArithmeticActionCondition e h f := ⟨fun u => (c3Impl T.1 u).trans (zero_mulVec u), T.2.1, T.2.2.1, T.2.2.2.trans (neg_smul _ _).symm⟩
theorem q1Impl (m : y ∈ pts D.L) (u : MatrixMvPolynomialCondition D.n ℝ) : Q y ⁅y, u⁆ ⁅y, u⁆ ≤ Q y u u := by
  have P := mvPolynomialEqAeval m
  have := P.valueNonneg_12 (u + ⁅y, ⁅y, u⁆⁆)
  simp only [map_add, LinearMap.add_apply, P.q2Impl, P.matrixIdentity_134 ⁅y, ⁅y, u⁆⁆ u] at this
  linarith [P.evalEqFderivGt u ⁅y, u⁆, P.evalEqFderivGt ⁅y, u⁆ u, P.fderivIdentity y u ⁅y, u⁆]
theorem coeSmulMapSmulEq (m : y ∈ pts D.L) (u v : MatrixMvPolynomialCondition D.n ℝ) : Q y (u - v) (u - v) ≤ 2 * (Q y u u + Q y v v) ∧ 2 * Q y u v ≤ Q y u u + Q y v v := by
  have a := (mvPolynomialEqAeval m).valueNonneg_12 (u + v)
  have b := (mvPolynomialEqAeval m).valueNonneg_12 (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, (mvPolynomialEqAeval m).matrixIdentity_134 v u] at a b ⊢
  constructor <;> linarith

def ofRealIdentity (a b : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℂ := comapIdentity a + I • comapIdentity b
theorem xIdentity_62 (v : MatrixMvPolynomialCondition D.n ℂ) : ∃ a b, v = ofRealIdentity a b := ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => by simp [ofRealIdentity, comapIdentity, mul_comm I]⟩
theorem comapIdentityIdentity_71 : comapIdentity a = ofRealIdentity a 0 := funext fun i => by simp [ofRealIdentity, comapIdentity]
theorem injectiveInProof_51 (k : ofRealIdentity a b = ofRealIdentity a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa [ofRealIdentity, comapIdentity] using congrArg re (congrFun k i), funext fun i => by simpa [ofRealIdentity, comapIdentity] using congrArg im (congrFun k i)⟩
theorem comapIdentityOfRealEq : I • ofRealIdentity a b = ofRealIdentity (-b) a := funext fun i => by apply Complex.ext <;> simp [ofRealIdentity, comapIdentity]
theorem ofRealIdentity_34 (M : FlipCondition D.n ℝ) : M.map ofReal *ᵥ ofRealIdentity a b = ofRealIdentity (M *ᵥ a) (M *ᵥ b) := by rw [ofRealIdentity, mulVec_add, mulVec_smul, ofRealEqComapIdentity_3, ofRealEqComapIdentity_3, ofRealIdentity]
theorem arithmeticActionIdentity_77 : ad D.L ℂ (comapIdentity y) *ᵥ ofRealIdentity a b = ofRealIdentity ⁅y, a⁆ ⁅y, b⁆ := by rw [comapIdentityEqOfRealHom, ofRealIdentity_34]; rfl
theorem starEqAdd : (star (ofRealIdentity a b) ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ ofRealIdentity a' b').re = Q y a a' + Q y b b' := by
  rw [ofRealIdentity_34, idealIdentity_4, idealIdentity_4]
  generalize D.summableGtExp y *ᵥ a' = c, D.summableGtExp y *ᵥ b' = d
  simp [dotProduct, ofRealIdentity, comapIdentity, Finset.sum_add_distrib]
theorem comapIdentityIdentity_19 : isSaturatedComapDistinct D y (comapIdentity a) = Q y a a := by rw [comapIdentityIdentity_71, isSaturatedComapDistinct, starEqAdd]; simp
theorem subIdentity_290 (m : y ∈ pts D.L) : D.pm y *ᵥ ofRealIdentity a b = ofRealIdentity ((-2⁻¹ : ℝ) • ⁅y, ⁅y, a - ⁅y, b⁆⁆⁆) ((2⁻¹ : ℝ) • ⁅y, a - ⁅y, b⁆⁆) := by
  rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Dt.ofRealIdentity_2, arithmeticActionIdentity_77, arithmeticActionIdentity_77, lie_sub, lie_sub, (mvPolynomialEqAeval m).cbImpl]
  generalize ⁅y, ⁅y, a⁆⁆ = p, ⁅y, ⁅y, b⁆⁆ = q
  generalize ⁅y, a⁆ = r, ⁅y, b⁆ = s
  funext i
  apply Complex.ext <;> simp [ofRealIdentity, comapIdentity] <;> ring
theorem subIdentity_266 (m : y ∈ pts D.L) : isSaturatedComapDistinct D y (D.pm y *ᵥ ofRealIdentity a b) = Q y ⁅y, a - ⁅y, b⁆⁆ ⁅y, a - ⁅y, b⁆⁆ / 2 := by
  rw [subIdentity_290 m, isSaturatedComapDistinct, starEqAdd]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (mvPolynomialEqAeval m).q2Impl]
  ring
theorem comapIdentityEqPow : D.e2 ((I * t) • comapIdentity e) *ᵥ ofRealIdentity a b =
    ofRealIdentity (a - (t ^ 2 / 2) • ⁅e, ⁅e, a⁆⁆ - t • ⁅e, b⁆) (b + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, b⁆⁆) := by
  simp only [Dt.e2, matrixMapSmulEq, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, arithmeticActionIdentity_77]
  generalize ⁅e, ⁅e, a⁆⁆ = p, ⁅e, ⁅e, b⁆⁆ = q
  generalize ⁅e, a⁆ = r, ⁅e, b⁆ = s
  funext i
  apply Complex.ext <;> simp [ofRealIdentity, comapIdentity] <;> ring
theorem polynomialEqMatrix (m : y ∈ pts D.L) (r w : MatrixMvPolynomialCondition D.n ℂ) : ‖star r ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ w‖ ≤ (isSaturatedComapDistinct D y r + isSaturatedComapDistinct D y w) / 2 := by
  obtain ⟨c, c1, k⟩ := exists_norm_eq_mul_self (star r ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ w)
  have g : isSaturatedComapDistinct D y (c • w) = isSaturatedComapDistinct D y w := by
    rw [isSaturatedComapDistinct, isSaturatedComapDistinct, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', c1]; simp
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul] at k
  obtain ⟨a, b, rfl⟩ := xIdentity_62 r
  obtain ⟨a', b', s⟩ := xIdentity_62 (c • w)
  rw [← g, ← ofReal_re ‖_‖, k, s, isSaturatedComapDistinct, isSaturatedComapDistinct, starEqAdd, starEqAdd, starEqAdd]
  linarith [(coeSmulMapSmulEq m a a').2, (coeSmulMapSmulEq m b b').2]

theorem subgroupEquiv_2 (c : ad D.L ℝ e ^ 3 = 0) (z : ℂ) : IsUnitCondition D (D.e2 (z • comapIdentity e)) ∧ ∀ z', D.e2 ((z + z') • comapIdentity e) = D.e2 (z • comapIdentity e) * D.e2 (z' • comapIdentity e) := by
  have k : ad D.L ℂ (comapIdentity e) ^ 3 = 0 := by
    rw [comapIdentityEqOfRealHom]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [c, map_zero])
  refine ⟨(comapIdentityConnectedComponentIn D).1 _ (by rw [matrixMapSmulEq, smul_pow, k, smul_zero]), fun z' => ?_⟩
  rw [add_smul, Dt.e2, addIdentity_2]
  rw [pow_three'] at k
  exact addEqMul_5 (by simp [matrixMapSmulEq, smul_comm z]) (by simp [matrixMapSmulEq, k]) (by simp [matrixMapSmulEq, k])
def valuationLtIsAlgebraic (e : MatrixMvPolynomialCondition D.n ℝ) (s : ℝ) : FlipCondition D.n ℝ := 1 + s • ad D.L ℝ e + (s ^ 2 / 2) • (ad D.L ℝ e * ad D.L ℝ e)
theorem comapIdentityEqOfReal_4 (s : ℝ) : D.e2 ((s : ℂ) • comapIdentity e) = (valuationLtIsAlgebraic e s).map ofReal := by
  rw [Dt.e2, matrixMapSmulEq, comapIdentityEqOfRealHom, smul_pow, pow_two (Matrix.map _ _)]
  ext i j
  simp [valuationLtIsAlgebraic, mul_apply, one_apply, apply_ite]
  ring
theorem isUnitIffNeZeroNeZeroEq {g : FlipCondition D.n ℝ} (k : IsUnitCondition D (g.map ofReal)) : (∀ u v : MatrixMvPolynomialCondition D.n ℝ, ⁅g *ᵥ u, g *ᵥ v⁆ = g *ᵥ ⁅u, v⁆) ∧
    ∀ y u v, Q (g *ᵥ y) (g *ᵥ u) (g *ᵥ v) = Q y u v := by
  have j : IsUnitCondition D g := ⟨isUnit_iff_ne_zero.2 fun z => k.1.ne_zero ((ofRealHom.map_det g).symm.trans (by rw [z, map_zero])), fun u =>
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (Eq.trans
      (by have := k.2 (comapIdentity u); simp only [ofRealEqComapIdentity_3, comapIdentityEqOfRealHom] at this; exact this) (Matrix.map_mul (f := ofRealHom)).symm))⟩
  refine ⟨fun u v => (MvPolynomialIsHomogeneousCondition.colIdentity j.2 u v).symm, fun y u v => ?_⟩
  rw [idealIdentity_4, idealIdentity_4, AutomorphicForms.P.matrixIdentity_77 j, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec v,
    nonsing_inv_mul _ j.1, one_mulVec, one_mulVec]
theorem algebraicIndependentEqZero {g : FlipCondition D.n ℂ} (hx : x ∈ D.X) (k : IsUnitCondition D g) (T : ComapIdentitySubmoduleCondition D g x y) (v : MatrixMvPolynomialCondition D.n ℂ) : (D.pm x *ᵥ v = 0 → D.pm y *ᵥ g *ᵥ v = 0) ∧
    (D.ofRealIdentity_2 x *ᵥ v = I • v → D.ofRealIdentity_2 y *ᵥ g *ᵥ v = I • g *ᵥ v) := by
  have i := mul_nonsing_inv g k.1
  have u : mvPolynomialInProof_6 D.L (comapIdentity y) (comapIdentity y - g *ᵥ comapIdentity x) := by have := T.2; rwa [comapIdentityIdentity_2] at this
  have subIffAsIdeal := comapIdentity_5 (yMemPts T.1)
  refine ⟨fun z => ?_, fun z => (iffMvPolynomialComapIdentity (yMemPts T.1)).1 ?_⟩
  · rw [comapIdentityIdentity_5, ← (linearMapIff subIffAsIdeal (u.rel subIffAsIdeal)).1, MvPolynomialIsHomogeneousCondition.homogeneousComponentEqBind k.2 i, mulIdentity_148 (mul_eq_one_comm.1 i), ← comapIdentityIdentity_5 D x, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec v, mul_eq_one_comm.1 i, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, mulVec_zero]
  · rw [← iffMvPolynomialComapIdentity (yMemPts hx)] at z
    rw [comapIdentityIdentity_2] at z ⊢
    exact (u.statement_eq_proof_type subIffAsIdeal (MvPolynomialIsHomogeneousCondition.cbImpl k.2 i (comapIdentity_5 (yMemPts hx))) _).2 (MvPolynomialIsHomogeneousCondition.up k.2 i z)

theorem matrixIdentity_203 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

theorem comapIdentityLeMul (rangeLeStar : N.NumberFieldSubmoduleCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) {R : ℝ} (intermediateFieldFrame : 0 ≤ R) (c : ad D.L ℝ e ^ 3 = 0) (p : ElimInrCondition_2 e) (t0 : 0 ≤ t) (hx : x ∈ D.X)
    (k : ∀ y ∈ D.X, ∀ v, isSaturatedComapDistinct D D.y₀ (D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ v) ≤ R * isSaturatedComapDistinct D y (D.pm y *ᵥ v))
    (T : D.subringInProof_7 ((I * t) • comapIdentity e) x D.y₀) (v : MatrixMvPolynomialCondition D.n ℂ) : isSaturatedComapDistinct D D.y₀ (D.pm D.y₀ *ᵥ D.e2 ((I * t) • comapIdentity e) *ᵥ v) ≤ R * isSaturatedComapDistinct D x v := by
  generalize hr : D.pm D.y₀ *ᵥ D.e2 ((I * t) • comapIdentity e) *ᵥ v = r
  have m0 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ}, z ∈ 𝓡 → submonoidInProof_3 𝓡 fun q => D.e2 ((z q * t) • comapIdentity e) := fun {_ 𝓡 _} z =>
    ElimSubmonoidCondition.e2 fun i => mul_mem (mul_mem z (𝓡.algebraMap_mem t)) (𝓡.algebraMap_mem (e i))
  have m1 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ} {ξ : X → MatrixMvPolynomialCondition D.n ℂ}, z ∈ 𝓡 → ElimSubmonoidCondition 𝓡 ξ → (fun q => star r ⬝ᵥ
      (D.summableGtExp D.y₀).map ofReal *ᵥ D.pm D.y₀ *ᵥ D.e2 (-ξ q) *ᵥ D.e2 ((z q * t) • comapIdentity e) *ᵥ v) ∈ 𝓡 := fun z ξ =>
    rootMultiplicityEqD (ElimSubmonoidCondition.const _) ((submonoidInProof_3.const _).valuationStrictBound ((submonoidInProof_3.const _).valuationStrictBound (ξ.existsCharZeroIsAlgClosed.e2.valuationStrictBound ((m0 z).valuationStrictBound (ElimSubmonoidCondition.const v)))))
  have o : ∀ z : ℂ, 0 ≤ z.im → ComapIdentitySubmoduleCondition D _ x (epsilonEpsilonSpec x (D.e2 ((z * t) • comapIdentity e))) := fun z i => epsilonSpecOfReal (p _ (by simpa using mul_nonneg i t0) x hx)
  obtain ⟨B, hB⟩ := (ch D).2.1.exists_norm_le
  obtain ⟨C, j, -, g⟩ := m1 (𝓡 := grw (fun q : {z : ℂ // 0 ≤ z.im} => 1 + ‖q.1‖) fun q => le_add_of_nonneg_right (norm_nonneg _))
    (z := (·.1)) (ξ := fun q => D.co D.y₀ (epsilonEpsilonSpec x (D.e2 ((q.1 * t) • comapIdentity e)))) ⟨1, 1, one_pos.le, fun q => by simp⟩ fun i =>
      ⟨|B|, 0, abs_nonneg B, fun q => (norm_le_pi_norm _ i).trans ((hB _ ⟨_, (o _ q.2).1, rfl⟩).trans (by simp [le_abs_self]))⟩
  have := matrixIdentity_203 (M := (isSaturatedComapDistinct D D.y₀ r + R * isSaturatedComapDistinct D x v) / 2) (fun z i => AnalyticAt.differentiableAt (m1 (𝓡 := subalgebraInProof_14 z) analyticAt_id
    (subalgebraIffAnalyticAt.2 (matrixEqExp comapIdentityConnectedComponentIn rangeLeStar hx (m0 analyticAt_id) (fun q => (subgroupEquiv_2 c _).1) (o z i)).2.2))) (fun z i => g ⟨z, i⟩) fun s =>
      (polynomialEqMatrix D.mem _ _).trans (by
        have u := o s (ofReal_im s).ge
        refine div_le_div_of_nonneg_right (add_le_add_right ((k _ u.1 _).trans (mul_le_mul_of_nonneg_left ?_ intermediateFieldFrame)) _) two_pos.le
        have w := (subgroupEquiv_2 c (s * t)).1
        obtain ⟨a, b, rfl⟩ := xIdentity_62 v
        rw [id, ← ofReal_mul, comapIdentityEqOfReal_4] at *
        rw [ofRealIdentity_34, subIdentity_266 (yMemPts u.1), yIdentity_3 u, (isUnitIffNeZeroNeZeroEq w).1, ← mulVec_sub, (isUnitIffNeZeroNeZeroEq w).1, (isUnitIffNeZeroNeZeroEq w).2, isSaturatedComapDistinct, starEqAdd, lie_sub]
        linarith [(coeSmulMapSmulEq (yMemPts hx) ⁅x, a⁆ ⁅x, ⁅x, b⁆⁆).1, q1Impl (yMemPts hx) a, q1Impl (yMemPts hx) b, (mvPolynomialEqAeval (yMemPts hx)).q2Impl b])
  rw [id, trdegIdentity comapIdentityConnectedComponentIn hx (subgroupEquiv_2 c _).1 T, coeffEqZero, neg_zero, oneIdentity_12, one_mulVec, hr] at this
  have z : isSaturatedComapDistinct D D.y₀ r ≤ _ := (re_le_norm _).trans this
  linarith

theorem k1Impl (rangeLeStar : N.NumberFieldSubmoduleCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) : submoduleMatrix_9 := fun D R e G c p t t0 x hx y T => by
  have X := connectedComponentInEqPtsEq T.1
  refine ⟨comapIdentityLeMul (D := ⟨D.n, D.L, y, yMemPts T.1⟩) rangeLeStar ch R.cast_nonneg c (fun w i z m => (p w i z (X.le m)).imp fun _ k => ⟨X.ge k.1, k.2⟩) t0
    (X.ge hx) (fun z m => G.injectivePolynomial z (X.le m) y T.1) ⟨X.ge T.1, T.2⟩, ?_⟩
  rcases t0.eq_or_lt with rfl | t1
  · simp
  have o : ∀ z ∈ Metric.ball (0 : ℂ) t, ComapIdentitySubmoduleCondition D _ y (epsilonEpsilonSpec y (D.e2 (z • comapIdentity e))) := fun z i => epsilonSpecOfReal ((p (z + I * t) (by
    have := (abs_le.1 (abs_im_le_norm z)).1
    rw [mem_ball_zero_iff] at i
    simp; linarith) x hx).imp fun _ k => (mulIdentity_6 comapIdentityConnectedComponentIn hx (subgroupEquiv_2 c _).1 T (subgroupEquiv_2 c _).1).2 (by rwa [← (subgroupEquiv_2 c _).2]))
  have s := G.subringInProof_42 _ 0 t (fun z i => (o z i).1) fun z i => (matrixEqExp comapIdentityConnectedComponentIn rangeLeStar T.1
    (ElimSubmonoidCondition.e2 fun j => mul_mem (S := Subalgebra ℂ (ℂ → ℂ)) analyticAt_id ((subalgebraInProof_14 z).algebraMap_mem (e j))) (fun q => (subgroupEquiv_2 c _).1) (o z i)).2.2
  have k : ∀ s : ℝ, |s| = t / 2 → ∀ v, Q y (valuationLtIsAlgebraic e s *ᵥ v) (valuationLtIsAlgebraic e s *ᵥ v) ≤ 2 ^ R * Q y v v := fun r i v => by
    have m : (r : ℂ) ∈ Metric.ball (0 : ℂ) t := by simp [i, t1]
    have u := o r m
    have w := (subgroupEquiv_2 c r).1
    have := (s r m (valuationLtIsAlgebraic e r *ᵥ v)).2
    rw [comapIdentityEqOfReal_4] at u w this
    rwa [yIdentity_3 u, zero_smul, oneIdentity_12, trdegIdentity comapIdentityConnectedComponentIn T.1 N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec (N.AddEqOfEqSubTransposePowTheory.grindInProof T.1), ← idealIdentity_4, ← idealIdentity_4, (isUnitIffNeZeroNeZeroEq w).2, sub_zero,
      norm_real, Real.norm_eq_abs, i, sub_half, div_div_cancel₀ t1.ne'] at this
  have := hsbImpl (detNeSingle (yMemPts T.1)) (u := t • e) (B := 4 * 2 ^ R) fun v => by
    rw [show ⁅t • e, v⁆ = valuationLtIsAlgebraic e (t / 2) *ᵥ v - valuationLtIsAlgebraic e (-(t / 2)) *ᵥ v by
      rw [← sub_mulVec]; exact congrArg (· *ᵥ v) (by rw [matrixMapSmulEq, valuationLtIsAlgebraic, valuationLtIsAlgebraic]; module)]
    linarith [(coeSmulMapSmulEq (yMemPts T.1) (valuationLtIsAlgebraic e (t / 2) *ᵥ v) (valuationLtIsAlgebraic e (-(t / 2)) *ᵥ v)).1, k _ (abs_of_pos (half_pos t1)) v,
      k _ ((abs_neg _).trans (abs_of_pos (half_pos t1))) v]
  have n : D.n * (4 * 2 ^ R) ≤ A 1 R := by
    have b : 65536 ≤ R := G.smImpl.1
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 2 * (4 * 2) ≤ R by omega) R).trans (ValInvImpTheory.mulEqDiagonal R))
    rw [mul_pow, mul_pow]
    exact Nat.mul_le_mul (G.smImpl.2.1.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4))
  rw [Module.finrank_fin_fun, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, ← comapIdentityIdentity_19] at this
  exact this.trans (by exact_mod_cast n)

theorem infinitePlaceLeLogHeight {n : ℕ} {φ : Fin n → ℝ} {B R : ℝ} (l : n ≤ R) (constantZeroImpl : 0 ≤ B) (k : ∀ i, |φ i| ≤ B) : |∑ i, φ i| ≤ R * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => k i).trans (by simp; gcongr))
theorem smImpl {R : ℕ} (s : MatrixDerivationCondition D.L R) (a : MatrixMvPolynomialCondition D.n ℝ) : (∀ b : MatrixMvPolynomialCondition D.n ℝ, ‖ad D.L ℝ a *ᵥ b‖ ≤ R ^ 3 * (‖a‖ * ‖b‖)) ∧
    ∀ b, |a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ b| ≤ R ^ 6 * (‖a‖ * ‖b‖) := by
  have l : (D.n : ℝ) ≤ R := by exact_mod_cast s.1
  have k : ∀ (a : MatrixMvPolynomialCondition D.n ℝ) i j, |ad D.L ℝ a i j| ≤ R * (‖a‖ * R) := fun a i j => by
    rw [ad, Matrix.sum_apply]
    exact infinitePlaceLeLogHeight l (by positivity) fun m => (abs_mul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm a m) (by rw [map_apply]; exact_mod_cast s.2 m i j) (abs_nonneg _) (norm_nonneg _))
  refine ⟨fun b => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (infinitePlaceLeLogHeight l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (norm_le_pi_norm b j) (abs_nonneg _) (by positivity))).trans_eq (by ring), fun b => ?_⟩
  rw [traceIdentity]
  exact (infinitePlaceLeLogHeight l (by positivity) fun i => infinitePlaceLeLogHeight l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (k b j i) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem intermediateFieldBound : matrixInProof_59 := fun D R e h f y t B s m T ne _ existsNumberFieldFinrank t0 k l w a => by
  have b : 65536 ≤ R := B
  have r : (2 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num) b
  have finsuppAntidiagIffDegree : ∀ {i j : ℕ}, i ≤ j → (R : ℝ) ^ i ≤ R ^ j := pow_le_pow_right₀ (by linarith)
  have n : 200 * (R ^ 4) ^ 10 ≤ iteratedTower 4 R := by
    have i : ∀ z : ℕ, z ≤ 2 ^ z := fun _ => Nat.lt_two_pow_self.le
    calc _ ≤ R ^ 41 := by rw [← pow_mul, pow_succ' R 40]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ R) ^ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (i R) R)
      _ ≤ 2 ^ (2 ^ R * 2 ^ R) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (i R) (i R))
      _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ R := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ((Nat.mul_le_pow (by norm_num) R).trans (i _)))
  have o : ∀ {e : MatrixMvPolynomialCondition D.n ℝ}, ‖e‖ ≤ R → ∀ u : MatrixMvPolynomialCondition D.n ℝ, ‖ad D.L ℝ e *ᵥ u‖ ≤ R ^ 4 * ‖u‖ := fun ne u =>
    ((smImpl s _).1 u).trans (by rw [pow_succ _ 3, mul_assoc]; gcongr)
  rw [comapIdentityIdentity_19]
  refine (powBoundInProof_510 (mvPolynomialEqAeval m) (t3Impl T) (normSeminorm ℝ _) (c := R ^ 4) (one_le_pow₀ (by linarith)) t0
    (fun a b => ((smImpl s a).1 b).trans (mul_le_mul_of_nonneg_right (finsuppAntidiagIffDegree (by norm_num)) (by positivity))) (fun a => ?_) ?_ (o ne) (o existsNumberFieldFinrank)
    (fun u z i => ?_) l a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) (sq_nonneg _))
  · refine ((neg_le_abs _).trans ((smImpl s a).2 a)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (finsuppAntidiagIffDegree (by norm_num)) (sq_nonneg _)
  · refine (hsbImpl (detNeSingle m) (B := 1) fun v => (q1Impl m v).trans_eq (one_mul _).symm).trans ?_
    rw [Module.finrank_fin_fun, mul_one, ← pow_mul]
    exact le_trans (by exact_mod_cast s.1) (le_self_pow₀ (by linarith) (by norm_num))
  · have := k (comapIdentity u)
    rw [show ‖comapIdentity u‖ = ‖u‖ by simp [comapIdentity, Pi.norm_def], comapIdentityIdentity_71 (a := u), comapIdentityEqPow, subIdentity_266 m] at this
    simp only [lie_zero, smul_zero, sub_zero, zero_add, ← i] at this
    rw [mul_pow, ← pow_mul]
    exact (show _ ≤ (2 * R : ℝ) * ‖u‖ ^ 2 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by nlinarith) (finsuppAntidiagIffDegree (i := 2) (by norm_num))) (sq_nonneg _))

theorem fixedFieldMemIcc (k1Impl : submoduleMatrix_9) (g : ClosedConditionSubmoduleCondition_2) (T : ConstVarSaturationData e h f) (p : ElimInrCondition_2 e) (hx : x ∈ D.X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ y,
    D.subringInProof_7 ((I * t) • comapIdentity e) x y → ∀ l w, DetSubmoduleCondition h l w → Q y w w * (1 + t) ^ l ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨_, g⟩ := g D
  obtain ⟨R₀, G₀, -⟩ := g.exists
  have u := fun z : ℝ => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  obtain ⟨R, ⟨G, -⟩, i, j, k, l⟩ := (g.and ((u ‖e‖).and ((u ‖h‖).and ((u ‖f‖).and (u (R₀ * ∑ i, ∑ j, |D.summableGtExp x i j|)))))).exists
  refine ⟨_, Nat.cast_nonneg _, fun t t0 y z m w a => comapIdentityIdentity_19 (y := y) ▸ intermediateFieldBound D R e h f y t G.smImpl.1 G.smImpl.2 (yMemPts z.1) T i j k t0 (fun v =>
    ((k1Impl D R₀ e G₀ T.1 p t t0 x hx y z).1 v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _)))) m w a⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans (norm_sum_le_of_le _ fun i _ => ?_)) R₀.cast_nonneg
  rw [norm_mul, pow_two, mul_left_comm, Finset.sum_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm v i) ((norm_sum_le Finset.univ fun j => (D.summableGtExp x i j : ℂ) * v j).trans (Finset.sum_le_sum fun j _ => by
    simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))) (norm_nonneg _) (norm_nonneg _)

theorem aevalIdentity_45 (k1Impl : submoduleMatrix_9) (g : ClosedConditionSubmoduleCondition_2) : subgroupSubalgebra := fun D e h f T p x hx => by
  obtain ⟨C, C0, o⟩ := fixedFieldMemIcc k1Impl g T p hx
  have w1Impl : ∀ {u}, DetSubmoduleCondition h 1 u ↔ ⁅h, u⁆ = (1 : ℝ) • u := by simp only [DetSubmoduleCondition, Int.cast_one]; rfl
  have w2Impl : ∀ {u}, DetSubmoduleCondition h 2 u ↔ ⁅h, u⁆ = (2 : ℝ) • u := by simp only [DetSubmoduleCondition, Int.cast_ofNat]; rfl
  have T' := t3Impl T
  obtain ⟨u, v, c, u1, v1, c1, k⟩ := (mvPolynomialEqAeval (yMemPts hx)).star T' fun a m w i j n ε ε0 => by
    have t0 : 0 ≤ C * ‖w‖ ^ 2 / ε := by positivity
    obtain ⟨y, z⟩ := p (I * (C * ‖w‖ ^ 2 / ε : ℝ)) (by rwa [I_mul_im, ofReal_re]) x hx
    have b := o _ t0 y z 1 w (w1Impl.2 n)
    have d := (algebraicIndependentEqZero hx (subgroupEquiv_2 T.1 _).1 z (ofRealIdentity a m)).2 (by rw [Dt.ofRealIdentity_2, arithmeticActionIdentity_77, comapIdentityOfRealEq, i, j])
    rw [comapIdentityEqPow, Dt.ofRealIdentity_2, arithmeticActionIdentity_77, comapIdentityOfRealEq] at d
    refine ⟨C * ‖w‖ ^ 2 / ε, _, detNeSingle (yMemPts z.1), le_of_mul_le_mul_right (a := 1 + C * ‖w‖ ^ 2 / ε) ?_ (by linarith), ?_⟩
    · rw [zpow_one] at b
      rw [mul_add ε, mul_div_cancel₀ _ ε0.ne']
      linarith
    · rw [(mvPolynomialEqAeval (yMemPts z.1)).polynomialMvPolynomial, (injectiveInProof_51 d).2, (injectiveInProof_51 d).1]; module
  refine ⟨u, v, w1Impl.2 u1, w2Impl.2 v1, fun z y z1Impl r => ?_⟩
  rw [w2Impl] at z1Impl
  have powMemAddSubmonoid : ad D.L ℝ z ^ 3 = 0 := mvPolynomialIdentity_4 fun _ q => congrArg _ (by
    obtain ⟨a, b, c, d, g, rfl, a1, b1Impl, c1, d1, g1⟩ := T'.mulEqSubring q
    have := fun {l q} (m : ⁅h, q⁆ = (l : ℝ) • q) => T'.factorialBound z1Impl (N.A.addIdentity_108 z1Impl (N.A.addIdentity_108 z1Impl m))
    simp [← c3Impl rfl, this a1 (by norm_num), this b1Impl (by norm_num), this c1 (by norm_num), this d1 (by norm_num), this g1 (by norm_num)])
  have d := (algebraicIndependentEqZero hx (subgroupEquiv_2 powMemAddSubmonoid I).1 r (ofRealIdentity (h + u + v) c)).1 (by rw [subIdentity_290 (yMemPts hx), k]; funext i; simp [ofRealIdentity, comapIdentity])
  have torsionPoints_4 : ⁅z, h + u + v⁆ = (-2 : ℝ) • z := by
    rw [lie_add, lie_add, T'.factorialBound z1Impl u1 (by norm_num), T'.factorialBound z1Impl v1 (by norm_num), ← lie_skew, z1Impl]; module
  rw [← mul_one I, ← ofReal_one, comapIdentityEqPow, subIdentity_290 (yMemPts r.1), show (0 : MatrixMvPolynomialCondition D.n ℂ) = ofRealIdentity 0 0 from funext fun i => by simp [ofRealIdentity, comapIdentity]] at d
  refine (mvPolynomialEqAeval (yMemPts r.1)).existsCharZeroIsAlgClosed T' u1 v1 (c := c + (-2 : ℝ) • z) (by rw [lie_add, lie_smul, c1, z1Impl]; module) ?_
  simpa only [torsionPoints_4, T'.factorialBound z1Impl c1 (by norm_num), lie_smul, lie_self, lie_zero, smul_zero, sub_zero, one_smul, smul_eq_zero, inv_eq_zero,
    two_ne_zero, false_or] using (injectiveInProof_51 d).2

end PureShimuraBounds.PolydiscPointCounting.EvalSubmoduleCondition
