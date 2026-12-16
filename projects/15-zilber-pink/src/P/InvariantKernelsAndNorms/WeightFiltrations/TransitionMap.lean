import P.PureShimuraBounds.CanonicalModels.OfRealNonsingInvMulCancelRight
import P.InvariantKernelsAndNorms.WeightFiltrations.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (subgroupInProof_4 IsStarProjectionCondition subgroupRingAut matrixInProof_6 aevalIff_2)
open AutomorphicForms (StarCastGtCondition cardEqT BasisAevalIdentityCondition adjoinEqA)
open AutomorphicForms.P (mvPolynomialEqSum)
open Z.submonoidCondition (idealIdentity_7)

variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ} {l : FlipCondition D.n ℚ} {γ : memPts D.n} {γ' : memPts H.n}
theorem mulEqOne_8 {a b : ℕ} {φ : Matrix (Fin a) (Fin b) ℚ} (r : φ.rank = b) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 := by
  obtain ⟨s, e⟩ := φ.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := φ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = b from r] at this
    omega))
  exact ⟨LinearMap.toMatrix' s, mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e v)⟩
theorem idealSpan_3 (D : Dt) : matrixInProof_4 (isKillingDistinct D.L ℚ) = isKillingDistinct D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem castIdentity {n : ℕ} (γ : memPts n) : matrixInProof_4 (isAlgebraicIff γ) = idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem idealIdentityIdentity_7 (γ : memPts D.n) : adjoinEqA D γ = (idealIdentity ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem subringMembership_27 {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} (g : γ ∈ D.subMembership M) : γ ∈ (AutomorphicForms.P.normLeC hy).subMembership M :=
  let p := ((canonicalHeights D M).1 γ).1 g
  Subgroup.subset_closure ⟨⟨p.1.1, (connectedComponentInEqPtsEq hy).symm ▸ p.1.2⟩, p.2⟩
theorem matrixInProof_592 (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ∀ x, ad D.L ℝ z *ᵥ isAdicCompleteIdeal (φ *ᵥ x) = 0)
    (m : ∀ y ∈ H.X, matrixInProof_4 φ *ᵥ y + z ∈ D.X) (k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ) : matrixInProof_97 H D (matrixInProof_4 φ) z q where
  hom x := by
    induction (yMemSubmodule : x ∈ _) using Submodule.span_induction with
    | mem x b =>
      obtain ⟨x, -, rfl⟩ := b
      rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← a, mulIdentity_4]
    | zero => simp [valueEqZero]
    | add x z _ _ a b => rw [mulVec_add, addIdentity_2, addIdentity_2, addIdentity_74 a b]
    | smul c x _ a => rw [mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, mulIdentity_90 c a]
  zeroLocusGt := Matrix.ext fun i j => by simpa [isAdicCompleteIdeal, matrixInProof_4, mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (c (Pi.single j 1)) i
  mem := m
  inj := let ⟨ψ, e⟩ := mulEqOne_8 r
    Function.LeftInverse.injective (g := (matrixInProof_4 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← mulIdentity_4, e, matrixEqOne, one_mulVec]
  isKillingDistinct := by
    rw [← idealSpan_3, ← idealSpan_3, show (matrixInProof_4 φ)ᵀ = matrixInProof_4 φᵀ from rfl, ← mulIdentity_4, ← mulIdentity_4, k]
    exact Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem monoDepGt_3 (s : MatrixRankEvalDistinctSpanData D l H φ z) (k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ) : matrixInProof_97 H D (matrixInProof_4 φ) z q :=
  matrixInProof_592 s.hom.2.1 (fun x => (s.hom.2.2 x).1) (fun x => (s.hom.2.2 x).2) (fun y m => (s.evalDistinct.subset ⟨y, m, rfl⟩).1) k
theorem qPos (s : MatrixRankEvalDistinctSpanData D l H φ z) (k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ) : 0 < q := by
  obtain ⟨q', p, k'⟩ := s.isKillingDistinct
  have : NeZero H.n := ⟨(Bc.valuationIdentity_7 s.hom.1).ne'⟩
  rwa [smul_left_injective ℚ (fun e => detNeZero (R := ℚ) H.mem (by rw [e, det_zero])) (k.symm.trans k')]
theorem transitionMapImpl (withLpEqStar : SubsemiringDepCoprimeCondition) (s : IsStarProjectionCondition H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (m : γ ∈ D.subMembership 3)
    (e : isAlgebraicIff γ * φ = φ * isAlgebraicIff γ') (p : ∀ y ∈ H.X, arithmeticAction γ' y ∈ H.X) : idealIdentity ℝ γ' ∈ subgroupInProof_4 H := by
  obtain ⟨ψ, i⟩ := mulEqOne_8 r
  have c : ∀ A B : FlipCondition H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  obtain ⟨B, hB⟩ := aevalIdentity_8 m
  refine castIdentity γ' ▸ withLpEqStar H (isAlgebraicIff γ') 1 s ⟨Bc.mvPolynomialIdentity.2 (.of_mul_eq_one _ (idealIdentityIdentity γ').1), rfl, fun x => c _ _ ?_, fun y k => (congrArg (· *ᵥ y)
    (castIdentity γ')).symm ▸ p y k⟩ (by decide) ?_
  · rw [← subalgebraInProof_34 e (a x).symm, ← subalgebraInProof_34 (a _).symm e, ← mulVecMulVecCharZeroEq e]
    exact congrArg (· * φ) (idealIdentityIdentity_3 (((canonicalHeights D 3).1 γ).1 m).1 _)
  · refine ⟨B.charpoly, B.charpoly_monic, c _ _ ?_⟩
    have k : ∀ P : Polynomial ℤ, Polynomial.aeval (B.map (Int.castRingHom ℚ)) P * φ =
        φ * Polynomial.aeval ((((1 : ℕ) : ℚ) / 3) • (isAlgebraicIff γ' - 1)) P := fun P => by
      induction P using Polynomial.induction_on with
      | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, mulIdentity_156, Matrix.mul_smul]
      | add _ _ u v => rw [map_add, map_add, addIdentity_74 u v]
      | monomial _ _ u =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X]
        refine subalgebraInProof_34 u ((congrArg (· * φ) (Matrix.ext fun i j => ?_)).trans (mulIdentity_90 _ (mulIdentity_153 e mulIdentity_156)))
        simp [isAlgebraicIff, hB, one_apply, -zsmul_eq_mul]
    refine (k _).symm.trans ?_
    rw [show B.map _ = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom B from rfl, Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    simp
theorem eqLocusFieldRingHomEq (s : MatrixRankEvalDistinctSpanData D l H φ z) (m : γ ∈ D.subMembership 3) (e : isAlgebraicIff γ * φ = φ * isAlgebraicIff γ') (f : isAlgebraicIff γ * l = l * isAlgebraicIff γ) {y : MatrixMvPolynomialCondition H.n ℝ} (hy : y ∈ H.X) :
    (idealIdentity ℝ γ * matrixInProof_4 φ = matrixInProof_4 φ * idealIdentity ℝ γ' ∧ idealIdentity ℝ γ *ᵥ z = z) ∧ arithmeticAction γ' y ∈ H.X := by
  obtain ⟨q, -, k⟩ := s.isKillingDistinct
  have h := monoDepGt_3 s k
  have a := (((canonicalHeights D 3).1 γ).1 m).1
  have e' : idealIdentity ℝ γ * matrixInProof_4 φ = matrixInProof_4 φ * idealIdentity ℝ γ' := by rw [← castIdentity, ← castIdentity, ← mulIdentity_4, e, mulIdentity_4]
  have f' : matrixInProof_4 l * idealIdentity ℝ γ = idealIdentity ℝ γ * matrixInProof_4 l := by rw [← castIdentity, ← mulIdentity_4, ← f, mulIdentity_4]
  obtain ⟨x, hx, t⟩ := s.evalDistinct.superset (show idealIdentity ℝ γ *ᵥ (matrixInProof_4 φ *ᵥ y + z) ∈ subgroupRingAut D (matrixInProof_6 l) from ⟨(idealIdentity_7 a).2 _ (h.mem y hy),
    (mulVecMulVecCharZeroEq f' _).trans (congrArg _ (s.evalDistinct.subset ⟨y, hy, rfl⟩).2)⟩)
  replace t : matrixInProof_4 φ *ᵥ (x - idealIdentity ℝ γ' *ᵥ y) = idealIdentity ℝ γ *ᵥ z - z := by
    rw [mulVec_sub, ← mulVecMulVecCharZeroEq e', sub_eq_sub_iff_add_eq_add, ← mulVec_add, add_comm z]; exact t
  have u : x - idealIdentity ℝ γ' *ᵥ y = 0 := xEqZero_2 H.mem (valuationBound fun v => h.inj (by
    rw [← mulVecMulVecCharZeroEq (h.hom _), t, subIdentity, sub_mulVec, mulVec_mulVec v (ad _ _ z), h.zeroLocusGt, ← one_mulVec v, ← (idealIdentityIdentity γ').1, ← mulVec_mulVec,
      ← mulVecMulVecCharZeroEq e', mulVecMulVecCharZeroEq (idealIdentityIdentity_3 a z).symm, mulVec_mulVec _ (ad _ _ z), h.zeroLocusGt]
    simp))
  rw [u, mulVec_zero] at t
  exact ⟨⟨e', sub_eq_zero.1 t.symm⟩, (sub_eq_zero.1 u ▸ hx :)⟩
theorem up (k : ModelClosedConditionCondition) (s : MatrixRankEvalDistinctSpanData D l H φ z) (i : D.subsemiringDep D l) (instNoIndexOfNat : l * l = 1) {f : MatrixMvPolynomialCondition H.n ℝ → ℂ} (a : H.OpensDifferentiableAtToMulData f) :
    ∃ F, D.OpensDifferentiableAtToMulData F ∧ ∀ y ∈ H.X, f y = F (aevalIff_2 φ y + z) := by
  obtain ⟨q, -, t⟩ := s.isKillingDistinct
  have h := monoDepGt_3 s t
  obtain ⟨ψ, e⟩ := mulEqOne_8 s.hom.2.1
  obtain ⟨F, p, r⟩ := a
  have y0Impl := s.evalDistinct.subset ⟨_, mvPolynomialEqSum, rfl⟩
  have I : Is D.L D.L (matrixInProof_4 l) (matrixInProof_4 l) := ⟨by rw [← mulIdentity_4, instNoIndexOfNat, matrixEqOne], matrixIdentity_14 i.2.2⟩
  have c : ∀ x, D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) (matrixInProof_4 l *ᵥ x) = (matrixInProof_4 l).map ofReal *ᵥ D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) x := fun x =>
    (congrArg (D.co · _) y0Impl.2).symm.trans (I.co _ x)
  have b : ∀ y ∈ H.X, (matrixInProof_4 ψ).map ofReal *ᵥ D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) (matrixInProof_4 φ *ᵥ y + z) = H.co H.y₀ y := fun y m => by
    rw [h.co mvPolynomialEqSum m, mulVec_mulVec, ← ofRealIdentity_7, ← mulIdentity_4, e, matrixEqOne]; simp
  let T := ((matrixInProof_4 ψ).map ofReal).mulVecLin ∘ₗ ((2 : ℂ)⁻¹ • (LinearMap.id + ((matrixInProof_4 l).map ofReal).mulVecLin))
  refine ⟨_, ((k D _ y0Impl.1).1 _).2 ⟨F ∘ T, p.comp (LinearMap.toContinuousLinearMap T).differentiableOn ?_, fun _ _ => rfl⟩,
    fun y m => (r y m).trans (congrArg F ((b y m).symm.trans (congrArg _ ?_)))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, o⟩ := R.convexOnIcc y0Impl.1 ⟨x, hx, rfl⟩ ⟨_, i.2.2.2 x hx, c x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    replace o : D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) w = (2 : ℂ)⁻¹ • (D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) x + (matrixInProof_4 l).map ofReal *ᵥ D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) x) :=
      o.trans (funext fun i => by simp [mul_add]; rfl)
    obtain ⟨y, m, rfl⟩ := s.evalDistinct.superset ⟨hw, R.xIdentity_90 y0Impl.1 (i.2.2.2 w hw) hw ((c w).trans ((by
      rw [o, mulVec_smul, mulVec_add, mulVec_mulVec, I.polynomialEqMvPolynomial, one_mulVec, add_comm] : _ = D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) w)))⟩
    exact ⟨y, m, (b y m).symm.trans (congrArg _ o)⟩
  · have := c (matrixInProof_4 φ *ᵥ y + z)
    rw [show matrixInProof_4 l *ᵥ (matrixInProof_4 φ *ᵥ y + z) = matrixInProof_4 φ *ᵥ y + z from (s.evalDistinct.subset ⟨y, m, rfl⟩).2] at this
    change _ = (2 : ℂ)⁻¹ • (D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) (matrixInProof_4 φ *ᵥ y + z) + _ *ᵥ D.co (matrixInProof_4 φ *ᵥ H.y₀ + z) (matrixInProof_4 φ *ᵥ y + z))
    rw [← this]; module
theorem expMemC_2 (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) : SubsemiringDepAevalIffCondition_3 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z totalDegreeIffEval _ i instNoIndexOfNat s t => ?_⟩
  have h := monoDepGt_3 s t
  have q0 := Rat.num_pos.2 (qPos s t)
  have differentiableOnIdentity : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := castGtEqSubring h cn k
  refine ⟨fun f => ⟨up k s i instNoIndexOfNat, fun ⟨F, a, b⟩ => (h.differentiableAtGtTop k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := AutomorphicForms.P.subalgebraInProof_6 H) u1 _, AutomorphicForms.P.powGtMem (pow_mem (S := AutomorphicForms.P.subalgebraInProof_6 H) primrecGtUnpair _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (cardEqT H y), ← h.normLeC.cardEqT cn rfl differentiableOnIdentity m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (wittVector y m).2.1]
    rfl
  have a := idealIdentity_7 (((canonicalHeights D 3).1 γ).1 g).1
  have b := eqLocusFieldRingHomEq s g e f m
  have c := (wittVector y m).2.2 _ (arithmeticAction γ' y) (Z.submonoidCondition.ofRealInProof a.1) (arithmeticActionBij b.1 y ▸ Z.submonoidCondition.ofRealInProof_2 a (h.mem y m))
  have d := charPIsLocalRing (D := AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)) h.normLeC cn rfl differentiableOnIdentity (subringMembership_27 _ g)
    (transitionMapImpl withLpEqStar s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (eqLocusFieldRingHomEq s g e f m).2) b.1 totalDegreeIffEval m
  rw [idealIdentityIdentity_7, idealIdentityIdentity_7, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end PureShimura.FixedLocusForms.MatrixPosDefCondition
