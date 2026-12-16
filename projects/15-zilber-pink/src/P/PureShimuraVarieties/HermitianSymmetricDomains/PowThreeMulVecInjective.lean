import P.PureShimuraVarieties.HermitianSymmetricDomains.SemiconjByMulVecMulVec
import P.PureShimuraVarieties.LieLattices.AtTopIsCompact

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.endInProof
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable {D : Dt} {m : ℕ} (N : Fin m → MatrixMvPolynomialCondition D.n ℤ)

theorem instMaxInProof_2 (z : Fin m → ℂ) : (∑ j, z j • fun i => (N j i : ℂ)) =
    comapIdentity (∑ j, (z j).re • isAdicCompleteIdeal (zeroLocusGt (N j))) + I • comapIdentity (∑ j, (z j).im • isAdicCompleteIdeal (zeroLocusGt (N j))) :=
  funext fun i => Complex.ext (by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]) (by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt])
theorem existsEqNegOfNatSmul (t : Fin m → ℝ) : (∑ j, (I * t j) • fun i => (N j i : ℂ)) = I • comapIdentity (∑ j, t j • isAdicCompleteIdeal (zeroLocusGt (N j))) :=
  funext fun i => Complex.ext (by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]) (by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt])
theorem subringExtEqCastHom (x : MatrixMvPolynomialCondition D.n ℤ) : ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt x)) = (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ x) :=
  Matrix.ext fun p q => by
    simp only [ad, isAdicCompleteIdeal, zeroLocusGt, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id, Rat.cast_intCast]

variable {N} {x₀ E w : MatrixMvPolynomialCondition D.n ℝ} (M : DifferentiableAtMatrixCondition D) (m0 : x₀ ∈ D.X) (T : A.ConstVarSaturationData (matrixGtEval D x₀) x₀ E w)
include M m0 T
theorem t3Impl {a b c : MatrixMvPolynomialCondition D.n ℝ} (ha : a ∈ A.ev w 2) (hb : b ∈ A.ev w 2) (hc : c ∈ A.ev w 2) :
    ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 ∧ ad D.L ℂ (comapIdentity a) * ad D.L ℂ (comapIdentity b) * ad D.L ℂ (comapIdentity c) = 0 := by
  have : ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 := mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact T.expIdentity (M.existsFiniteDimensionalFinrank x₀ m0) ha hb hc v)
  have k := congrArg ofRealHom.mapMatrix this
  rw [map_mul, map_mul, map_zero] at k
  rw [comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
  exact ⟨this, k⟩

variable (hN : ∀ j, isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ A.addSubgroupToAffine (mvPolynomialIff D) (matrixGtEval D x₀) x₀ w 0)
include hN
theorem mvPolynomialNeAeval (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.differentiableOnIdentity (hN i).1 (hN j).1
  have b := (t3Impl M m0 T (hN i).1 (hN j).1 (hN k).1).1
  rw [subringExtEqCastHom, subringExtEqCastHom, subringExtEqCastHom, ← map_mul, ← map_mul] at b
  rw [subringExtEqCastHom, show isAdicCompleteIdeal (zeroLocusGt (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (valuationLtOne : ∀ x ∈ D.X, ∀ Y ∈ A.addSubgroupToAffine (mvPolynomialIff D) (matrixGtEval D x₀) x₀ w 0, ∃ y, D.subringInProof_7 (I • comapIdentity Y) x y ∧
  A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D x) (y + (2 : ℝ)⁻¹ • Y) (y + (2 : ℝ)⁻¹ • Y) ≤ B)
include valuationLtOne
theorem aIdentity (ev : ExpSubmoduleCondition) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.subringInProof_7 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j).1
  have b := A.sumMembership_19 hN h
  rw [instMaxInProof_2]
  generalize ∑ j, (z j).re • isAdicCompleteIdeal (zeroLocusGt (N j)) = S at a
  generalize ∑ j, (z j).im • isAdicCompleteIdeal (zeroLocusGt (N j)) = Y at b
  obtain ⟨y, k, -⟩ := valuationLtOne x hx Y b
  have c : ad D.L ℂ (comapIdentity S) *ᵥ comapIdentity Y = 0 := (comapIdentityIdentity_4 S Y).trans ((congrArg comapIdentity (T.differentiableOnIdentity a b.1)).trans (map_zero (ofRealAmToLinearMap _)))
  have e : D.e2 (comapIdentity S + I • comapIdentity Y) = D.e2 (comapIdentity S) * D.e2 (I • comapIdentity Y) := (congrArg toFunInvFun_2 (addIdentity_2 _ _)).trans (addEqMul_5
    (sub_eq_zero.1 (by rw [← mulIdentity_3, mulVec_smul, c, smul_zero, valueEqZero]))
    (by simp only [matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, (t3Impl M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [matrixMapSmulEq, Matrix.mul_smul, (t3Impl M m0 T a a b.1).2, smul_zero]))
  have := expOfReal (g := D.e2 (I • comapIdentity Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (t3Impl M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem valuationLePow (auImpl : SubfieldCountableCondition) (measurableGtMvPolynomial : ElimValuationSubringCondition) {K : Set (MatrixMvPolynomialCondition D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.subringInProof_7 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := measurableGtMvPolynomial D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b := A.sumMembership_19 hN h
  obtain ⟨y', k', q⟩ := valuationLtOne x (cp.2 hx) _ b
  rw [existsEqNegOfNatSmul] at k
  obtain rfl := (((auImpl D).2.2 x (cp.2 hx)).2.2.2 _ y ((auImpl D).1 _ (by
    rw [matrixMapSmulEq, smul_pow, pow_three' (ad D.L ℂ _), (t3Impl M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rw [idealIdentity_4] at q
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • isAdicCompleteIdeal (zeroLocusGt (N j)) from
    funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

omit M m0 T hN valuationLtOne
theorem iioIffEval (s2 : SiegelModularVarieties.S2Impl) (auImpl : SubfieldCountableCondition) (sp : IsDomainFiniteTypeCondition) (sl : ColIdentityCondition) (tr : SubringComapIdentityCondition) (ev : ExpSubmoduleCondition) (lt : LT) (measurableGtMvPolynomial : ElimValuationSubringCondition) (cn : BasisAevalIdentityCondition) :
    AutomorphicForms.UltrafilterFilterCondition_2 := fun D P c U y₁ 𝒰 c0 finrankEqProd h => by
  have M : DifferentiableAtMatrixCondition D := zilberPinkConjectureEqToL sp sl tr ev lt
  obtain ⟨φ, R⟩ := rtImpl (D := D)
  obtain ⟨bs, χ, C, zMod_4, h0, fractionRingAlgebraMap⟩ := polynomialIdentity s2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, z0, T, f5, finsuppAntidiagIffDegree, v0, vr, finrankIdentity_2, hs, valuationLtOne, fin⟩ := M.rangeEqIdeal bs 𝒰 c0 h0 (S := submoduleInProof_2 U) (lieSub_2 finrankEqProd.2.1)
    (wMembership finrankEqProd.2.2) (h.mono fun y k => ⟨k.1.1, k.1.2, fractionRingAlgebraMap y k.2⟩) R zMod_4
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := T.evalIffAeval (M.existsFiniteDimensionalFinrank x₀ m0) rfl f5
  have cp : IsCompact (D.submoduleSubmodule U y₁ ∩ Metric.closedBall x₀ 1) ∧ D.submoduleSubmodule U y₁ ∩ Metric.closedBall x₀ 1 ⊆ D.X :=
    ⟨(isCompact_closedBall x₀ 1).inter_left (M.cl.inter ((submoduleInProof_2 U).closed_of_finiteDimensional.preimage
      (continuous_sub_right y₁))), fun _ k => k.1.1⟩
  have k : ∀ U', U ≤ U' → ∃ a : D.IsCompactIndLinearIndependentYData, a.K = D.submoduleSubmodule U y₁ ∩ Metric.closedBall x₀ 1 ∧ ∃ (k : Fin a.m → ℕ)
      (c : Fin a.m → MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] ℝ), (∀ j, zeroLocusGt (a.N j) ∈ U' ∧ isAdicCompleteIdeal (zeroLocusGt (a.N j)) ∈ A.ev w 2) ∧
      (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ V (k j) ⊓ submoduleInProof_2 U', c j v = 0) ∧
      ∀ v ∈ V r ⊓ submoduleInProof_2 U', v = ∑ j, c j v • isAdicCompleteIdeal (zeroLocusGt (a.N j)) := fun U' le => by
    have e : ∀ k, submoduleInProof_2 (constantCoeffEqAdd (V k) ⊓ U') = V k ⊓ submoduleInProof_2 U' := fun k => by rw [submoduleIdentity_4, submoduleEqS_2 (finrankIdentity_2 k)]
    obtain ⟨m, N, k, c, a1, a2, a3⟩ := cn _ r (fun k => constantCoeffEqAdd (V k) ⊓ U') s O (fun _ _ u _ v => ⟨finsuppAntidiagIffDegree u v.1, v.2⟩)
      (le_bot_iff.1 (submoduleIff_2.1 ((e 0).le.trans (inf_le_left.trans (v0.le.trans bot_le))))) fun i u =>
        ⟨(e _).ge ⟨(hs i u).1.1, submoduleIff_2.2 le (hs i u).1.2⟩, fun n => (hs i u).2.1 ((e _).le n).1, (hs i u).2.2.1⟩
    have hN : ∀ j, isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ A.addSubgroupToAffine (mvPolynomialIff D) (matrixGtEval D x₀) x₀ w 0 := fun j =>
      let ⟨t, t0, u⟩ := (a2 j).2.2.1
      (hs _ (a2 j).1).2.2.2 _ (a2 j).2.1.1 t t0 u
    exact ⟨⟨m, N, _, cp, a1, mvPolynomialNeAeval M m0 T hN, aIdentity M m0 T hN valuationLtOne ev, valuationLePow M m0 T hN valuationLtOne auImpl measurableGtMvPolynomial cp⟩, rfl, k, c,
      fun j => ⟨(a2 j).2.1.2, (hN j).1⟩, fun j => ⟨(a2 j).1, (a2 j).2.2.2.1, fun v u => (a2 j).2.2.2.2 v ((e _).ge u)⟩,
      fun v u => a3 v ((e _).ge u)⟩
  obtain ⟨a, hSubmoduleBound, isNonarchimedeanFactorial, caImpl, a1, a2, a3⟩ := k U le_rfl
  obtain ⟨b, -, -, cbImpl, b1Impl, -, b3Impl⟩ := k ⊤ le_top
  have nb := Metric.closedBall_mem_nhds x₀ one_pos
  refine ⟨a, b, x₀, (2 : ℝ)⁻¹ • w, ⟨⟨m0, (iffMulVecLinApplyMulVecNeg (yMemPts m0)).2 p1⟩, ?_, mulVec_injective (funext fun v => ?_), fun v =>
    (p3Impl v).trans ⟨fun u => ?_, fun u => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (b1Impl j).2) u⟩⟩,
    fun j => (a1 j).imp_right (p3Impl _).2, hSubmoduleBound.le.trans Set.inter_subset_left, hSubmoduleBound.ge ⟨⟨m0, z0⟩, mem_of_mem_nhds nb⟩,
    hSubmoduleBound ▸ inter_mem_nhdsWithin _ nb, fun R O' o => (fin _ isNonarchimedeanFactorial caImpl a2 R _ (inter_mem o nb)).mono
      fun y ⟨x, u1, primrecGtUnpair, wittVector, Y, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ => ⟨x, ⟨u1.1, hSubmoduleBound.ge ⟨⟨primrecGtUnpair, wittVector⟩, u1.2⟩⟩, _, hNLeT_2, ?_⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact primrecGtPair v
  · rw [b3Impl v ⟨vr.ge u, yMemSubmodule⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Dt.IsCompactIndLinearIndependentYData.subringExt, existsEqNegOfNatSmul, ← a3 Y u4]
    exact hSupportEqSumLeCardNsmul

end PureShimura.N.endInProof
