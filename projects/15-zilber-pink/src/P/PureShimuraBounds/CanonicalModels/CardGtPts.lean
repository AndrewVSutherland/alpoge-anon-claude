import P.PureShimuraBounds.CanonicalModels.MemOfMemNhdsWithinTendstoAt
import P.InvariantKernelsAndNorms.FixedLocusForms.ExistsSubringSubMembership
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.MatrixPosDefCondition Function
open W (IsStarProjectionCondition PrimeMatrixCondition existsFderivContDiff aevalIff_2)
open InvariantKernel (isAlgebraicIff mvPowerSeries_2 MatrixZModCondition ModelClosedConditionCondition)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition)
open AutomorphicForms.P (mvPolynomialEqSum arithmeticActionMembership)
open ValInvImpTheory (powIdentity_2 coeffEqSupport finrankEqSubmodule evalGtIdentity traceEqZero)
variable {F : ℕ → ℕ} {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {N : ℕ} {v : FlipCondition D.n ℤ}

theorem continuousLinearMapProj (p : φᵀ * isKillingDistinct D.L ℚ * (φ * ψ) = φᵀ * isKillingDistinct D.L ℚ) (inlInr_2 : 0 < N) (e : v.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (φ * ψ)) {η : memPts D.n}
    (a : ArithmeticActionCondition_2 D.L D.y₀ η) : D.AddSubmonoidFormIsHomogeneousData ((mulVecLinMatrixIdentity φ).map (isAlgebraicIff η).mulVecLin) N (η.1 * v * η⁻¹.1) := ⟨inlInr_2, fun x => by
  rw [show zeroLocusGt ((η.1 * v * η⁻¹.1) *ᵥ x) = (isAlgebraicIff η * (N : ℚ) • (φ * ψ) * isAlgebraicIff η⁻¹) *ᵥ zeroLocusGt x from funext fun i =>
    ((Int.castRingHom ℚ).map_mulVec _ _ i).trans (by rw [Matrix.map_mul, Matrix.map_mul, ← e]; rfl)]
  refine ⟨⟨_, ⟨(N : ℚ) • ψ *ᵥ isAlgebraicIff η⁻¹ *ᵥ zeroLocusGt x, trivial, rfl⟩, ?_⟩, ?_⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact supportIdentity (toSubmoduleInProof η).1 (idealIdentityIdentity_4 a) matrixCastEq p _ _ w⟩

theorem cardGtPts (cn : AutomorphicForms.BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (red : PureShimura.SubmoduleIsHomogeneousCondition) (submoduleInProof_37 : PureShimura.F.RelBoundSubmoduleSubmoduleCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (sl : AutomorphicForms.MinpolyIdentitySliceCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition)
    (fg : FixedLocusForms.SubringCondition_3) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (g : submoduleCompletion F) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition F) : IsAlgClosedCondition_2 F := fun H D φ R onePointValuationBound sD s' s sq b em B t M lv => by
  obtain ⟨h, e0, -⟩ := aEqZero_8 s' s b
  obtain ⟨j, j0Impl, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := existsSubringSubMembership cn kroneckerMapEqTrace withLpEqStar red submoduleInProof_37 subringInProof_501 bp sl matrixInProof_30 fg FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory.existsInjectiveIdealSpan D H φ R R s s' b
  have e1 := (Nat.div_le_self D.n H.n).trans sD.2.1.1
  generalize D.n / H.n = e at h e0 j1Impl j2Impl hValuationSubringGtPowerSeries e1
  have n0 : (isKillingDistinct H.L ℤ).det ≠ 0 := fun z => detNeZero (R := ℚ) H.mem (((Int.castRingHom ℚ).map_det (isKillingDistinct H.L ℤ)).symm.trans (by rw [z, map_zero]))
  have hq := factorialMemSubring sq
  obtain ⟨ψ, i, p, hd⟩ := detMemSubring (κ := isKillingDistinct D.L ℤ) e0 n0 (Matrix.map_injective (Rat.cast_injective (α := ℝ)) (show matrixInProof_4 _ = matrixInProof_4 _ by
    have k : ∀ D : Dt, matrixInProof_4 ((isKillingDistinct D.L ℤ).map (Int.cast : ℤ → ℚ)) = isKillingDistinct D.L ℝ := fun _ => Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [mulIdentity_4, mulIdentity_4, k]
    exact h.isKillingDistinct.trans (by rw [← k]; ext; simp [matrixInProof_4]))) hq
  have t1 := g.mono t
  have t2 := t1.trans (succHG g _)
  have t0 := (succHG g R).trans t2
  have factorialBoundIdentity : ContainsSpecialLinearImpl (F (F B)) := onePointValuationBound.1.trans t0
  have naturalInProof_38 := (toF g (ValInvImpTheory.detBound_2 onePointValuationBound.1 ⟨onePointValuationBound.2.1.1, fun i k m => Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (onePointValuationBound.2.1.2 i k m))⟩)).trans t2
  have q1Impl : R.factorial ≤ F (F B) := (toF g (j := 1) (traceEqZero onePointValuationBound.1 (j := 0) le_rfl)).trans t2
  have submoduleMatrix : e * (isKillingDistinct H.L ℤ).det.natAbs ^ 2 * R.factorial * R.factorial ≤ A 4 (F (F B)) :=
    evalGtIdentity factorialBoundIdentity (evalGtIdentity factorialBoundIdentity (evalGtIdentity factorialBoundIdentity (powIdentity_2 (e1.trans t0)) (finrankEqSubmodule factorialBoundIdentity (j := 0) naturalInProof_38 (coeffEqSupport factorialBoundIdentity (by omega)))) (powIdentity_2 q1Impl)) (powIdentity_2 q1Impl)
  have inlInr_2 := mul_pos (mul_pos (mul_pos e0 (pow_pos (Int.natAbs_pos.2 n0) 2)) R.factorial_pos) R.factorial_pos
  generalize e * (isKillingDistinct H.L ℤ).det.natAbs ^ 2 * R.factorial = d at hd inlInr_2 submoduleMatrix
  generalize R.factorial = q at hq inlInr_2 submoduleMatrix
  choose v hvImpl using fun a c => Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hq a u) (hd u c))
  replace hvImpl : (of v).map (Int.cast : ℤ → ℚ) = ((d * q : ℕ) : ℚ) • (φ * ψ) := Matrix.ext fun a c => (hvImpl a c).trans (by
    simp only [Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨L, hL⟩ : ∃ L, 2 * (F (F R) * (d * q) ^ 2) + 1 = L := ⟨_, rfl⟩
  have L1 : L ≤ A 8 (F (F B)) := hL.ge.trans (ValInvImpTheory.ad factorialBoundIdentity (evalGtIdentity factorialBoundIdentity (coeffEqSupport factorialBoundIdentity (by omega))
    (evalGtIdentity factorialBoundIdentity (powIdentity_2 (g.mono t1)) (finrankEqSubmodule factorialBoundIdentity submoduleMatrix (coeffEqSupport factorialBoundIdentity (by omega))))) (coeffEqSupport factorialBoundIdentity (by omega)))
  have M1Impl : M * L * (d * q) ≤ A 10 (F (F B)) := evalGtIdentity factorialBoundIdentity (evalGtIdentity factorialBoundIdentity (powIdentity_2 (lv.2.2.trans ((succHG g _).trans (succHG g _)))) L1) (ValInvImpTheory.up submoduleMatrix)
  have M0 := mul_pos (mul_pos lv.1 (show 0 < L by omega)) inlInr_2
  have M3Impl := (lv.2.1.mul_right L).mul_right (d * q)
  have f2 : ∀ {a j}, a ≤ A j (F (F B)) → j ≤ 18 → a ≤ F (F (F (F B))) := fun u w => u.trans ((monotoneIterateOfIdLeLtAckRightLe_2 w _).trans (mulLePow_15 g 2 _))
  have f5 : ∀ B, A 9 (F (F (F (F (F B))))) ≤ casesZero F B := fun B => (g.le _).trans (matrixEqTrace g (j := 6) (k := 99) (by omega) B)
  obtain ⟨w, r, z, E, V⟩ := em _ (f2 (j := 0) t0 (by omega)) _ ⟨M0, M3Impl, f2 M1Impl (by omega)⟩
  obtain ⟨q', q0, q2Impl, natDegreeEqQ⟩ := FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory.subMembershipEqMul D H φ _ s s' ⟨FixedLocusForms.Bc.impDenIdentity b.1 t0, b.2.1, b.2.2.1, b.2.2.2.1,
    b.2.2.2.2.1.trans (Nat.cast_le.2 t0), b.2.2.2.2.2⟩ ((Int.natCast_natAbs _).symm.trans_le (Nat.cast_le.2 naturalInProof_38))
  replace natDegreeEqQ := fun γ m => (natDegreeEqQ _ γ m).imp fun _ u => And.intro (subMembershipLePow (dvd_mul_left (M * L * (d * q)) 3) u.1) u.2
  have l := FixedLocusForms.ModCastBetaReduceTheory.maxIdentity (D := H) (mul_pos M0 q0) (M3Impl.mul_right q')
  have l' := Subgroup.relIndex_dvd_of_le_left (H.subMembership 3) (show _ ≤ isPullbackSpec (subgroupInProof φ) (H.subMembership M) (D.subMembership (M * L * (d * q))) from fun γ m =>
    normIff_5.2 ⟨subMembershipLePow (((dvd_mul_right M L).mul_right _).mul_right q') m, natDegreeEqQ γ m⟩)
  have pointSubmoduleLePow : ContainsSpecialLinearImpl (F (F (F (F (F B))))) := (f2 (j := 0) factorialBoundIdentity (by omega)).trans (succHG g _)
  have hh : H.Hom D φ := ⟨b.2.2.1, b.2.2.2.1⟩
  have q3Impl : q' ≤ A 2 (F (F B)) := q2Impl.trans (finrankEqSubmodule factorialBoundIdentity (ValInvImpTheory.ad factorialBoundIdentity (j := 0) le_rfl (coeffEqSupport factorialBoundIdentity (by omega))) (coeffEqSupport factorialBoundIdentity (by omega)))
  have v1 : (M * L * (d * q) * q') ^ H.n ^ 2 ≤ A 12 (F (F B)) :=
    finrankEqSubmodule factorialBoundIdentity (evalGtIdentity factorialBoundIdentity M1Impl (ValInvImpTheory.up q3Impl)) (finrankEqSubmodule factorialBoundIdentity (j := 10) (powIdentity_2 (onePointValuationBound.2.1.1.trans t0)) (coeffEqSupport factorialBoundIdentity (by omega)))
  have v2 : e * w + r ≤ A 9 (F (F (F (F (F B))))) := ValInvImpTheory.ad pointSubmoduleLePow (evalGtIdentity pointSubmoduleLePow (j := 7) (powIdentity_2 ((f2 (j := 0) (e1.trans t0) (by omega)).trans
    (succHG g _))) (powIdentity_2 (le_of_add_le_left E.pos.2.2.2.2))) (powIdentity_2 (le_of_add_le_right E.pos.2.2.2.2))
  refine ⟨isPullbackSpec (subgroupInProof φ) (H.subMembership M) (D.subMembership (M * L * (d * q))), fun _ m => (normIff_5.1 m).1, e * w, r, fun y => j y ^ w • z (matrixInProof_4 φ *ᵥ y),
    ⟨⟨fun _ m => subMembershipLePow lv.2.1 (normIff_5.1 m).1, Nat.pos_of_dvd_of_pos l' l.2.1, ((Nat.le_of_dvd l.2.1 l').trans l.2.2).trans
      ((powIdentity_2 ((f2 v1 (by omega)).trans (succHG g _))).trans (f5 B))⟩, v2.trans (f5 B), fun B' u y c => ?_⟩,
    ⟨fun i => equivPerm.2 (And.intro (j2Impl _ _ w _ M3Impl natDegreeEqQ (E.isHomogeneousIdentity i)).1 fun γ m y hy => (normIff_5.1 m).2.elim fun δ k =>
      j1Impl _ w _ M3Impl (E.isHomogeneousIdentity i) δ k.1 _ γ (normIff_5.1 m).1 k.2 y hy), mul_pos e0 E.pos.2.2.2.1, fun k f c =>
        mulBoundInProof_21 (hValuationSubringGtPowerSeries _ w r z _ 3 k f E three_pos c)⟩, fun x hx x' hx' ⟨c, c0, k⟩ => ?_⟩
  · obtain ⟨n, a, a0, a1⟩ := V (F (F (F (F B')))) (monotoneInProof_20 g 4 u) _ ⟨hcmImpl hh c.1, monotoneIterateOfIdLe (mulIdentityCast (onePointValuationBound.1.trans (t.trans u)) (onePointValuationBound.2.1.1.trans (t.trans u))
      (subalgebraInProof_36 sq (t.trans u)) c.2) ((toF g (j := 2) le_rfl).trans (matrixEqTrace g (j := 1) (k := 4) (by omega) B'))⟩
    have := pow_ne_zero w (j0Impl y c.1.1)
    exact ⟨smul_ne_zero this n, a / j y ^ w, div_ne_zero a0 this, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ this]; exact impOfNatLe (a1 i) ((rBound_3 9 _).trans (f5 B'))⟩
  obtain ⟨γ, m, k⟩ := E.sep _ (mvPolynomialIsHomogeneous_2 hh hx) _ (mvPolynomialIsHomogeneous_2 hh hx') ⟨(j x' ^ w)⁻¹ * (c * j x ^ w), mul_ne_zero (inv_ne_zero (pow_ne_zero w (j0Impl _ hx')))
    (mul_ne_zero c0 (pow_ne_zero w (j0Impl _ hx))), by
      rw [mul_smul, mul_smul]; exact (eq_inv_smul_iff₀ (pow_ne_zero w (j0Impl _ hx'))).2 k⟩
  obtain ⟨η, n, y⟩ := (fractionRingAlgebraMap D R sD).1 _ (mvPolynomialIsHomogeneous_2 hh hx')
  have valuationLePow : ∀ η' ∈ D.subMembership 3, ∀ x ∈ H.X, arithmeticAction η (matrixInProof_4 φ *ᵥ x') = arithmeticAction η' (matrixInProof_4 φ *ᵥ x) → ∀ a c,
      |(η'.1 * of v * η'⁻¹.1) a c| ≤ (F (F R) * (d * q) ^ 2 : ℕ) := fun η' n x hx k a c =>
    ((fractionRingAlgebraMap D _ (ofNatLeSubsemiringDep sD (succHG g R))).2.1 _ _ _ _ y (by
      rw [k, ← FixedLocusForms.ModCastBetaReduceTheory.aevalIffEqArithmeticAction]
      exact (mulVecLinArithmeticAction D D _ _ _ (FixedLocusForms.ModCastBetaReduceTheory.existsEqNegOfNatSmul n) (submoduleSpanInduction ⟨mvPolynomialIsHomogeneous_2 hh hx, (matrixIdentity_28 s' s b).1.2.1, submoduleIdentity_3 φ ▸ ⟨_, yMemSubmodule, rfl⟩⟩)).1)
      (continuousLinearMapProj p inlInr_2 hvImpl (la n)) a c).trans_eq (by norm_cast)
  have cm := congrArg (Int.castRingHom ℚ).mapMatrix (mulIdentity_810 (((canonicalHeights D _).1 γ).1 (subMembershipLePow (hL.dvd.trans ((dvd_mul_left L M).mul_right _)) m)).2
    (valuationLePow η n x' hx' rfl) (valuationLePow _ (mul_mem n (subMembershipLePow M3Impl m)) x hx (by rw [AutomorphicForms.P.arithmeticActionIdentity, ← k])))
  rw [map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix (of v) = _ from hvImpl, mul_smul_comm, smul_mul_assoc] at cm
  obtain ⟨δ, u1, primrecGtUnpair, -⟩ := mvPowerSeries_19 i hh.1 hd hq (fun g A a e _ x hx => h.pNeNatDegree_2 (Nat.cast_pos.2 e0) (by
    rw [add_zero, ← mulVecMulVecCharZeroEq (show idealIdentity ℝ g * matrixInProof_4 φ = matrixInProof_4 φ * matrixInProof_4 A by rw [← castIdentity, ← mulIdentity_4, ← mulIdentity_4, e])]
    exact arithmeticActionMembership a (mvPolynomialIsHomogeneous_2 hh hx))) m (smul_right_injective _ (Nat.cast_ne_zero.2 inlInr_2.ne') cm)
  exact ⟨δ, normIff_5.2 ⟨subMembershipLePow (dvd_mul_right M L) u1, γ, m, primrecGtUnpair⟩, h.inj (k.trans (arithmeticActionEqMatrix primrecGtUnpair x))⟩

end PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
