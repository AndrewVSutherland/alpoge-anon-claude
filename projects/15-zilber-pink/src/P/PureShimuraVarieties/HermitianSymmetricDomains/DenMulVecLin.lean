import P.SiegelSubdomainBounds.MumfordTateBounds.ValuationEqAeval
import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.AdelicGaloisAction.OneLtLog
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura PureShimura.Dt Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.FixedLocusForms.ModCastBetaReduceTheory ValInvImpTheory
open W (submoduleAddSubmonoid aevalIff_2 DenMatrixCondition)

variable {D : Dt}

theorem arithmeticActionMembership_22 {γ : memPts D.n} (h : γ ∈ D.subMembership 3) {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  aevalIffEqArithmeticAction γ y ▸ (existsEqNegOfNatSmul h).2.2.2 y m
theorem mulVecLinEqBot_2 {α : FlipCondition D.n ℚ} (a : D.subsemiringDep D α) {U : CoeffConstantZeroCondition D.n} (h : D.aevalEqPolynomial U = ⊥) :
    D.aevalEqPolynomial (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : CoeffConstantZeroCondition D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem arithmeticActionInProof_17 {γ : memPts D.n} (h : γ ∈ D.subMembership 3) {x : MatrixMvPolynomialCondition D.n ℝ} (c : D.FiniteDimensionalStarCondition x) : D.FiniteDimensionalStarCondition (arithmeticAction γ x) := by
  have a := existsEqNegOfNatSmul h
  obtain ⟨-, -, -, m, -⟩ := injMatrix D D (isAlgebraicIff γ) _ x a (submoduleSpanInduction (subDep_2 c.1))
  refine ⟨arithmeticActionMembership_22 h c.1, ?_⟩
  rw [← aevalIffEqArithmeticAction]
  change D.aevalEqPolynomial (D.subDep (matrixInProof_4 (isAlgebraicIff γ) *ᵥ x)) = ⊥
  rw [m]
  exact mulVecLinEqBot_2 a c.2
theorem valueEqZero_1145 {y : MatrixMvPolynomialCondition D.n ℝ} (c : D.FiniteDimensionalStarCondition y) {U : CoeffConstantZeroCondition D.n} (a : D.IntegralIdentityLogCondition U y)
    (hU : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subDep y) : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' = 0 := by
  have le : D.subDep y ≤ U := sInf_le ⟨a.2.1, a.2.2⟩
  have algebraMapAddApply : y ∈ submoduleInProof_2 (D.subDep y) := (subDep_2 c.1).2.2
  have differentiableOnIdentity : ∀ b ∈ D.subDep y, ∀ b' ∈ D.subDep y, ad D.L ℚ b *ᵥ b' = 0 := fun b m b' m' =>
    (Submodule.mem_bot ℚ).1 (c.2 ▸ Submodule.subset_span ⟨b, m, b', m', rfl⟩)
  have z : ∀ b ∈ D.subDep y, b ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 → b = 0 := fun b m e =>
    PureShimura.AdelicGaloisAction.hMulEqZero_9.aEqZero_17 (PureShimura.AdelicGaloisAction.hMulEqZero_9.zEqZero_4 c.1 (submoduleEqZero_5 c.2 y algebraMapAddApply _ (submoduleMembership m)) (by
      rw [PureShimura.AdelicGaloisAction.lamNeZero_2, TorCondition.mulVecDotProductEq_3, e, Rat.cast_zero]))
  have s1 : ∀ b ∈ D.subDep y, ∀ x ∈ U, ad D.L ℚ b *ᵥ x = 0 := fun b m x hx => by
    have submoduleInProof_8 := hU b (le m) x hx
    refine z _ submoduleInProof_8 ?_
    rw [vecMulTransposeDotProductMulVecEq, differentiableOnIdentity b m _ submoduleInProof_8, mulVec_zero, dotProduct_zero, neg_zero]
  intro x hx x' hx'
  have measureInProof_2 := hU x hx x' hx'
  refine z _ measureInProof_2 ?_
  rw [vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, s1 _ measureInProof_2 x hx, neg_zero, mulVec_zero, dotProduct_zero, neg_zero]
theorem aevalIff_85 {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (s : mvPowerSeries_3 D R) (sp : submoduleAddSubmonoid D R y) {α : FlipCondition D.n ℚ}
    (a : D.subsemiringDep D α) (q : subalgebraInProof_3 R α) (q' : subalgebraInProof_3 R α⁻¹) : submoduleAddSubmonoid D (casesZero F R) (aevalIff_2 α y) := by
  have totalDegreeIffEval : ∀ β : FlipCondition D.n ℚ, subalgebraInProof_3 R β → DenMatrixCondition R.factorial β := fun β h =>
    ⟨R.factorial, Nat.factorial_pos R, le_rfl, fun i j => Nat.dvd_factorial (β i j).den_pos (pNeNatDegree_3 (h i j)).1⟩
  refine FixedLocusForms.Bc.impGcongrSubset (FixedLocusForms.Bc.aevalIff_21 a (totalDegreeIffEval α q) (totalDegreeIffEval _ q') sp) ?_
  have factorialBoundIdentity := s.1
  have f1 : R.factorial ≤ A 1 R := traceEqZero factorialBoundIdentity le_rfl
  have f2 : R.factorial ^ 2 ≤ A 2 R := finrankEqSubmodule factorialBoundIdentity f1 (coeffEqSupport factorialBoundIdentity (by decide))
  have f3Impl : R * R.factorial ^ 2 ≤ A 3 R := evalGtIdentity factorialBoundIdentity (powIdentity_2 le_rfl) (up f2)
  have f4 : R * R.factorial ^ 2 * R.factorial ≤ A 4 R := evalGtIdentity factorialBoundIdentity f3Impl (up f1)
  have e : F R ≤ casesZero F R := leRflSuccLe g (j := 0) (by decide)
  exact (up f4 (by decide : 4 ≤ 9)).trans ((g.le R).trans e)
theorem existsSubMembershipSubgroupEquiv {F : ℕ → ℕ} (g : submoduleCompletion F) (red : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (ssImpl : ComplexityBounds.SSImpl F) (lieClosure : PureShimura.F.LieClosureCondition) {R : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ}
    (s : mvPowerSeries_3 D R) (sp : submoduleAddSubmonoid D R y) : ∃ γ ∈ D.subMembership 3, CanonicalModels.subgroupEquiv_3 D (casesZero F R) (arithmeticAction γ y) := by
  obtain ⟨polynomialMvPolynomial, zeroLe_5, N, hN, U, hA, hU, den⟩ := sp
  have mLeN : y ∈ D.X := polynomialMvPolynomial.1
  have c : D.FiniteDimensionalStarCondition y := ((lieClosure D).2.1 y mLeN).2 zeroLe_5
  have differentiableOnIdentity := valueEqZero_1145 c hA hU
  obtain ⟨γ, hγ, fractionRingAlgebraMap⟩ := (red D R s).1 y mLeN
  have auImpl := subgroupEquiv_2 hγ
  obtain ⟨hTorConditionCanonicalHeights, -, -⟩ := TorCondition.algebraicIndependentEqZero canonicalHeights injMatrix auImpl (submoduleSpanInduction hA)
  have den' := TorCondition.mulVecLinInProof auImpl den
  choose v hvImpl using fun i => den'.2 (Pi.single i 1)
  have pr : D.AddSubmonoidFormIsHomogeneousData (U.map (algebraMapIffMul γ).mulVecLin) N (of v)ᵀ :=
    inlInrCastRingHom_2 den'.1 v fun i => ⟨(hvImpl i).1, fun x m => by simpa only [singleIdentity_25] using (hvImpl i).2 x m⟩
  have leCiSupBddAboveRangeLe := (red D (F R) (castLeMatrix s (succHG g R))).2.1 _ (arithmeticAction γ y) N (of v)ᵀ fractionRingAlgebraMap hTorConditionCanonicalHeights pr
  have K1 : 1 ≤ F (F R) * R ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) ((s.1.trans (succHG g R)).trans (succHG g _))))
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) s.1))))
  have vb : ∀ i j, |(of v)ᵀ i j| ≤ ((F (F R) * R ^ 2 : ℕ) : ℤ) := fun i j => (leCiSupBddAboveRangeLe i j).trans (by
    push_cast; gcongr)
  have aevalEqSpan : U.map (algebraMapIffMul γ).mulVecLin ≤ Submodule.span ℚ {w ∈ U.map (algebraMapIffMul γ).mulVecLin | ComplexityBounds.submoduleInProof_32 (F (F R) * R ^ 2) w} := by
    intro x m
    have inlInr_2 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 den.1.ne'
    refine (Submodule.smul_mem_iff _ inlInr_2).1 ?_
    have col : ∀ j, zeroLocusGt ((of v)ᵀ *ᵥ Pi.single j 1) ∈ {w ∈ U.map (algebraMapIffMul γ).mulVecLin | ComplexityBounds.submoduleInProof_32 (F (F R) * R ^ 2) w} :=
      fun j => ⟨(pr.2 _).1, fun i => AckLeAckLtAckRightTheory.subringInProof_14 (by simpa using vb i j) K1⟩
    have e : (N : ℚ) • x = ∑ j, x j • zeroLocusGt ((of v)ᵀ *ᵥ Pi.single j 1) := by
      refine sub_eq_zero.1 (TorCondition.wEqZero hTorConditionCanonicalHeights (sub_mem (Submodule.smul_mem _ _ m)
        (sum_mem fun j _ => Submodule.smul_mem _ _ (pr.2 _).1)) fun z u => ?_)
      rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • zeroLocusGt (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℤ) by
        simp only [singleIdentity_25, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (pr.2 _).2 z u, smul_zero]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j))
  have sl : ComplexityBounds.submoduleInProof_25 (F (F R) * R ^ 2 + R) D.L := ⟨s.1.trans le_add_self,
    ⟨s.2.1.1.trans le_add_self, fun i k m => (s.2.1.2 i k m).trans (Nat.cast_le.2 le_add_self)⟩⟩
  have hMulVecLinIdentity_2 : ComplexityBounds.SubringCoeffCondition (F (F R) * R ^ 2 + R) (U.map (algebraMapIffMul γ).mulVecLin) :=
    aevalEqSpan.trans (Submodule.span_mono fun w h => ⟨h.1, fun i => AckLeAckLtAckRightTheory.subringMono (h.2 i) le_self_add⟩)
  have hMulVecLinIdentity : D.IntegralIdentityLogCondition (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) := ⟨hTorConditionCanonicalHeights.1, hTorConditionCanonicalHeights.2.1, TorCondition.arithmeticActionMemSubmodule hA.2.2⟩
  have hom : ∀ x, algebraMapIffMul γ * ad D.L ℚ x = ad D.L ℚ (algebraMapIffMul γ *ᵥ x) * algebraMapIffMul γ := (existsEqNegOfNatSmul hγ).2.2.1
  have hCIdentity_2 : U.map (algebraMapIffMul γ).mulVecLin ≤ D.cenImpl (U.map (algebraMapIffMul γ).mulVecLin) := by
    rintro _ ⟨w, hw, rfl⟩
    refine cenIff.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ad D.L ℚ (algebraMapIffMul γ *ᵥ u) *ᵥ (algebraMapIffMul γ *ᵥ w) = 0
    rw [mulVec_mulVec, ← hom u, ← mulVec_mulVec, differentiableOnIdentity u hu w hw, mulVec_zero]
  have mvPolynomialInProof_9 := ((ssImpl D _ (U.map (algebraMapIffMul γ).mulVecLin) (U.map (algebraMapIffMul γ).mulVecLin) sl).2.2.2 hMulVecLinIdentity_2).2.2.2.2.1 _ hMulVecLinIdentity hCIdentity_2
  have Q : ContainsSpecialLinearImpl (F (F R)) := (s.1.trans (succHG g R)).trans (succHG g _)
  have tendstoGtAtTop : R ≤ A 0 (F (F R)) := (succHG g R).trans (succHG g _)
  have r2 : R ^ 2 ≤ A 1 (F (F R)) := finrankEqSubmodule Q tendstoGtAtTop (coeffEqSupport Q (by decide))
  have addBound : F (F R) * R ^ 2 ≤ A 2 (F (F R)) := evalGtIdentity Q (powIdentity_2 le_rfl) (up r2)
  have zMod_4 : F (F R) * R ^ 2 + R ≤ A 3 (F (F R)) := ad Q addBound (up tendstoGtAtTop)
  have hboundaryEq : F (F (F R) * R ^ 2 + R) ≤ F (F (F (F R))) := g.mono ((up zMod_4 (by decide : 3 ≤ 9)).trans (g.le _))
  have hideal : F (F (F (F R))) ≤ casesZero F R := matrixAckMembership g (i := 4) (j := 0) le_rfl
  exact ⟨γ, hγ, arithmeticActionInProof_17 hγ c, fun j => AckLeAckLtAckRightTheory.subringMono (mvPolynomialInProof_9 j.1) (hboundaryEq.trans hideal)⟩
theorem redLieClosure (lieClosure : PureShimura.F.LieClosureCondition) : SubmoduleCompletionCondition_2 := fun F g red ssImpl D R y s sp =>
  ⟨existsSubMembershipSubgroupEquiv g red ssImpl lieClosure s sp, fun _ a q q' => aevalIff_85 g s sp a q q'⟩
theorem lieInProof_50 : SubmoduleCompletionCondition_2 := redLieClosure (submoduleIffSubmodule lieInProof_3 lieInProof_6)
end PureShimuraBounds.MatrixNatCastNatAbsTheory
