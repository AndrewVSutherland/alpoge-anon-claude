import P.MumfordTateHeights.SymplecticBlockEmbeddings.InlInr

set_option autoImplicit false
open PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory (submoduleInProof_35 inlInr_2 adjoinMembership mulLePow_21 powBoundInProof_201 mvPolynomialGt_2 mvPolynomialGt)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinearImpl R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.Ab
open Matrix PureShimura.L PureShimura.SymplecticEmbeddings PureShimura.PadicPlaces.M
open SiegelModularVarieties (matrixSymplecticGroup derivationInProof idealMvPowerSeries_2)
open E (snocLast)
variable {g : ℕ} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {y : MatrixMvPolynomialCondition D.n ℝ} {U V : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : SiegelModularVarieties.Pt g} {k k' : snocLast}
  {O : ValuationSubring ℂ}
theorem submoduleInProof_395 (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (base : SiegelModularVarieties.SubringBaseCondition) (a1 : SiegelModularVarieties.FromBlocksUCondition) (dbImpl : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) (addBound_3 : F.LieSubmoduleCondition)
    (dimInProof_2 : F.LieValuationPrimesCondition) (t1 : CoreConditionSpanInsertCondition) {S : EvenAevalIdentityValuationData} (pl : ValuationSubringComapCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (ge : SubfieldSubringCondition S) {D : Dt} {U₀ : CoeffConstantZeroCondition D.n} {c₀ matrixInProof_11 subalgebraMatrixOfReal gam_2 cF R₁ : ℕ}
    (injectiveIdentity : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime_2 D c₀) (re : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime_3 D matrixInProof_11) (mvPolynomialSubring : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subalgebraInProof_47 S D subalgebraMatrixOfReal) (tor : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomial_6 S D U₀ gam_2) (fl : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialMem_2 S D U₀ cF)
    (avImpl : ∀ g ≤ matrixInProof_11, inlInr_2 R₁ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialPrime S D g)) (sp : ∀ g ≤ R₁, inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialSubmodule g)) (lc : ∀ g ≤ R₁, inlInr_2 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialMem_3 D g c₀))
    (r₀ : R₁ ≤ R₀) (_ : subalgebraMatrixOfReal ≤ R₀) (_ : gam_2 ≤ R₀) (_ : cF ≤ R₀) (_ : (isKillingDistinct D.L ℤ).det.natAbs ≤ R₀) : submoduleInProof_35 30 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.binaryPolynomialMem S D U₀) := by
  classical
  choose! isAdicCompleteIdeal_2 A₀ avImpl using avImpl
  choose! cS S₀ sp using sp
  choose! algebraMapInProof L₀ lc using lc
  obtain ⟨E, E₀, hE⟩ : ∃ E ≤ PureShimuraBounds.A 20 R₀, ∀ p ≤ matrixInProof_11, ∀ q ≤ isAdicCompleteIdeal_2 p, ((algebraMapInProof q).factorial + (gam_2 + gam_2 + (1 + isAdicCompleteIdeal_2 p +
      (cF + 2) * isAdicCompleteIdeal_2 p + (q + q + 1) + 2) * cS q + (isAdicCompleteIdeal_2 p).factorial + ((isKillingDistinct D.L ℤ).det.natAbs + subalgebraMatrixOfReal))) * algebraMapInProof q ≤ E :=
    ⟨_, le_rfl, fun p p₀ q q₀ => by
      have := (A₀ p p₀).trans r₀
      have := q₀.trans this
      have := S₀ q (q₀.trans (A₀ p p₀))
      have := L₀ q (q₀.trans (A₀ p p₀))
      exact (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))⟩
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y hy k η i h U V d => ?_⟩
  have ex := (addBound_3 D U y d.2.1.1).1
  have totalDegreeIffEval := Nat.find_spec ex
  have aevalEqZero := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at totalDegreeIffEval aevalEqZero
  have logLeSubmodule : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, totalDegreeIffEval, Bd.fin logLeSubmodule totalDegreeIffEval.1 ?_⟩
  obtain ⟨g₀, g0Impl, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, avImpl⟩ := avImpl g₀ g0Impl y k U N ρ₀ τ₀ i₀ r i u₀ r1 totalDegreeIffEval
  obtain ⟨N', n1, n2Impl⟩ := mvPolynomialSubring y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, t3Impl⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, hZeroLtOneDistinct, hCLeMax, -, hDLeMax⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace avImpl : ∀ σ ∈ matrixInProof_61 k', ∃ u v, (S.C D).SrcTgtCoreConditionToRData σ y y u ∧ SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ InsertUnionCondition U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := existsNeIffModel (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (avImpl σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have pMemIdeal : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (avImpl σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, s3Impl⟩ := injectiveIdentity y i.1
  have lm : V ⊔ U ≤ D.subDep y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (matrixInProof_61 k')) (k₁ : snocLast), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeightImpl H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : valuationSubringInProof l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeightImpl H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        submoduleAddSubmonoid U ρ τ k₂ b → submonoidInProof_5 D.L P.O (((algebraMapInProof g).factorial * (t * t' * b * (isAdicCompleteIdeal_2 g₀).factorial * ((isKillingDistinct D.L ℤ).det.natAbs * N') : ℕ)) ^ algebraMapInProof g)
          (integralBound U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨b1Impl, -, b2Impl, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ DimFinrankCondition D.L P.O t₁ (integralBound (zzImpl y)) (ssImpl (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(hDLeMax l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (t3Impl l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := detLog l1 l2Impl submoduleInProof_36 t1 P i le d u.re (Nat.factorial_ne_zero _) hm avImpl
      (fun N => finiteDimensionalMemMatrix l1 l2Impl base a1 dbImpl c2 f1 (pMemIdeal _ le_rfl f)) (lc g (g1.trans (A₀ _ g0Impl)) P.O) ⟨⟨(s3Impl V U d).1, (s3Impl V U d).2.1, b1Impl,
        inf_le_left.trans (by rw [← d.2.2.1, integralBoundIdentity_2])⟩, ⟨fun a m b q => integralBoundEqZero_4 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, integralBoundIdentity_2, integralBoundIdentity_2, ← sup_assoc]), integralBoundEqZero_4 d.2.2.2.1⟩, s2, b2Impl⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b q1Impl q2Impl q3Impl q4Impl => h4 k₂ b _ q1Impl q2Impl q3Impl q4Impl (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', addBound_2, kLeFinrank⟩ := kLeCutOutInWeight f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace kLeFinrank := kLeFinrank.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at kLeFinrank
  obtain ⟨b, b1Impl, b2Impl⟩ := sp g (g1.trans (A₀ _ g0Impl)) k₂ τ _ (pMemIdeal _ le' addBound_2.1) (valuationPrimes_2 l1 u.re) (singleLeSumMemUniv addBound_3 u ((dimInProof_2 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace b1Impl := b1Impl.trans (Nat.pow_le_pow_left (Nat.add_le_add_right kLeFinrank 2) _)
  have b0Impl := b2Impl.1.1
  have d0 := (Int.natAbs_pos (a := (isKillingDistinct D.L ℤ).det)).2 fun z => detNeZero (R := ℚ) D.mem (by rw [mulLeCast ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have idealQuotient := le_mul_of_one_le_right (zero_le_two.trans logLeSubmodule) o
  have hMap_6 := logLeSubmodule.trans idealQuotient
  have logMax_2 : Bd _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans logLeSubmodule)).trans_eq (pow_one _).symm)
  have bp : ∀ a, Bd _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ logMax_2.pow a :).subringLinearMap (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → Bd _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans logLeSubmodule) idealQuotient _)
  refine le_trans (Bd.subringLinearMap (((Bd.coeffEqSupport hMap_6 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).subringLinearMap (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le hCLeMax)).subringLinearMap (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).starIdentity hMap_6).pow _)).subringLinearMap dg).mul (bp _)).starIdentity hMap_6).pow _ |>.subringLinearMap b1Impl)).mul
        (Bd.coeffEqSupport hMap_6 _) |>.mul ((Bd.coeffEqSupport hMap_6 _).mul (up n2Impl)))).pow _) (aevalEqZero _ (addGtCard totalDegreeIffEval (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans hMap_6) (hE g₀ g0Impl g g1))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨addBound_2.1, fun σ s => Subgroup.mem_iInf.1 (addBound_2.2 σ s) _⟩ b1Impl b2Impl⟩
end PureShimura.BinaryPolynomialImpl.Ab
end
end
