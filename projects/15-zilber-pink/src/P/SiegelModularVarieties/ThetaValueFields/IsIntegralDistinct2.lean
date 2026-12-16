import P.SiegelModularVarieties.ThetaValueFields.MvPolynomialIffHyperfilter2
import P.SiegelModularVarieties.ThetaValueFields.IsIntegralDistinct
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.R (dLePow finrankPos evalEqZero_18)

theorem isIntegralDistinct (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (h3 : SiegelModularVarieties.IntegralClosureBounds.H3Impl) (f2 : ThetaFunctions.NumberFieldLamCondition) (matrixIdentity_5 : ExpSpanBoundCondition) : SubringCharZeroCondition_4 := by
  rintro D C ζ mvPolynomialInProof_7 m n ⟨ce, evalMemMul⟩
  obtain ⟨c, hC⟩ := matrixIdentity_5 D C
  obtain ⟨e, he⟩ := dLePow m ce (|c| * (C.r 3 + 1))
  refine ⟨e, fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ subringInProof_17 hX hY submonoidEnd_2 W hW p hp ⟨q, a, q0, q1Impl, ha⟩ => ?_⟩
  obtain ⟨⟨hz, hr⟩, φ, f1, hLogEqLogNatCastNonneg_2⟩ := submonoidEnd_2.pts p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, finSuccEquivIdentity]
  have hvImpl : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [SiegelModularVarieties.IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ N) (submonoidEnd_2.bas.2 i), SiegelModularVarieties.IntegralClosureBounds.padicValNatIdentity, hLogEqLogNatCastNonneg_2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a4Impl⟩ := h3 _ L T subringInProof_17.basis _ (subringInProof_17.hs i).1
      have ackBound_2 := evalEqZero_18 φ (subringInProof_17.hs i).aMembership (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hvImpl] at ackBound_2
      have := SiegelModularVarieties.ThetaGaloisAction.isIntegralLeNatDegree a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a4Impl _ _ (one_le_pow₀ one_le_two) (subringInProof_17.hs i) k)).1) _ ackBound_2
      exact ⟨this.1, this.2.trans (a2 ▸ finrankPos subringInProof_17 i)⟩
  obtain ⟨k, k1Impl, k2Impl, k3⟩ := SiegelModularVarieties.ThetaGaloisAction.finrankEqLog_2 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast subringInProof_17.pos.ne')
  have k4 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (k3 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hinImpl : C.subalgebraInProof k x := ⟨hτ, k1Impl, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ k4 _) mvPolynomialInProof_7.2, fun c c₁ => by
    have := div_mem (k4 (I.u false c)) (k4 (I.u false c₁))
    rwa [hr c, hr c₁, totalDegreeEqAeval, totalDegreeEqAeval, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.DerivationMvPolynomialCondition k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← totalDegreeEqAeval, ← hr c, mul_assoc]
    refine ⟨k3 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have mvPolynomialInProof_9 : ∀ x ∈ subringInProof_12 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [SiegelModularVarieties.IntegralClosureBounds.valInProof _ hx, SiegelModularVarieties.IntegralClosureBounds.valInProof _ hx]; rfl
    have b1Impl := (subringInProof_17.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [mvPolynomialInProof_9 _ (SiegelModularVarieties.IntegralClosureBounds.aMembershipSubringMembershipMem T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [mvPolynomialInProof_9 _ (subringInProof_17.hs _).aMembership, hvImpl] at b1Impl
    have b2Impl : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1Impl.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, n2Impl⟩ := he X Y _ W hX hY hW (by simpa using k2Impl)
  refine ⟨(evalMemMul _ k _ hinImpl ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨hValuePos_3, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (powIdentity_2 C).model.aevalIdentity_3 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (prodBound_9 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (n2Impl.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) hValuePos_3 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((powIdentity_2 C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)

end PureShimura.H.E
