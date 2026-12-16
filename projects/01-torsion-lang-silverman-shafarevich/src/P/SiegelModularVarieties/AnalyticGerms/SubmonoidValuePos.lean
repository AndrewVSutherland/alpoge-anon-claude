import P.SiegelModularVarieties.AnalyticGerms.RealAnalysisLemmas
import P.SiegelModularVarieties.AnalyticGerms.TotalDegreeMulSym
import P.SiegelModularVarieties.AnalyticGerms.MvPolynomialNeMetric
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticGerms.OnePosMvPolynomial
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
import P.SiegelModularVarieties.AnalyticGerms.Pre

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.C
open SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition SiegelModularVarieties.CountImpl SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem submonoidValuePos (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (padicIntDistinct : ModularOptimalSubvarieties.SubmoduleCardCondition_6) (coreInProof_12 : SubmoduleSymCondition) (hValuationSubringGtPowerSeries : IdealCondition) : BinaryPolynomialTopCondition := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound⟩ δ e V he ⟨𝒢, submonoidInProof, rfl⟩ T S v hT hS hc
  have al := MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight
  obtain ⟨F, f1, f2⟩ := mvPolynomialEqZero_16 𝒢
  obtain ⟨c, k1Impl, k2Impl⟩ := mvPolynomialIffMatrix (g := g)
  obtain ⟨X, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6⟩ := ackBound al δ e (tailIdentity _ _ ▸ hb)
  have subIsSymm : ∀ t, sym (isTranscendenceBasisEqTrdeg (τ t)) = τ t := fun t => symIdentity_2 (ofNatCond_2 t).1.1
  have hs : ∀ t, isTranscendenceBasisEqTrdeg (τ t) ∈ submoduleInProof_11 g := fun t => show sym _ ∈ pNeEval g from (subIsSymm t).symm ▸ (ofNatCond_2 t).1
  have cd : Fintype.card (countInProof_3 g) = 16 * g ^ 4 := by simp; ring
  choose k k3 k4 using fun n : F => (submonoidInProof n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => dvdRflAlg p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := countImpl (φ := fun (n : F) z => eval (spanBound M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    unfoldENNRealTendstoHcont al padicIntDistinct K (y := fun t => isTranscendenceBasisEqTrdeg (τ t)) (continuous_pi fun p => c3Impl.matrix_elem _ _)
    (fun t t' h => ofNatCond ((subIsSymm t).symm.trans ((congrArg sym h).trans (subIsSymm t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (coreInProof_12 g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * spanBound M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X x2Impl
      ((casesOnInProof_4 I L _ 0 _ 0).2.2.1 ((casesOnInProof_4 I L b δ 0 0).2.2.2.1 _ _ n.1 htFinrankBound ((k4 n).totalDegree_le.trans (k3 n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [mvPolynomialIdentity_2 (k4 n), subIsSymm]
      simp [(ofNatCond_2 t).2])
    (fun l a => (casesOnInProof_4 I L b 4 0 0).2.2.2.1 _ (fun (p : matrixInProof_34 g) t => τ t p.1.1 p.1.2) (c l a) (fun p => dvdRflMk _ _) (k1Impl l a)) powBoundInProof_2
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [k2Impl, subIsSymm, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (matrixIff_35 _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, valuePos_6,
        ← tailIdentity]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 powBoundInProof_8))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := mvPolynomialNeMetric (Q := fun d σ => (∀ P ∈ 𝒢, eval (spanBound M σ) P = 0) ∧ intermediateFieldAlgebraicClosure (matrixInProof_174 d) (matrixInProof_45 σ))
    (fun d z h => ⟨f2 _ h.1, (k2Impl d z).1 h.2⟩) ((hValuationSubringGtPowerSeries g).1.mem_nhds (hs _)) a3
  rw [subIsSymm, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, metricMembership_2 _ _ _ this⟩

end SiegelOptimalBounds.C
