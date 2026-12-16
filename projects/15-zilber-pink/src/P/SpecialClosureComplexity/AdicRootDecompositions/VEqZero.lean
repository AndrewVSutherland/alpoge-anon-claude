import P.SpecialClosureComplexity.AdicRootDecompositions.SubmoduleMembership
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.PureShimuraVarieties.AdelicGaloisAction.ValuationPrimesSubmoduleSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.MemISupOfMemInvNegOneTheory
open Matrix Finset Complex PureShimura.L PureShimura.LT PureShimura.SpecialClosureComplexity.R ToValInvZpowTheory ProdFilterNotMulProdFilterMemPrimeTheory PureShimura.E.TraceCompCommExtIffMulVecTheory
open InvariantKernel (matrixInProof_8)
open SpecialClosureComplexity (aevalIdentity_2 algebraMapIdentity_3 AevalIdentitySubmoduleSubmodule topInProof_5)
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ} {a : MatrixMvPolynomialCondition D.n ℚ}
theorem cenIdentity (h : a ∈ D.cenImpl U) : ∀ b ∈ aevalIdentity_2 D U, ad D.L ℚ a *ᵥ b = 0 :=
  (submoduleLeW (V := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 fun ω m b u => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← mvPolynomialIff_2.1 m, ← mulVec_mulVec, mulVecDotProductEq, cenIff.1 h b u, neg_zero, mulVec_zero]
theorem xEqZero_35 {n : ℕ} {x : MatrixMvPolynomialCondition n ℂ} (h : x ∈ integralBound ⊥) : x = 0 := (integralBoundLeLinearMap (S := ⊥)).2 (fun a m => by rw [m]; exact map_zero _) h
theorem matrixInProof_693 {n N : ℕ} {A : FlipCondition n ℤ} {α : FlipCondition n ℚ} (h : SubgroupZModCondition.isAlgebraicIff A = (N : ℚ) • α) : MatrixCastCondition N (matrixInProof_8 α) := fun i j => by
  rw [show ((N : ℂ) • matrixInProof_8 α) i j = (A i j : ℂ) by simpa [matrixInProof_8, SubgroupZModCondition.isAlgebraicIff] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ h i j).symm]
  exact isIntegral_intCast _

set_option maxHeartbeats 800000 in
theorem vEqZero_5 (ty : AevalIdentitySubmoduleSubmodule) (el : topInProof_5) (pl : MatrixSubalgebraCondition) : MatrixSubringCondition_8 := by
  intro D
  have addBound_3 := connectedComponentInSubsetReplace lieInProof_3 lieInProof_6 continuousContinuous comapIdentityConnectedComponentIn
  have dimInProof_2 := valuationPrimesSubmoduleSubmodule lieInProof_3 lieInProof_6 addBound_3 (antisymmPowBound lieInProof_3 lieInProof_6 continuousContinuous)
  obtain ⟨c₀, el⟩ := el D
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, ∑ j, (isKillingDistinct D.L ℤ i j).natAbs := ⟨_, rfl⟩
  refine ⟨(K + 2 + 1 + 1) * c₀ + 1, fun y U t B E q e x 𝔱 δ R F gp fa tr rtImpl => ?_⟩
  have nInProof_4 := gp.evalInProof_2.1.1
  have s := integralBoundAevalIdentity dimInProof_2 nInProof_4
  have h := integralBoundIff_2.1 fa
  obtain ⟨⟨t1, t2⟩, t3Impl, univPiFinset⟩ := gp.fullEqSingle
  have tt : zeroLocusGt t ∈ algebraMapIdentity_3 D U t := ⟨t1, valueEqZero_5 _⟩
  have tV : ∀ a ∈ algebraMapIdentity_3 D U t, ∀ b ∈ aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t, ad D.L ℚ a *ᵥ b = 0 := fun a m =>
    sup_le (c := LinearMap.ker (ad D.L ℚ a).mulVecLin) (cenIdentity m.1) fun b k => univPiFinset a m b k.2
  have nV : ∀ a ∈ aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t, ∀ b ∈ aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t, ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D U := fun a m b k => by
    obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 m
    rw [addIdentity_2, add_mulVec, tV a' a2 b k, add_zero]
    obtain ⟨b, b1Impl, b', b2Impl, rfl⟩ := Submodule.mem_sup.1 k
    rw [mulVec_add, mulVecDotProductEq a b', cenIdentity b2Impl.1 a a1, neg_zero, add_zero]
    exact (aevalIdentity_71 nInProof_4.1).2.1 a a1 b b1Impl
  have hTorIdentity : algebraMapIdentity_3 D U t ≤ 𝔱 := fun a m => tr.tor.2.1 ▸ cenIff.2 fun b k => by rw [mulVecDotProductEq, tV a m b (tr.sub.2 k), neg_zero]
  have filterInProof_5 : ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := t2 _ t1 (valueEqZero_5 _)
  have logBound_4 := fun e fa => (ty D U y gp.evalInProof_2.1).2 e (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) x 𝔱 fa ⟨nInProof_4.1.1, fun a m b k => Submodule.mem_sup_left (nV a m b k), by
    obtain ⟨a, a1, a2⟩ := (addBound_3 D U y nInProof_4.1).2.2.1
    rw [submoduleIdentity_9, ← add_sub_cancel a y]
    refine Submodule.add_mem_sup (submoduleIff_2.2 uLeAevalIdentity a1) (submoduleIdentity_4.ge ⟨a2, toRMemSubmodule.2 fun φ => ?_⟩)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecDotProductEq, ← matrixIdentityMapNegEq, subIdentity, sub_mulVec, filterInProof_5, submoduleIff_4.1 (submoduleMembership t1) a a1, sub_zero,
      neg_eq_zero]
    exact funext fun _ => map_zero φ⟩ (fun a m b k => nV a m b (Submodule.mem_sup_left k))
    ⟨tr.sub.1.1, submoduleIff_2.2 le_sup_left tr.sub.1.2⟩ tr.tor.1 tr.tor.2.1 tr.sub.2
  obtain ⟨zMod_4, ε, σ, μ, ν, hMulLeftCancelIdentity, hLeMulOfOneLeRightIdentity, hfInProof_11, hZModKind, hμ, sl, hNeInProof_2, hLeAddLeftIdentity, hPowIdentity_77, zilberPinkConjectureEqToL, kind⟩ := logBound_4 e fa
  have hSubringIdentity_8 : ∀ a ∈ integralBound 𝔱, ∀ b ∈ integralBound (aevalIdentity_2 D U), colIdentity D.L a b ∈ integralBound (aevalIdentity_2 D U) :=
    integralBoundMembership fun a m b k => nV a (tr.sub.2 m) b (Submodule.mem_sup_left k)
  have subringExt : ∀ a ∈ integralBound (algebraMapIdentity_3 D U t), ∀ b ∈ integralBound (aevalIdentity_2 D U), colIdentity D.L a b = 0 := fun a m b k =>
    xEqZero_35 (integralBoundMembership (V := algebraMapIdentity_3 D U t) (W' := ⊥) (fun a m => cenIdentity m.1) a m b k)
  have hSubmoduleMatrix_3 : ∀ P : Submodule ℂ (FlipCondition D.n ℂ), (∀ ω ∈ W.TrdegOverCondition_2 D, matrixInProof_8 ω ∈ P) → ε ∈ P := fun P k =>
    Submodule.span_le.2 (by rintro _ ⟨ω, m, rfl⟩; exact k ω m) hfInProof_11
  have hCenEqLinearMap : ε ∈ cenImpl D.L ℂ := fun a => hSubmoduleMatrix_3 (LinearMap.eqLocus (LinearMap.mulRight ℂ _) (LinearMap.mulLeft ℂ _)) fun ω m =>
    (integralBoundLeLinearMap (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (matrixInProof_8 ω) ∘ₗ matrixInProof_14 D.L ℂ) (LinearMap.mulRight ℂ (matrixInProof_8 ω) ∘ₗ matrixInProof_14 D.L ℂ))).2
      (fun b _ => by
        change matrixInProof_8 ω * ad D.L ℂ (linearMapCompLeft _ b) = ad D.L ℂ (linearMapCompLeft _ b) * matrixInProof_8 ω
        rw [algebraMapIdentity_14]; exact (ofRealIdentity_7 _ _).symm.trans ((congrArg matrixInProof_8 (m b)).trans (ofRealIdentity_7 _ _))) (toCMemIntegralBound.2 fun _ => trivial)
  have comapAlgebraMap_12 : ∀ a b, colIdentity D.L a (ε *ᵥ b) = ε *ᵥ colIdentity D.L a b := fun a b => by rw [colIdentity, colIdentity, mulVec_mulVec, mulVec_mulVec, hCenEqLinearMap]
  have hIntegralBoundIdentity : ∀ V : CoeffConstantZeroCondition D.n, (∀ ω ∈ W.TrdegOverCondition_2 D, ∀ a ∈ V, ω *ᵥ a ∈ V) → ∀ a ∈ integralBound V, ε *ᵥ a ∈ integralBound V := fun V k a m =>
    hSubmoduleMatrix_3 ((integralBound V).comap ((mulVecBilin ℂ ℂ).flip a)) fun ω o => integralBoundBound (fun b u => matrixIdentity_62 ω b ▸ qParamIff (k ω o b u)) a m
  have hIntegralBoundEqColIdentity : ∀ a ∈ integralBound 𝔱, ε *ᵥ a ∈ integralBound 𝔱 := fun a m => yMemT R fun b k => by rw [comapAlgebraMap_12, colIdentity, (R.mulEqDiagonal_2 b k).1 a m, mulVec_zero]
  have hMemEigenspaceIff := hIntegralBoundIdentity _ fun ω o => aevalIdentityMembership_8 (U := U) (mvPolynomialIff_2.2 o)
  have ez := traceLeCard R h.id fun a m => h.specIdentity_2 s (hSubringIdentity_8 a m)
  obtain ⟨i, hi⟩ : ∃ i, e *ᵥ R.z i = R.z i := by_contra fun d => by
    have k : ∀ b, e *ᵥ b ∈ integralBound 𝔱 := fun b => by
      rw [← sub_add_cancel b (∑ j, R.π j *ᵥ b), mulVec_add, mulVec_sum]
      refine add_mem (yMemT R fun a m => by rw [← h.specIdentity_2 s (hSubringIdentity_8 a m), colIdentity, (R.mulEqDiagonal_2 a m).1 _ (R.dec b).1, mulVec_zero])
        (sum_mem fun j _ => ?_)
      obtain ⟨r, k⟩ := primrecGtEncode R j b
      rw [← k, mulVec_smul, (ez j).resolve_left fun k => d ⟨j, k⟩, smul_zero]
      exact zero_mem _
    obtain ⟨a, a1, a0⟩ := h.ex
    exact a0 (h.xEqZero_6 s a1 fun b m => (R.mulEqDiagonal_2 _ (m ▸ k b)).1 _ (a1 ▸ k a))
  have efImpl : ∀ τ : ℂ ≃+* ℂ, e *ᵥ τ ∘ R.z i = τ ∘ R.z i → e.map τ = e := fun τ k => by_contra fun d => (R.continuousLinearMapProj i).1 (by
    rw [← hi, colIdentity_2, mulVec_mulVec, h.supportIdentity s (h.map τ fun τ _ => integralBoundMembership_2 τ) (Ne.symm d), zero_mulVec, ← colIdentity_2, hi] at k
    exact funext fun j => (map_eq_zero τ).1 (congrFun k j).symm)
  have hIntegralBoundEqSubmodule : μ ∈ integralBound 𝔱 := hμ ▸ hIntegralBoundEqColIdentity _ (integralBoundMembership_2 σ (Submodule.smul_mem _ _ (comapIdentityMemIntegralBound tr.tor.1.2.2)))
  have hRangeRestrictIdentity : ε *ᵥ μ = μ := by rw [hμ, mulVec_mulVec, hMulLeftCancelIdentity]
  refine ⟨⟨fun a m => valuationBound fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h.specIdentity_2 s (hSubringIdentity_8 a m) _).symm,
    fun i j hi d d' => ?_, le_trans (by omega) zMod_4⟩, fun a b => have := rtImpl.pt.2.2.1; TendstoImplicitFunctionOfProdTheory.zMemF fun τ elimMono => congrFun₂ (efImpl τ (by
      rwa [show τ ∘ R.z i = R.z i from funext fun j => elimMono _ ((rtImpl.pr i).2.2.2.1 j)])) a b, efImpl starRingAut ?_, ε, μ, ?_⟩
  · by_cases m : colIdentity D.L (R.z i) (R.z j) ∈ integralBound 𝔱
    · refine by_contra fun z => d' (R.inj _ _ fun a k => ?_)
      have := (R.mulEqDiagonal_2 a k).1 _ m
      rw [colIdentity, arithmeticEqMvPolynomial, ((R.mulEqDiagonal_2 a k).2 i).1, ((R.mulEqDiagonal_2 a k).2 j).1, matrixMapSmulEq, smul_mulVec, mulVec_smul, ← add_smul, smul_eq_zero] at this
      rw [((R.mulEqDiagonal_2 a k).2 i).2, eq_neg_iff_add_eq_zero, add_comm]
      exact this.resolve_right fun o => z (by rw [o, mulVec_zero])
    · exact sl _ _ _ (by rw [← hi, mulVec_mulVec, hLeMulOfOneLeRightIdentity]) (fun a k => ⟨⟨_, Module.End.mem_eigenspace_iff.2 ((R.mulEqDiagonal_2 a k).2 i).1⟩, _,
        Module.End.mem_eigenspace_iff.2 ((R.mulEqDiagonal_2 a k).2 j).1⟩) (tNotMem R i) rfl m
  · obtain ⟨r, k⟩ := primrecGtEncode R (R.valuationSubringInProof_2 i) (starRingAut ∘ R.z i)
    rw [← (rtImpl.pr i).2.2.2.2.1, show (R.π i).map star *ᵥ _ = _ from (colIdentity_2 starRingAut _ _).symm, (R.continuousLinearMapProj i).2.1] at k
    rw [← k, mulVec_smul, (ez _).resolve_right fun o => (R.continuousLinearMapProj i).1 ?_]
    have := h.arithmeticActionImpl s (hSubringIdentity_8 _ (R.co i).1) hi
    rw [show e *ᵥ ad D.L ℂ _ *ᵥ _ = _ from h.specIdentity_2 s (s.sub _ (hi ▸ h.le _)) _, o, colIdentity, colIdentity, colIdentity, mulVec_zero, valueEqZero, zero_mulVec,
      ((R.mulEqDiagonal_2 _ (R.co i).1).2 i).1, arrIdentity] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  suffices ∃ (w : GL (Fin D.n) ℂ) (q' : ℕ), q' ≤ _ ∧ μ - e *ᵥ μ ∈ integralBound (algebraMapIdentity_3 D U t) ∧ w ∈ G D.L ℂ ∧ (∀ b, e *ᵥ b = b → w.1 *ᵥ b = b) ∧
      (∀ a ∈ integralBound 𝔱, w.1 *ᵥ a = a) ∧ 0 < q' ∧ MatrixCastCondition q' w.1 ∧ MatrixCastCondition q' w⁻¹.1 ∧ (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧
      (∀ k ∈ G D.L ℂ, k ∈ comapIffValuation_2 {e} → (∀ a ∈ integralBound (algebraMapIdentity_3 D U t), k ∈ rangeIdentity_2 a) → w.1 * k.1 = k.1 * w.1) ∧
      ∀ v, w.1 *ᵥ v = v → ε *ᵥ v = v → ∀ b, e *ᵥ b = b → e *ᵥ colIdentity D.L v b = colIdentity D.L v b by
    obtain ⟨w, q', a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4, hGcdDvdRightIdentity⟩ := this
    refine ⟨w, q', a1, ⟨hMulLeftCancelIdentity, hLeMulOfOneLeRightIdentity, hCenEqLinearMap, fun ω m => ?_⟩, ⟨hIntegralBoundEqSubmodule, hRangeRestrictIdentity, topUniqueMulVecMulVec ?_, fun z => ?_, a2, hTorIdentity⟩, a3,
      valuationBound fun j => (mulVec_mulVec _ _ _).symm.trans (a4Impl _ (h.eeImpl _)), fun a m => ⟨ackBound_2 a m, ?_⟩, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe, fun k g =>
        ⟨fun p p' => iffSubmoduleMemBot.2 fun _ m => m ▸ hMulLeMulOfNonnegLeftIdentity_4 k g p p', fun a a0 singleIdentity p => iffSubmoduleMemBot.2 fun _ m => m ▸ valuationBound fun j => s.ext fun b => ?_⟩⟩
    · exact (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε))).2 (by
        rintro _ ⟨ω, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((hZModKind ω m).imp fun _ => Eq.symm)) (submoduleMembership_63 m))).imp fun _ => Eq.symm
    · have : ad D.L ℂ (σ ∘ (-I • comapIdentity x)) = σ.mapMatrix (-I • ad D.L ℂ (comapIdentity x)) := by
        rw [← matrixMapSmulEq]; exact ext fun i j => by simp [ad, Matrix.sum_apply]
      rw [hμ, valueEqZero_120 hCenEqLinearMap, Commute.mul_pow (hCenEqLinearMap _), this, ← map_pow, smul_pow, comapIdentityIdentity (yMemPts tr.tor.1.1), pow_three ε, hMulLeftCancelIdentity, hMulLeftCancelIdentity,
        neg_pow, I_pow_three]
      norm_num
    · obtain ⟨v, ⟨⟨v, rfl⟩, v2⟩, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.2 ((Nat.zero_le _).trans_lt zilberPinkConjectureEqToL).ne')
      have := (h.arithmeticActionImpl s (hSubringIdentity_8 μ hIntegralBoundEqSubmodule) (h.eeImpl v)).symm.trans (Module.End.mem_eigenspace_iff.1 v2)
      rw [z, colIdentity, valueEqZero, zero_mulVec, one_smul] at this
      exact v0 this.symm
    · change w⁻¹.1 *ᵥ a = a
      nth_rw 1 [← ackBound_2 a m]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have mvPolynomialIff : ∀ k ∈ G D.L ℂ, k ∈ comapIffValuation_2 {w.1} ⊓ rangeIdentity_2 a → ∀ b, e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b := fun k g p =>
      mvPolynomialIffMatrix h s g a0 singleIdentity p.2.1 fun x => hGcdDvdRightIdentity _ (by rw [mulVec_mulVec, iffSubmoduleMemBot.1 p.1 _ rfl, ← mulVec_mulVec, a4Impl _ (h.eeImpl _)]) (by
        rw [mulVec_mulVec, iffSubmoduleMemBot.1 g.2 _ hCenEqLinearMap, ← mulVec_mulVec, mulVec_mulVec x, hLeMulOfOneLeRightIdentity])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mvPolynomialIff k g p, h.mulBoundInProof, h.mulBoundInProof, topEqAlg g, topEqAlg g, h.mulBoundInProof, mvPolynomialIff _ (inv_mem g) (inv_mem p)]
  rcases kind with ⟨⟨μ, rfl⟩, ev⟩ | ⟨ev, baseInProof_2⟩
  · obtain ⟨c', hMemEigenspaceIff_2⟩ := aevalEqZero_16 R hNeInProof_2 hPowIdentity_77
    obtain ⟨g, hg⟩ := tor pl rtImpl dvd_rfl rtImpl.pt.2.1 hNeInProof_2 hMemEigenspaceIff_2
    obtain ⟨co, f1, ⟨w, g1, e1, e1'⟩, ⟨⟨k, hk⟩, -⟩, -⟩ := hg (-1) (by norm_num)
    rw [inv_neg_one, ← e1] at e1'
    rw [← e1] at co f1 hk
    have ww : ∀ a, w.1 *ᵥ w.1 *ᵥ a = a := fun a => by
      nth_rw 1 [← e1']
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have hColIdentityIff : ∀ b, w.1 *ᵥ b = b ↔ ∃ u v, u + v = b ∧ e *ᵥ u = u ∧ ∀ a, colIdentity D.L (e *ᵥ a) v = 0 := fun b => by
      refine Iff.trans ?_ ((SetLike.ext_iff.1 ev b).trans (Submodule.mem_sup.trans ⟨fun ⟨_, ⟨u, rfl⟩, v, m, k⟩ =>
        ⟨_, v, k, h.eeImpl u, fun a => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) ⟨a, rfl⟩⟩, fun ⟨u, v, k, p, m⟩ =>
        ⟨u, ⟨u, p⟩, v, (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun ⟨a, o⟩ => o ▸ m a, k⟩⟩))
      refine ⟨fun p => ?_, fun m => iSup_le (a := LinearMap.eqLocus w.1.mulVecLin LinearMap.id) (fun i v m => (co (2 * i) v
        (addLeN.2 (by push_cast; exact Module.End.mem_eigenspace_iff.1 m))).trans (by
          rw [(even_two_mul i).neg_one_zpow]; exact one_smul _ _)) m⟩
      rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℂ), two_smul]
      nth_rw 2 [← p]
      refine (Submodule.mem_comap (f := LinearMap.id + w.1.mulVecLin) (x := b)).1 (hPowIdentity_77.ge.trans (iSup_le fun i v m => ?_) (Submodule.mem_top (x := b)))
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply, mulVecLin_apply, co i v m]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
      · exact Submodule.mem_iSup_of_mem j (by push_cast at m; exact add_mem m (Submodule.smul_mem _ _ m))
      · rw [(odd_two_mul_add_one j).neg_one_zpow, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have presImpl : ∀ f : MatrixMvPolynomialCondition D.n ℂ →+ MatrixMvPolynomialCondition D.n ℂ, Function.Surjective f → (∀ a, f (e *ᵥ a) = e *ᵥ f a) →
        (∀ a b, f (colIdentity D.L a b) = colIdentity D.L (f a) (f b)) → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ f b = f b := fun f o p r b m => by
      obtain ⟨u, v, rfl, k, k'⟩ := (hColIdentityIff b).1 m
      exact (hColIdentityIff _).2 ⟨_, _, (map_add f u v).symm, by rw [← p, k], o.forall.2 fun a => by rw [← p, ← r, k', map_zero]⟩
    have mulBoundInProof : ∀ a b, lamNeZero_2 D.L (w.1 *ᵥ a) b = lamNeZero_2 D.L a (w.1 *ᵥ b) := fun a b => e1' ▸ topEqAlg g1 a b
    have hPowEqMapPow_2 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ σ ∘ b = σ ∘ b := fun σ m =>
      presImpl (σ.toAddMonoidHom.compLeft _) (mulVecDotProduct σ fun a => ⟨a, rfl⟩) (fun a => (colIdentity_2 σ e a).trans (by rw [m]; rfl)) fun a b =>
        (colIdentity_2 σ _ b).trans (congrArg (· *ᵥ _) (ext fun i j => by simp [ad, Matrix.sum_apply]))
    have mulIdentity_5 : ∀ k ∈ G D.L ℂ, k ∈ comapIffValuation_2 {e} → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ k.1 *ᵥ b = k.1 *ᵥ b := fun k g p =>
      presImpl k.1.mulVecLin.toAddMonoidHom (fun a => ⟨k⁻¹.1 *ᵥ a, (mulVec_mulVec a k.1 k⁻¹.1).trans (by rw [k.mul_inv, one_mulVec])⟩)
        (fun a => (mulVec_mulVec a k.1 e).trans (by rw [← iffSubmoduleMemBot.1 p e rfl, ← mulVec_mulVec]; rfl)) (MvPolynomialIsHomogeneousCondition.colIdentity (show MvPolynomialIsHomogeneousCondition D.L k.1 from g.1.1))
    have inrEqPow : MatrixCastCondition q w.1 := fun a b => by
      rw [hk, smul_add, smul_sum, Matrix.add_apply, Matrix.sum_apply]
      refine IsIntegral.add (by
        rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [isIntegral_natCast, isIntegral_zero]) (IsIntegral.sum _ fun j _ => ?_)
      rw [smul_comm]
      refine (IsIntegral.sub ?_ isIntegral_one).mul ((rtImpl.pr j).2.1 a b)
      rcases (k j).even_or_odd with o | o <;> rw [o.neg_one_zpow]
      exacts [isIntegral_one, isIntegral_one.neg]
    refine ⟨w, q, (by omega : q ≤ B + q + 2).trans (Nat.le_self_pow (by omega) _), (sub_eq_zero.2 (h.eeImpl μ).symm).symm ▸ zero_mem _,
      g1, fun b m => (hColIdentityIff b).2 ⟨b, 0, add_zero b, m, fun _ => mulVec_zero _⟩, f1, rtImpl.pt.2.1, inrEqPow, e1'.symm ▸ inrEqPow, fun σ m =>
        valuationBound fun j => mulVecDotProduct σ (P := fun a => w.1.map σ *ᵥ a = w.1 *ᵥ a) (fun a => (colIdentity_2 σ _ a).symm.trans (mulVecAddAddCommEq s ww mulBoundInProof
          (f := σ.toAddMonoidHom.compLeft _) (f' := (σ.symm ∘ ·)) (fun a b k => ?_) (hPowEqMapPow_2 σ m) (hPowEqMapPow_2 σ.symm ?_) a).symm) _,
      fun k g p _ => valuationBound fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact mulVecAddAddCommEq s ww mulBoundInProof (f := k.1.mulVecLin.toAddMonoidHom) (fun a b => (topEqAlg g a b).trans) (mulIdentity_5 k g p)
          (mulIdentity_5 _ (inv_mem g) (inv_mem p)) _, fun v m _ b k => ?_⟩
    · have := mulVecDotProductEq_12 (L := D.L) σ a (σ.symm ∘ b)
      rwa [k, map_zero, show σ ∘ σ.symm ∘ b = b from funext fun _ => σ.apply_symm_apply _] at this
    · exact ext fun a b => σ.symm_apply_eq.2 (congrFun₂ m a b).symm
    · obtain ⟨u, v, rfl, p, p'⟩ := (hColIdentityIff v).1 m
      rw [colIdentity, addIdentity_2, add_mulVec, mulVecDotProductEq v, show ad D.L ℂ b *ᵥ v = 0 from k ▸ p' b, neg_zero, add_zero]
      exact h.colLeSpan u (p ▸ h.le u) b k
  have one : ∀ a ∈ integralBound (aevalIdentity_2 D U), e *ᵥ ε *ᵥ a = ε *ᵥ a := fun a m => by
    obtain ⟨T, -, T1, T2Impl⟩ := s.mulEqSubring
    refine (sum_eq_single e (fun e' m' d => by_contra fun z => ?_) fun d => (d ((T1 e).2 h)).elim).symm.trans (T2Impl _ (hMemEigenspaceIff a m))
    have h' := (T1 e').1 m'
    obtain ⟨r, r1, r2⟩ := h'.cenImpl s (mvPolynomialIff_2.2 hCenEqLinearMap) hMemEigenspaceIff
    have addBound : ε * e' = e' := by
      have := congrArg (· * ε) r2
      simp only [mul_assoc, hMulLeftCancelIdentity, smul_mul_assoc] at this
      rw [r1, ← smul_left_injective ℂ (fun o => z (by rw [mulVec_mulVec, o, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
    have k := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin ⊓ integralBound 𝔱) (LinearMap.range e'.mulVecLin ⊓ integralBound 𝔱)
    have le : ∀ e, ε * e = e → LinearMap.range (mulVecLin e) ⊓ integralBound 𝔱 ≤ (integralBound 𝔱).map ε.mulVecLin := fun e p _ ⟨⟨v, o⟩, m⟩ =>
      ⟨_, m, o ▸ (mulVec_mulVec v ε e).trans (by rw [p]; rfl)⟩
    rw [(Submodule.eq_bot_iff (LinearMap.range e.mulVecLin ⊓ integralBound 𝔱 ⊓ (LinearMap.range e'.mulVecLin ⊓ integralBound 𝔱))).2
      fun _ ⟨⟨⟨v, o⟩, _⟩, ⟨v', o'⟩, _⟩ => by
      rw [← o', mulVecLin_apply, ← h'.eeImpl, show e' *ᵥ v' = e *ᵥ v from o'.trans o.symm, mulVec_mulVec, h'.supportIdentity s h d, zero_mulVec],
      finrank_bot] at k
    have := Submodule.finrank_mono (sup_le (le e hLeMulOfOneLeRightIdentity) (le e' addBound))
    have := (logBound_4 e' (integralBoundIff_2.2 h')).1
    omega
  have vIdentity_4 : ∀ a ∈ integralBound 𝔱, ε *ᵥ a = a → (∀ b, e *ᵥ b = b → colIdentity D.L a b = 0) → a ∈ integralBound (algebraMapIdentity_3 D U t) := fun a m p k => by
    obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 ((integralBoundLeLinearMap (S := integralBound (aevalIdentity_2 D U) ⊔ integralBound (algebraMapIdentity_3 D U t))).2 (fun a m => by
      obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (tr.sub.2 m)
      exact map_add (linearMapCompLeft _) u v ▸ Submodule.add_mem_sup (qParamIff u1) (qParamIff v1)) m)
    have v2 := hIntegralBoundIdentity (algebraMapIdentity_3 D U t) (fun ω o a m => ⟨cenIff.2 fun b k => by
      rw [mulVec_mulVec, ← o, ← mulVec_mulVec, cenIff.1 m.1 b k, mulVec_zero], (mulVec_mulVec a (ad D.L ℚ (zeroLocusGt t)) ω).trans (by
      rw [← o, ← mulVec_mulVec, show ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0 from m.2, mulVec_zero])⟩) v v1
    rw [← p, mulVec_add] at k ⊢
    rwa [h.xEqZero_6 s (one u u1) fun b o => by
      have := k b o
      rw [colIdentity, addIdentity_2, add_mulVec, show _ *ᵥ b = 0 from subringExt _ v2 b (o ▸ h.le b), add_zero] at this
      rw [colIdentity, mulVecDotProductEq, this, neg_zero], zero_add]
  obtain ⟨α, N, hN, hm, ⟨inlInr_2, d0, A, A', hA, hA'⟩, evalFderiv, singleMembership⟩ := (el y nInProof_4.1.1 t (K * B ^ 2) filterInProof_5).2 (by
    simp only [dotProduct, mulVec, mul_sum, hK, Nat.cast_mul, Nat.cast_sum, sum_mul, Nat.cast_pow, Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [mul_left_comm, abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (t3Impl i) (t3Impl j) (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have lieLeNorm : matrixInProof_8 α * matrixInProof_8 α⁻¹ = 1 := by rw [← ofRealIdentity_7, mul_nonsing_inv _ d0.isUnit, matrixEqOne_20]
  have hh : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_8 α) := fun a => (integralBoundLeLinearMap (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (matrixInProof_8 α) ∘ₗ matrixInProof_14 D.L ℂ)
    (LinearMap.mulRight ℂ (matrixInProof_8 α) ∘ₗ matrixInProof_14 D.L ℂ ∘ₗ (matrixInProof_8 α).mulVecLin))).2 (fun b _ => by
      change matrixInProof_8 α * ad D.L ℂ (linearMapCompLeft _ b) = ad D.L ℂ (matrixInProof_8 α *ᵥ linearMapCompLeft _ b) * matrixInProof_8 α
      rw [matrixIdentity_62, algebraMapIdentity_14, algebraMapIdentity_14]; exact (ofRealIdentity_7 _ _).symm.trans ((congrArg matrixInProof_8 (hm.1 b)).trans (ofRealIdentity_7 _ _))) (toCMemIntegralBound.2 fun _ => trivial)
  have cα : ∀ k, k * ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt t)) = ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt t)) * k → k * matrixInProof_8 α = matrixInProof_8 α * k := fun k p =>
    Algebra.adjoin_le (S := (Subalgebra.centralizer ℚ {k}).comap (Algebra.ofId ℚ ℂ).mapMatrix) (by
      rintro _ rfl _ rfl; rwa [algebraMapIdentity_14] at p) evalFderiv k rfl
  have m1 : matrixInProof_8 (α - 1) = matrixInProof_8 α - 1 := matrixEqOne_20 ▸ Matrix.map_sub _ Rat.cast_sub _ _
  have f1 : ∀ b, colIdentity D.L (linearMapCompLeft _ (zeroLocusGt t)) b = 0 → matrixInProof_8 α *ᵥ b = b := fun b p => by
    have := vMemSubmodule_5 (B := α - 1) (fun b o => by rw [sub_mulVec, (singleMembership b).2 o, one_mulVec, sub_self]) 
      ((congrArg (· *ᵥ b) (algebraMapIdentity_14 (zeroLocusGt t))).symm.trans p)
    rwa [m1, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨⟨_, _, lieLeNorm, mul_eq_one_comm.1 lieLeNorm⟩, N, hN.trans ((DivisorsPrimePowOneMemDivisorsTheory.derivIdealSheafIterate_pow_le (DivisorsPrimePowOneMemDivisorsTheory.addLePow_3 (a := K + 2) (b := 1) (by omega) (pow_add (B + q + 2) K 2 ▸
    Nat.mul_le_mul (DivisorsPrimePowOneMemDivisorsTheory.addBound_15 (by omega) K) (Nat.pow_le_pow_left (by omega) 2)) (by rw [pow_one]; omega)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))), vIdentity_4 _ (sub_mem hIntegralBoundEqSubmodule (yMemT R fun a m => by
        rw [← h.specIdentity_2 s (hSubringIdentity_8 a m), colIdentity, (R.mulEqDiagonal_2 a m).1 μ hIntegralBoundEqSubmodule, mulVec_zero])) (by rw [mulVec_sub, hRangeRestrictIdentity, mulVec_mulVec, hLeMulOfOneLeRightIdentity]) fun b p => by
      rw [colIdentity, subIdentity, sub_mulVec]; exact sub_eq_zero.2 (h.arithmeticActionImpl s (hSubringIdentity_8 μ hIntegralBoundEqSubmodule) p), ⟨⟨hh, hh.fderivIdentity lieLeNorm⟩, iffSubmoduleMemBot.2 fun k p => cα k (p _)⟩,
    fun b p => f1 b (subringExt _ (qParamIff tt) b (p ▸ h.le b)), fun a m => f1 a ((R.mulEqDiagonal_2 _ (qParamIff (hTorIdentity tt))).1 a m), inlInr_2, matrixInProof_693 hA, matrixInProof_693 hA',
    fun σ _ => matrixIdentity_94 σ α, fun k g _ p => (cα _ (by
      have : k.1 *ᵥ _ = _ := (p _ (qParamIff tt)).1
      rw [show MvPolynomialIsHomogeneousCondition D.L k.1 from g.1.1, this])).symm, fun v p p' b k => ?_⟩
  have hVIdentityIdentity := vIdentity_4 ν hNeInProof_2 hLeAddLeftIdentity fun b o => by
    obtain ⟨v, m, r⟩ := ev.ge (Submodule.mem_sup_left ⟨b, o⟩)
    rw [← show ε *ᵥ v = b from r, comapAlgebraMap_12, show colIdentity D.L ν v = _ from Module.End.mem_eigenspace_iff.1 m, zero_smul, mulVec_zero]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨a, m, rfl⟩, r⟩ := Submodule.mem_sup.1 (ev.le ⟨v, Module.End.mem_eigenspace_iff.2
    ((valueEqZero_49 (S := ⊥) (fun a m => (congrArg (· *ᵥ v) (algebraMapIdentity_14 a)).trans (vMemSubmodule_5 (A := α - 1) (fun b o => univPiFinset a m b ((singleMembership b).1 (by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero] at o))) (by rw [m1, sub_mulVec, one_mulVec]; exact sub_eq_zero.2 p))) ν hVIdentityIdentity).trans
        (zero_smul _ _).symm), p'⟩)
  exact h.inlEqMvPolynomial s (fun z o => by rw [← r, colIdentity, addIdentity_2, add_mulVec]; exact add_mem (s.sub _ (h.le u) z o) (hSubringIdentity_8 _ (hIntegralBoundEqColIdentity a m) z o)) k

end PureShimura.AdicIndexBounds.MemISupOfMemInvNegOneTheory
