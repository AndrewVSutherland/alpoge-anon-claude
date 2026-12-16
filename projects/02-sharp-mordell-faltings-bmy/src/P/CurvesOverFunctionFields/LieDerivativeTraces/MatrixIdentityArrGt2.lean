import P.CurvesOverFunctionFields.LieDerivativeTraces.ToFunProdGt
import P.CurvesOverFunctionFields.LieDerivativeTraces.FinrankEqGenus
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem matrixIdentityArrGt_9 : DerivationConditionRedCondition := by
  intro cl matrixIdentity_5 arrGt co lo powBoundInProof_222 kl pderivGt rc fractionRingAlgebraMap ratFuncEqTop ilImpl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a₀ hd ha₀
  obtain ⟨θ, hθ⟩ := kl Ω F X
  obtain ⟨-, -, -, -, -, -, par, -, -, mk⟩ := pderivGt L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, -⟩ := mk ∅
  obtain ⟨a, N, hI⟩ := ilImpl L Ω F t ht hg X b S M hM d D hd hD
  have le := fun i => hM.aevalEqPolynomial i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have isOpenMemTarget : ∀ q ∈ X.R 2 0, sSupInProof X 2 b.1 q ≤ 1 → CondSuccCondition b.1 (flipCondition X a₀ q) (∑ x ∈ D, (M.sp x).2.aevalEqZero_4
      (redPar M (M.sp x)) (-1) (M.ratFuncEqTop X 2 q _ / (S.X _).D (redPar M (M.sp x)) ^ (2 : ℤ) * M.red _ (a (cenImpl M x)))) := by
    intro q hq h1
    rw [hθ d a₀ ha₀ ⟨q, hq⟩, ← hθ d a hI.lift, powBoundInProof_222 Ω F X d a D _ N hI.lift hI.rangeMemNonunits q hq]
    refine sumMembership_18 _ fun x hx => ?_
    obtain ⟨-, c2, c3Impl, -, ofNatCond_2, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
    have hvImpl := (univBound hM arrGt ht hg (by omega) hq 1).1 h1 (M.sp x).1
    have v1 := (par (M.sp x) 2 q).1.trans_le hvImpl
    rw [← (par _ 2 q).2 hvImpl, ← hM.polynomialIdentityIdentity _ _ _ v1 ((le _ _).trans c3Impl.le), c2, ← zpow_ofNat]
    refine ofNatCond_2 _ (hM.toValuationAlgebraMapInjRedData.mulLeOne v1 ((le _ _).trans c3Impl.le)) (fun y hy e => ?_) _
    have r1 := ((co Ω F X y _ ((matrixIdentity_5.coord L Ω F t ht X b S M hM.pre (M.sp x)).1 y (Or.inl e)).2).2.2.2.2.2.2.2.2.1
      2 0 q).1 (by simpa using (coeffIff_2 cl).1 hq y)
    have r2 := (((lo Ω F X d a hI.lift).2 y _ (y.evalIdentity_6 cl.ratFunc_3)).2.1
      (hI.rangeMemNonunits.2 y fun h => hy (hD.1 h hx e)) (cenImpl M x)).1
      (y.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop ((hM.par _).1.1 y (Or.inl e)) (y.algebraMapInProof_4 cl.ratFunc _))
    simpa using y.algebraMapInProof_3 cl.unfoldVAdd r1 r2
  intro q hq
  refine ⟨?_, fun hf hS h1 => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.mvPolynomialEqEval_2 X 2 i q
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
    have e : sSupInProof X 2 b.1 q = b.1 c := by rw [(arrGt L Ω F t ht hg X b S M hM).2.2.2.1 2 (by omega) q hq, hi, ← hc]; rfl
    by_cases c0 : c = 0
    · obtain rfl : q = 0 := by simpa [c0, (matrixIdentity_5.vertex L Ω F t ht X b S M hM.pre i).2.2] using hc
      rw [show flipCondition X a₀ 0 = _ from hθ d a₀ ha₀ 0]
      simp
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := (isOpenMemTarget _ (Submodule.smul_mem _ c⁻¹ hq) ((univBound hM arrGt ht hg (by omega) (Submodule.smul_mem _ _ hq) 1).2
      fun i => by
        rw [mulIdentity_170 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
        exact (univBound hM arrGt ht hg (by omega) hq _).1 e.le i)).le
    have e2 := hθ d a₀ ha₀ (c⁻¹ • ⟨q, hq⟩)
    rw [Submodule.coe_smul, map_smul, ← hθ d a₀ ha₀, smul_eq_mul] at e2
    rwa [e2, map_mul, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← e] at this
  · have sp := (ratFuncEqTop L Ω F t ht hg X b S M hM d a D N hI hf).1
    have sec := (((matrixIdentity_5.skel L S).2.2.2.2.2.1 2 0 _ (by simp)).1 (pushEqZero M ▸
      ((arrGt L Ω F t ht hg X b S M hM).2.2.2.2 2 0 (by simp)).1 q hq ((univBound hM arrGt ht hg (by omega) hq 1).1 h1))).1
    choose T T1 T2Impl using fun i => cl.ratFunc_25 L _ (S.X i) (M.ratFuncEqTop X 2 q i * redInProof_2 M a i)
    have := isOpenMemTarget q hq h1
    rw [Finset.sum_congr rfl (g := fun x => (S.X _).finrankBound (M.sp x).2 (M.ratFuncEqTop X 2 q _ * redInProof_2 M a _)),
      ← Finset.sum_image (f := fun β : S.endInProof => (S.X _).finrankBound β.2 (M.ratFuncEqTop X 2 q _ * redInProof_2 M a _)) hD.1,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.sigma T)),
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_sigma] at this
    · simpa [T2Impl, CondSuccCondition] using this
    · exact fun β _ h => T1 _ _ (by simpa using h)
    · intro β _ h
      have h2 := (sp β).2
      have h3 := (coeffIff_2 cl).1 (sec β.1) β.2
      rw [if_neg h, if_neg (by simp [hS]), ← addIffMul co (sp β).1] at h2
      refine cl.ratFunc_16 L _ _ _ _ (β.2.leTransInProof (le_of_eq ?_) (β.2.algebraMapInProof_3 cl.unfoldVAdd h3 h2))
      simp [(matrixIdentity_5.skel L S).2.1, hS]
      ring
    · intro x hx
      obtain ⟨-, -, c3Impl, ofNatCond, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
      have z0 := (S.X _).valueNeZero_19 cl.ratFunc cl.frameCondition cl.derivationCondition _ (sp (M.sp x)).1
      rw [(fractionRingAlgebraMap L Ω F t ht hg X b S M hM d a _ hd hf hI.lift (hI.size _)).1 _ c3Impl.le, ofNatCond,
        (co L _ (S.X _) _ _ (sp (M.sp x)).1).2.2.2.2.2.2.2.2.2, zpow_ofNat]
      congr 1
      field_simp

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
