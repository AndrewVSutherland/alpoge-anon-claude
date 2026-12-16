import P.SiegelModularVarieties.ThetaValueFields.AnalyticAtGt
import P.SiegelModularVarieties.ThetaValueFields.TendstoGtSym

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.R (algebraicIndependentIffLinear mvPolynomialAevalMem tendstoGtAtTop_29 tendstoGtAtTop_20 tendstoGtAtTop_3 uMembership_4)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : CardZModCondition C m} {g : MatrixMvPolynomialMatrixZeroLocus} {R : PrImpl D g}

theorem prodBound_9 {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {T : Finset κ} (h : T ∈ 𝒯)
    (y : MatrixMvPolynomialCondition D.n ℝ) {s : ℂ} (s0 : s ≠ 0) : ∏ c ∈ T, ‖s * θ y c‖ / ‖s • θ y‖ ≤ castSubsemiringDep D θ 𝒯 y := by
  simp only [norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
  exact Finset.single_le_sum (f := fun T => ∏ c ∈ T, ‖θ y c‖ / ‖θ y‖) (fun _ _ => by positivity) h

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (submoduleInProof_26 g n m)} {Γ : Subgroup (submoduleAddSubmonoid g)} (hX : mvPolynomialInProof_2.CastGtContinuousOnCondition) (h : MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R S Γ) {r : ℝ} {y : Fin n → ℂ}
  {β : ℂ → ZModTailDistSigData g (Fin m)} (B : AnalyticOnNhdSubfieldCondition S r y β)
include h B

theorem analyticAtPiIffAnalyticAtSndGt (i : Fin m) : AnalyticOnNhdPolynomialCondition r y fun u => (β u).2 i := algebraicIndependentIffLinear.2
  ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => by
    obtain ⟨-, φ, a, b⟩ := h.pts _ (B.2 u hu)
    rw [show mvPolynomialEqLam r y u = _ from a, show (β u).2 i = _ from b i]
    exact SiegelModularVarieties.IntegralClosureBounds.aMemO_2.2 fun O k k' => SiegelModularVarieties.IntegralClosureBounds.aMemO_2.1 (mvPolynomialAevalMem φ (h.bas.2 i)) O
      (fun c => by simpa only [finSuccEquivIdentity] using k (finSuccEquiv n c)) k'⟩
include hX
theorem smallPtsGt (Λ : Ls C ζ m₀ l Y') (j : Bool) (a : Λ.A) : AnalyticOnNhdPolynomialCondition r y fun u => Λ.U I.c₀ (R.pt j (β u).1) a := by
  obtain ⟨q, q1Impl, q2Impl⟩ := Λ.small I.c₀
  have k := fun u hu => (h.pts _ (B.2 u hu)).1.2 j
  exact algebraicIndependentIffLinear.2 ⟨fun u hu => AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt j v) a) (analyticAtGt_22 hX R (memOneMemMem h (B.2 u hu)) Λ
    (k u hu).2.1 a) (analyticAt_fst.comp (B.1 u hu)), fun u hu => SiegelModularVarieties.IntegralClosureBounds.aMembership_12 (q1Impl.1.map (mvPolynomialInProof_8 _)) (fun c => by
      rw [Polynomial.coeff_map]
      exact SiegelModularVarieties.IntegralClosureBounds.aevalMemAdjoin _ (fun c => (k u hu).2.2 c ▸ (algebraicIndependentIffLinear.1 (analyticAtPiIffAnalyticAtSndGt h B _)).2 u hu) _)
    ((Polynomial.eval_map _ _).trans (q2Impl _ (k u hu).1 (k u hu).2.1 a))⟩
theorem tendstoGtAtTop_80 {j : Bool} {b : MatrixMvPolynomialCondition D.n ℝ} (hb : subfieldInProof_3 D (fun u => R.pt j (β u).1) b) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : f ∈ D.castGtDet) :
    Tendsto (fun t : ℝ => f (R.pt j (β (t * Complex.I)).1)) atTop (𝓝 (f b)) :=
  (((hX D).2.1 f hf.1).1 b hb.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hb.2, (tendstoGtAtTop_3.eventually uMembership_4).mono fun _ u =>
    ((h.pts _ (B.2 _ u)).1.2 j).1⟩)
omit h B

theorem mvPolynomialIffHyperfilter (matrixIdentity_5 : ExpSpanBoundCondition) (pu : SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation) : SubringCharZeroCondition_2 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ X Y J g R 𝒮 Γ r y k β mapsToIdentity M ⟨⟨T₀, hT, A, _, A0Impl, h1⟩, h2, h3⟩ h P i =>
    ⟨analyticAtPiIffAnalyticAtSndGt h (P.colIdentity i) _, fun ⟨s, hs, hz⟩ => ?_⟩⟩
  choose a ha using fun j => tendstoGtAtTop_29 pu (analyticAtPiIffAnalyticAtSndGt h (P.colIdentity i) j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendstoGtAtTop_20 hz hs)
  have pt := (tendstoGtAtTop_3.eventually uMembership_4).mono fun x u => h.pts _ ((P.colIdentity i).2 _ u)
  have aevalMemSubmodule : ∀ f f' : MvPolynomial (Fin m) ℤ, aeval ξ f = aeval ξ f' → aeval a f = aeval a f' := fun f f' e =>
    have c : ∀ f : MvPolynomial (Fin m) ℤ, Continuous fun x : Fin m → ℂ => aeval x f := fun f =>
      (continuous_eval (map (algebraMap ℤ ℂ) f)).congr fun _ => eval_map _ _ _
    tendsto_nhds_unique_of_eventuallyEq (((c f).tendsto a).comp (tendsto_pi_nhds.2 ha))
      (((c f').tendsto a).comp (tendsto_pi_nhds.2 ha)) (pt.mono fun x ⟨_, φ, _, b⟩ => by
        have := congrArg (val φ) e
        rwa [SiegelModularVarieties.IntegralClosureBounds.mvPolynomialIdentity_3 φ h.bas.2, SiegelModularVarieties.IntegralClosureBounds.mvPolynomialIdentity_3 φ h.bas.2, ← funext b] at this)
  have r1 : ∀ j b, subfieldInProof_3 D (fun u => R.pt j (β i u).1) b → C.θ 3 b I.c₀ ≠ 0 ∧ totalDegreeEqAeval (C.θ 3) I.c₀ b = a ∘ I.u j := fun j b hb => by
    have e : ∀ c, C.θ 3 b c = a (I.u j c) * C.θ 3 b I.c₀ := fun c => tendsto_nhds_unique_of_eventuallyEq
      (tendstoGtAtTop_80 hX h (P.colIdentity i) hb ((powIdentity_2 C).differentiableAtGtTop c)) ((ha _).mul (tendstoGtAtTop_80 hX h (P.colIdentity i) hb ((powIdentity_2 C).differentiableAtGtTop _)))
      (pt.mono fun t u => (div_eq_iff (u.1.2 j).2.1).1 ((u.1.2 j).2.2 c).symm)
    have z : C.θ 3 b I.c₀ ≠ 0 := fun z => (powIdentity_2 C).model.ne b hb.1 (funext fun c => (e c).trans (z ▸ mul_zero _))
    exact ⟨z, funext fun c => (div_eq_iff z).2 (e c)⟩
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · obtain ⟨c, hc⟩ := matrixIdentity_5 D C
    have : ∀ j, ∃ b, subfieldInProof_3 D (fun u => R.pt j (β i u).1) b := fun j => P.lim i j (P.mvPolynomialAeval_4 i j (by
      have e := aevalMemSubmodule (.X (I.χ j) * ∏ c ∈ T₀, .X (I.u j c)) 1 (by simpa [A0Impl t] using h1 j)
      have n0 : ∀ c ∈ T₀, 0 < ‖a (I.u j c)‖ ∧ 0 < ‖a ∘ I.u j‖ := fun c b =>
        have := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (show a (I.χ j) *
          ∏ c ∈ T₀, a (I.u j c) = 1 by simpa using e)) c b)
        ⟨this, this.trans_le (norm_le_pi_norm (a ∘ I.u j) c)⟩
      have p := Finset.prod_pos fun c b => div_pos (n0 c b).1 (n0 c b).2
      refine ⟨_, ((pt.and ((tendsto_finset_prod T₀ fun c b => (ha (I.u j c)).norm.div (tendsto_pi_nhds.2 fun c =>
        ha (I.u j c)).norm (n0 c b).2.ne').eventually_const_le (half_lt_self p))).mono fun x ⟨u, w⟩ => hc _ (u.1.2 j).1 _
          (abs_nonneg (Real.log _)) ((Real.exp_le_exp.2 (neg_abs_le _)).trans ((Real.exp_log (half_pos p)).trans_le
            (w.trans (le_of_eq_of_le ?_ (prodBound_9 hT _ (inv_ne_zero (u.1.2 j).2.1))))))).frequently⟩
      have e := fun c => ((u.1.2 j).2.2 c).trans (div_eq_inv_mul _ _)
      exact Finset.prod_congr rfl fun c _ => congrArg₂ (‖·‖ / ‖·‖) (e c) (funext e)))
    choose b hb using this
    obtain ⟨κ, e⟩ := intermediateFieldIdentity_7 (hb false).1 (hb true).1 (r1 _ _ (hb _)).1 (r1 _ _ (hb _)).1 ((r1 _ _ (hb _)).2.trans
      (.trans (funext fun c => by simpa [z0, sub_eq_zero] using (aevalMemSubmodule (.X (I.u false c) - .X (I.u true c))
        (.X I.z * .X (I.ρ c)) (by simpa using (h2 t).2 c))) (r1 _ _ (hb _)).2.symm))
    exact ⟨κ, _, (r1 _ _ (hb _)).1, hb false, e ▸ hb true⟩
  obtain ⟨b, hb⟩ := P.lim i false e
  obtain ⟨T₁, a1, a2⟩ := (powIdentity_2 C).model.aevalIdentity_3 b hb.1
  obtain ⟨c, a3, a4Impl⟩ := Finset.prod_eq_zero_iff.1 (show ∏ c ∈ T₁, a (I.u false c) = 0 by
    simpa only [map_prod, map_mul, aeval_X, z0, zero_mul] using aevalMemSubmodule (∏ c ∈ T₁, .X (I.u false c)) (.X I.z * .X (I.μ T₁))
      (by simpa using h3 t T₁ a1))
  exact div_ne_zero (Finset.prod_ne_zero_iff.1 a2 c a3) (r1 _ _ hb).1 ((congrFun (r1 _ _ hb).2 c).trans a4Impl)

end PureShimura.H.E
