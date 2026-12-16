import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.DerivationLeArithmeticAction
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem detLogLeArithmeticAction (l2Impl : TendstoFilterCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (charZeroSymplecticGroup : CharZeroSymplecticGroupCondition) (symInProof_5 : LieIntegralBoundCondition) (symInProof_7 : SubDerivationCondition) (symInProof_6 : LieSubmoduleSubmoduleCondition_4) (symInProof_8 : IsOpenIsConnectedCondition_5) (germ : LieMvPolynomialCondition_2)
    (tan : UltrafilterDerivationCondition) (least : SubmoduleSubmoduleLieCondition) (fin : SubfieldAddSubmonoidCondition) (mulIdentity_16 : SubfieldAlgebraicIndependent_2) (symInProof_12 : SubfieldAlgebraicIndependent_4) (symInProof_10 : SubfieldPolynomialCondition) (subsingletonElimInProof_2 : SubfieldMatrixCondition_5) (denseInProof_3 : SubmoduleMeasureCondition) (memSubringIdentity : MvPowerSeriesHasSumCondition)
    (symInProof_11 : InrLinearIndependentCondition) (aevalIdentity_179 : SubmonoidMatrixSubfieldCondition) {g r M L : ℕ} {c₀ : elimAddCases g r M} (X : MatrixIsOpenConvexIsConnectedData g r M L c₀) (hΛ : ∀ γ ∈ subgroupInProof_5 g r M, baseVarInProof γ)
    {K : Subfield ℂ} (hKc : IsAlgClosed K) {𝒢 : Set (MvPolynomial (Fin X.n) ℂ)} (h𝒢 : 𝒢.Finite)
    (overInProof_25 : ∀ P ∈ 𝒢, Over K P) (hIdealIdentity_39 : Ideal.span 𝒢 = X.P)
    (hR : ∀ j, ∃ R, R ≠ 0 ∧ OverCoeffCondition K R ∧ ∀ v ∈ X.U.Ω, subInProof_4 R (fun p => X.U.x v (X.C.f p)) (X.U.x v j) = 0)
    {z : ℕ} (D : Fin z → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (σ : AlgebraicNumbersCondition (g + r) → ℂ)
    {v : submoduleInProof_9 (g + r)} (hvImpl : v ∈ X.U.Ω) {y : matrixSymplecticGroup (g + r) ℂ} (hy : y.det ≠ 0)
    (hToBlocksEqSym : y.toBlocks₁₂ = sym (fun p => σ p.1) * y.toBlocks₂₂)
    (hDy : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v)
    (hind : LinearIndependent ℂ fun j k => D j (X.U.x v (X.ι k))) :
    ∃ 𝔫, OptimalSubvarieties.SubSubmoduleCondition 𝔫 (sym v) ∧
      (∀ j, ∃ Δ ∈ evalEqCoeff 𝔫 (sym v), differentiableOnGtFderiv (F.totalDegreeEqAeval (co M) c₀) (sym v) Δ = fun k => D j (X.U.x v (X.ι k))) ∧
      OptimalSubvarieties.minpolyIdentity 𝔫 (sym v) + z ≤ sSupAlgebraicIndependent K σ + finrankLeMinpoly K (co M (sym v)) ∧
      (∃ T₀ ∈ OptimalSubvarieties.submoduleSubmodule 𝔫 (sym v), ∀ c k, co M T₀ k / co M T₀ c ∈ K) ∧
      ∀ 𝔮 T₁, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T₁ → F.detLog (detEqUniv g r) (co M) K (sym v) ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔮 T₁) →
        ∃ γ ∈ subgroupInProof_5 g r M, ∃ hAckBound_7, numberFieldHeight (derivationInProof γ.1) 𝔫 hAckBound_7 ∧ hAckBound_7 ≤ 𝔮 ∧ OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 (sym v)) := by
  classical
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  have hAnalyticAtEqAnalyticAtPiIff : ∀ u ∈ X.U.Ω, ∀ j, AnalyticAt ℂ (fun u => X.U.x u j) u := fun u hu => analyticAt_pi_iff.1 (X.U.analyticAtGtPolynomial u hu)
  obtain ⟨n₁, n₂, a, hai, hn₁, hIsAlgebraicIdentity_12, hSym_9⟩ := symInProof_12 _ _ _ K σ (fun k => co M (sym v) k / co M (sym v) c₀)
    fun q : nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r) => y q.1 q.2
  obtain ⟨Q, TrdegOverCondition, s, idealIdentity, hS, hsa, hga, hQ, isIntegralInProof_183, isLeftInProof_7, hIdealIdentityAevalIdentity, hMvPolynomialIdentity_10, hδ⟩ := aevalIdentity_179 _ _ _ _ X.U X.v1 X.C K 𝒢 a
    (fun p => σ p.1) y v hvImpl X.mu.sep X.full h𝒢 overInProof_25 (hIdealIdentity_39 ▸ X.evalIdentity_18) hai
    (fun p => hIsAlgebraicIdentity_12 _ (isAlgebraic_algebraMap (⟨σ p.1, (le_sup_right : _ ≤ K ⊔ _)
      (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))⟩ : ↥(K ⊔ Subfield.closure _))))
    (fun j => hIsAlgebraicIdentity_12 _ (by
      obtain ⟨R, h1, h2, h3⟩ := hR j
      refine isAlgebraicAdjoin_3 (sup_le_sup_left (Subfield.closure_mono ?_) K) (symInProof_10 _ K (fun u p => X.U.x u (X.C.f p))
        (fun u => X.U.x u j) v R (analyticAt_pi_iff.2 fun p => hAnalyticAtEqAnalyticAtPiIff v hvImpl _) (X.C.chartImpl v (hW v hvImpl))
        (hAnalyticAtEqAnalyticAtPiIff v hvImpl j).continuousAt h1 h2 (Filter.mem_of_superset (X.U.isOpen.mem_nhds hvImpl) h3))
      rintro _ ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := X.cf p
      exact Or.inr ⟨k, by simp only [hk, (X.rat v hvImpl).2]; rfl⟩)) (fun i j => hSym_9 (i, j)) hy hToBlocksEqSym
  obtain ⟨⟨hIsOpenEqIsOpenBall, hDrestrict, ha⟩, ⟨hs, hg⟩, aevalElim_16, honeImpl⟩ := id hS
  have mvPowerSeriesPderiv : ∀ w ∈ TrdegOverCondition, s w ∈ X.U.Ω := fun w hw => (aevalElim_16 w hw).1.2.1
  have differentiableAtInProof_33 : ∀ u ∈ X.U.Ω, (X.C.subgroupInProof_15 u).det ≠ 0 := fun u hu => (X.C.ne _ (hW u hu)).2
  set c0 : (Fin n₁ ⊕ Fin n₂ → ℂ) → matrixSymplecticGroup (g + r) ℂ := fun w => idealIdentity w * (X.C.subgroupInProof_15 (s w))⁻¹ with hMulIdentity_34
  have hc0 : AnalyticOnNhdMatrixCondition ℂ c0 TrdegOverCondition := fun i j w hw => analyticAtGtMul (fun i j => hg i j w hw)
    (analyticAtGt_19 (fun i j => AnalyticAt.comp (g := fun u => X.C.subgroupInProof_15 u i j) (X.C.subgroupInProof_30 i j _ (mvPowerSeriesPderiv w hw)) (hs w hw))
      (differentiableAtInProof_33 _ (mvPowerSeriesPderiv w hw))) i j
  have hcd : ∀ w ∈ TrdegOverCondition, (c0 w).det ≠ 0 := fun w hw => by
    simp only [c0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (aevalElim_16 w hw).2 (inv_ne_zero (differentiableAtInProof_33 _ (mvPowerSeriesPderiv w hw)))
  have hD0 : ∀ j, matrixInProof_35 ℂ c0 a (fun i => D j (a i)) = 0 := fun j => hδ (D j) (fun t ht => (hK t).1 ht j) (hDy j)
  obtain ⟨sk, μ, aevalCoeff_5, hμ⟩ := subsingletonElimInProof_2 _ _ K a (subringIdentity c0) hai hIdealIdentityAevalIdentity
  have hdn := denseInProof_3 _ _ _ K a c0 D sk μ hai hK
    (fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hc0 i j a ha) (hcd a ha) aevalCoeff_5 hμ hD0
  obtain ⟨hMulIdentity_16, hom⟩ := memSubringIdentity _ _ c0 TrdegOverCondition a sk μ hIsOpenEqIsOpenBall hDrestrict.isPreconnected ha hc0 hcd (fun i p q => by
    obtain ⟨-, P, hP, -, h⟩ := hIdealIdentityAevalIdentity i p q
    exact ⟨_, h, P, hP, fun w hw => hw⟩) aevalCoeff_5 (fun i k => (hμ i k).1) hdn
  set A := X.C.subgroupInProof_15 v * y⁻¹ with gam_3
  have hAy : A * y = X.C.subgroupInProof_15 v := by rw [← hga, honeImpl, hsa]
  have hA : A.det ≠ 0 := fun h0 => differentiableAtInProof_33 v hvImpl (by rw [← hAy, det_mul, h0, zero_mul])
  obtain ⟨e1, e2, e3Impl, e4⟩ := subringIdentityMembership_2 hIsOpenEqIsOpenBall ha hc0 hA hdn hMulIdentity_16 hom
  have hend := fin g r _ _ X.U X.v1 X.C Q TrdegOverCondition a s idealIdentity A X.mu X.full hS
  have hc : (fun w => A * idealIdentity w * (X.C.subgroupInProof_15 (s w))⁻¹) = fun w => A * c0 w := funext fun w => Matrix.mul_assoc _ _ _
  simp only [hc] at hend
  obtain ⟨S, Γ, 𝔩, 𝔫, hM, hn, hsecImpl, hmdImpl⟩ := hend e2 e3Impl e4
  rw [hsa] at hmdImpl
  obtain ⟨𝒩, subringInProof_503, hKN, -, hN⟩ := mulIdentity_16 _ K a hai
  have hch : ∀ j n, D j (X.U.x v n) = fderiv ℂ (fun u => X.U.x u n) v (fderiv ℂ s a fun i => D j (a i)) := fun j n => by
    have := (hN _ ((subringInProof_503 _).2 (isIntegralInProof_183 n))).2.2.2 (D j) fun t ht => (hK t).1 ht j
    rw [fderiv_fun_comp (g := fun u => X.U.x u n) a (hAnalyticAtEqAnalyticAtPiIff _ (mvPowerSeriesPderiv a ha) n).differentiableAt (hs a ha).differentiableAt,
      hsa] at this
    exact this
  obtain ⟨E, hE, logHeightLeFinrank⟩ := (symInProof_11 _).1 _ _ z (sym v) (fun i => subringIdentity (fun w => A * c0 w) i a) (fun j i => D j (a i))
    (fun i => by
      rw [e1]
      exact (symInProof_11 _).2 _ _ A y _ (hAy ▸ differentiableAtInProof_33 v hvImpl) hToBlocksEqSym (hAy ▸ X.C.flag v hvImpl) (hMvPolynomialIdentity_10 i))
    (fun j => by rw [subringIdentityEqZero_4, matrixIdentity_258 A fun i j => hc0 i j a ha, hD0, Matrix.mul_zero, Matrix.zero_mul])
    (Fintype.linearIndependent_iff.2 fun l hl => Fintype.linearIndependent_iff.1 hind l (funext fun k => by
      have h1 := congrArg (fderiv ℂ (fun u => X.U.x u (X.ι k)) v)
        (isLeftInProof_7 (∑ j, l j • fun i => D j (a i)) fun i => by simpa using congrFun hl i)
      simp only [map_sum, map_smul, map_zero, ← hch] at h1
      simpa using h1))
  obtain ⟨hNormalIdentity, hsub, -⟩ := hn.inlEqMvPolynomial _ ⟨_, hsecImpl a ha, congrArg sym hsa⟩
  have hws : ∀ w ∈ TrdegOverCondition, sym (s w) ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 (sym v) := fun w hw => hsub ⟨_, hsecImpl w hw, rfl⟩
  have hcoImpl : ∀ u ∈ X.U.Ω, co M (sym u) = co M (sym u) c₀ • fun k => X.U.x u (X.ι k) := fun u hu => funext fun k => by
    rw [Pi.smul_apply, (X.rat u hu).2, smul_eq_mul, F.totalDegreeEqAeval, mul_div_cancel₀ _ (X.rat u hu).1]
  refine ⟨𝔩, hNormalIdentity, fun j => ⟨sym (fderiv ℂ s a fun i => D j (a i)), ?_, funext fun k => ?_⟩, ?_, ?_,
    fun 𝔮 T₁ hq hloc => ?_⟩
  · have h0 : a + (0 : ℂ) • (fun i => D j (a i)) = a := by simp
    have hl : HasDerivAt (fun t : ℂ => a + t • fun i => D j (a i)) (fun i => D j (a i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fun i => D j (a i)).const_add a
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    have := tan g r 𝔩 (fun t => s (a + t • fun i => D j (a i)))
      (AnalyticAt.comp_of_eq (g := s) (f := fun t : ℂ => a + t • fun i => D j (a i)) (hs a ha)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) h0) (by
        rw [h0, hsa]
        exact (ht.eventually (hIsOpenEqIsOpenBall.mem_nhds ha)).mono fun t h => hws _ h)
    rw [h0, hsa, show deriv (fun t : ℂ => s (a + t • fun i => D j (a i))) 0 = _ from
      ((hs a ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm).deriv] at this
    exact this
  · set w := fderiv ℂ s a fun i => D j (a i) with hw
    have h1 := derivEqFderiv (hAnalyticAtEqAnalyticAtPiIff v hvImpl (X.ι k)).differentiableAt (sym w)
    rw [symEqV] at h1
    rw [hch, ← h1]
    have ht : Tendsto (fun t : ℂ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℂ => v + t • w by fun_prop).tendsto 0
    refine Filter.EventuallyEq.deriv_eq ((ht.eventually (X.U.isOpen.mem_nhds hvImpl)).mono fun t h => ?_)
    have h2 : sym v + t • sym w = sym (v + t • w) :=
      ((submoduleInProof_100.map_add v (t • w)).trans (congrArg _ (submoduleInProof_100.map_smul t w))).symm
    simp only [h2, symEqV, (X.rat _ h).2]
  · have h1 := hmdImpl E logHeightLeFinrank
    have h2 := csSupLeSubfieldLe K (co M (sym v)) c₀
    rw [Fintype.card_fin] at hE
    omega
  · obtain ⟨w, hwK, hw⟩ := (dense_pi Set.univ fun _ _ => denseInProof_14 hKc).exists_mem_open hIsOpenEqIsOpenBall ⟨a, ha⟩
    have hxK : ∀ n, X.U.x (s w) n ∈ K := fun n => aMemAlgebraicClosure hKc (p := (Q.P (.inl n)).map (MvPolynomial.eval w))
      (fun h0 => by
        obtain ⟨t, ht⟩ := Q.lc (.inl n)
        have h1 := congrArg (fun p => p.coeff (Q.P (.inl n)).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
        exact (aevalElim_16 w hw).1.1 (by rw [ht, map_mul, h1, zero_mul]))
      (fun k => by rw [Polynomial.coeff_map]; exact evalBoundInProof_2 (hQ _ k) fun i => hwK i trivial) ((aevalElim_16 w hw).1.2.2 (.inl n))
    refine ⟨_, hws w hw, fun c k => ?_⟩
    rw [hcoImpl _ (mvPowerSeriesPderiv w hw), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (X.rat _ (mvPowerSeriesPderiv w hw)).1]
    exact div_mem (hxK _) (hxK _)
  · have := derivationLeArithmeticAction l2Impl mulVecLinArithmeticAction charZeroSymplecticGroup symInProof_5 symInProof_7 symInProof_6 symInProof_8 germ least hM hn hΛ
      (σ := fun w => (s w, fun x => (A * idealIdentity w) x.1 x.2)) hIsOpenEqIsOpenBall hDrestrict ha
      (fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun x => analyticAtGtMul (f := fun _ => A)
        (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) _ _)) hsecImpl hq fun w hw =>
      hloc ⟨X.mu.mem _ (mvPowerSeriesPderiv w hw), by
        rintro _ ⟨k, P, hP, hPK, rfl⟩ h0
        let ψ : (Fin n₁ ⊕ Fin n₂ → ℂ) → ℂ := fun w => MvPolynomial.eval (fun k => X.U.x (s w) (X.ι k)) P
        have h1 : ψ ∈ 𝒩 := by
          have : ψ = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, (fun w => X.U.x (s w) (X.ι i)) ^ m i := by
            funext w
            simp [ψ, MvPolynomial.eval_eq']
          rw [this]
          exact sum_mem fun m _ => mul_mem (hKN _ (hPK m)) (prod_mem fun i _ => pow_mem ((subringInProof_503 _).2 (isIntegralInProof_183 _)) _)
        have h2 : AnalyticOnNhd ℂ ψ TrdegOverCondition := fun w hw => AnalyticAt.aeval_mvPolynomial
          (fun k => AnalyticAt.comp (g := fun u => X.U.x u (X.ι k)) (hAnalyticAtEqAnalyticAtPiIff _ (mvPowerSeriesPderiv w hw) _) (hs w hw)) P
        beta_reduce at h0 ⊢
        rw [hcoImpl v hvImpl, mvPolynomialIdentity_2 hP, mul_eq_zero_iff_left (pow_ne_zero _ (X.rat v hvImpl).1), ← hsa] at h0
        rw [hcoImpl _ (mvPowerSeriesPderiv w hw), mvPolynomialIdentity_2 hP, show MvPolynomial.eval _ P = 0 from
          h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDrestrict.isPreconnected ha ((hN ψ h1).2.2.1 h0) hw, mul_zero]⟩
    rwa [hsa] at this

end OptimalSubvarieties.UniformizingMaps
