import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.InlInrSymConditionCondition
import P.SiegelModularVarieties.UniformizingMaps.MatrixIdentity
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial rename)

section
variable {X ι n : Type} {𝒩 : Subring (X → ℂ)}
theorem sumMembership_55 (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) : (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem evalEqZero_8 [Fintype ι] {K : Subfield ℂ} (hK : ∀ t ∈ K, (fun _ => t) ∈ 𝒩) {φ : X → ι → ℂ}
    (h : ∀ i, (fun w => φ w i) ∈ 𝒩) {R : MvPolynomial ι ℂ} (hR : Over K R) : (fun w => eval (φ w) R) ∈ 𝒩 := by
  simp only [MvPolynomial.eval_eq']
  refine sumMembership_55 _ fun α => 𝒩.mul_mem (hK _ (hR α)) ?_
  have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (h i) (α i)
  rwa [Finset.prod_fn] at h1
theorem detMemAdjugate_2 [Fintype n] [DecidableEq n] {N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => N x i j) ∈ 𝒩) :
    (fun x => (N x).det) ∈ 𝒩 ∧ ∀ i j, (fun x => (N x).adjugate i j) ∈ 𝒩 := by
  let N' : Matrix n n 𝒩 := of fun i j => ⟨_, h i j⟩
  let φ : X → 𝒩 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒩.subtype
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert (N'.adjugate i j).2 using 1
    exact funext fun x => (congrFun (congrFun ((φ x).map_adjugate N') i) j).symm
end

theorem evalNeZero_57 {d : Type} {K : Subfield ℂ} {a : d → ℂ} (ha : AlgebraicIndependent K a) {h : MvPolynomial d ℂ}
    (hK : Over K h) (h0 : h ≠ 0) : eval a h ≠ 0 := fun e => by
  have e1 : MvPolynomial.map (algebraMap K ℂ) (∑ α ∈ h.support, monomial α (⟨_, hK α⟩ : K)) = h := by
    simp only [map_sum, MvPolynomial.map_monomial]
    exact h.as_sum.symm
  rw [← e1, MvPolynomial.eval_map] at e
  rw [algebraicIndependent_iff.1 ha _ e, map_zero] at e1
  exact h0 e1.symm

theorem renameInl_10 {d1 d2 : Type} {K : Subfield ℂ} {a : d1 ⊕ d2 → ℂ} {t : ℂ} (h : SubfieldAnalyticAtCondition K (a ∘ .inl) t) : SubfieldAnalyticAtCondition K a t := by
  obtain ⟨P, h0, h1, h2⟩ := h
  refine ⟨P.map (rename (R := ℂ) Sum.inl).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 h0, fun k α => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    change (rename Sum.inl (P.coeff k)).coeff α ∈ K
    by_cases e : (rename Sum.inl (P.coeff k)).coeff α = 0
    · rw [e]; exact K.zero_mem
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact h1 k u
  · rw [← h2, subInProof_4, subInProof_4, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun R => MvPolynomial.eval_rename _ _ R

theorem andMono_5 {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ} {ψ ψ' : (d → ℂ) → ℂ} (h : AnalyticAtMatrixCondition_3 K a ψ)
    (e : ∀ᶠ w in 𝓝 a, ψ w = ψ' w) : AnalyticAtMatrixCondition_3 K a ψ' :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ hw => hw.2 ▸ hw.1⟩

theorem mvPolynomialEqAlgebraMap_7 (c0 : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine) (subringAddBound : IndepCondition_2) {d ι : Type} [Fintype d] [Fintype ι] {K : Subfield ℂ} {a : d → ℂ}
    (ha : AlgebraicIndependent K a) (t : ι → ℂ) (ht : ∀ j, SubfieldAnalyticAtCondition K a (t j)) :
    ∃ (Q : MvPolynomialTotalDegreeCondition_2 d ι) (φ : (d → ℂ) → ι → ℂ), eval a Q.h ≠ 0 ∧ φ a = t ∧ ∀ j, OverCoeffCondition K (Q.P j) ∧
      AnalyticAtMatrixCondition_3 K a (fun w => φ w j) ∧ ∀ᶠ w in 𝓝 a, subInProof_4 (Q.P j) w (φ w j) = 0 := by
  choose P h0 h1 h2 using ht
  obtain ⟨Q, q1Impl, q2Impl⟩ := subringAddBound d ι K P fun j => ⟨h0 j, h1 j⟩
  have q3Impl := evalNeZero_57 ha q1Impl Q.ne
  have r1 : ∀ j, subInProof_4 (Q.P j) a (t j) = 0 := fun j => by
    obtain ⟨n, -, R, e⟩ := (q2Impl j).2.1
    have e1 := congrArg (fun S => subInProof_4 S a (t j)) e
    have e2 : (Polynomial.map (eval a) (P j)).eval (t j) = 0 := h2 j
    simp only [subInProof_4, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, e2,
      zero_mul] at e1
    exact pow_eq_zero_iff'.1 e1 |>.1
  have r2 : ∀ j, subInProof_4 (Polynomial.derivative (Q.P j)) a (t j) ≠ 0 := fun j e => by
    obtain ⟨u, v, e0⟩ := Q.sep j
    have e1 := congrArg (fun S => subInProof_4 S a (t j)) e0
    have e2 := r1 j
    unfold subInProof_4 at e e1 e2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, e, e2, mul_zero,
      add_zero, Polynomial.map_C, Polynomial.eval_C] at e1
    exact q3Impl e1.symm
  choose φ p1 p2 p3Impl _ using fun j => c0 d _ a _ (r1 j) (r2 j)
  exact ⟨Q, fun w j => φ j w, q3Impl, funext p2, fun j => ⟨(q2Impl j).1, ⟨p1 j, _, fun e => r2 j (by simp [e, subInProof_4]), (q2Impl j).1,
    p3Impl j⟩, p3Impl j⟩⟩

theorem powBoundMulIdentity : IndepConditionInlInrCondition := by
  intro u1 primrecGtUnpair c0 powBoundInProof_3 coreInProof_19 subringAddBound mulIdentity_16 existsSubring_8 G m d1 d2 _ _ _ _ _ U v1 C K 𝒢 a σ y v hvImpl sep full fin pMemIdeal evalIdentity_18 ha hσ hx hy hdetImpl flag
  obtain ⟨𝒩, hN, hK, hX, h⟩ := mulIdentity_16 _ K a ha
  have analyticAtGtPolynomial : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have flat : ∀ ψ ∈ 𝒩, SubfieldAnalyticAtCondition K (a ∘ .inl) (ψ a) → ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ ψ a z = 0 := by
    intro ψ hψ ⟨P, p0, p1, p2⟩
    have h1 : (fun w : d1 ⊕ d2 → ℂ => subInProof_4 P (fun i => w (.inl i)) (ψ w)) ∈ 𝒩 := by
      simp only [subInProof_4, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact sumMembership_55 _ fun k => 𝒩.mul_mem (evalEqZero_8 hK (fun i => hX _) (p1 k)) (𝒩.pow_mem hψ k)
    obtain ⟨D, d1, d2, d3⟩ := _root_.eventually_nhds_iff.1
      (((h _ h1).2.2.1 p2).and (analyticAtGtPolynomial ψ hψ).eventually_analyticAt)
    exact powBoundInProof_3.2 _ _ D ψ d2 (fun w hw => (d1 w hw).2) ⟨P, p0, fun w hw => (d1 w hw).1⟩ a d3
  obtain ⟨Q, φ, q1Impl, q2Impl, q3Impl⟩ := mvPolynomialEqAlgebraMap_7 c0 subringAddBound ha (Sum.elim (U.x v) fun x : nonUnitalSubalgebra G × nonUnitalSubalgebra G => y x.1 x.2)
    (by rintro (j | j); exacts [renameInl_10 (hx j), hy _ _])
  obtain ⟨Q', τ, -, t2, t3Impl⟩ := mvPolynomialEqAlgebraMap_7 c0 subringAddBound ha σ fun p => renameInl_10 (hσ p)
  have hFlag : ∀ p, (fun w => τ w p) ∈ 𝒩 := fun p => (hN _).2 (t3Impl p).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d1 ⊕ d2 → ℂ) → m → ℂ, ∀ w j, ξ w j = φ w (.inl j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨idealIdentity, hgm⟩ : ∃ idealIdentity : (d1 ⊕ d2 → ℂ) → matrixSymplecticGroup G ℂ, ∀ w i j, idealIdentity w i j = φ w (.inr (i, j)) :=
    ⟨fun w => of fun i j => φ w (.inr (i, j)), fun _ _ _ => rfl⟩
  have hTendstoEqDist : ∀ j, (fun w => ξ w j) ∈ 𝒩 := fun j => by simp only [hξ]; exact (hN _).2 (q3Impl _).2.1
  have valuationSubringInProof_2 : ∀ i j, (fun w => idealIdentity w i j) ∈ 𝒩 := fun i j => by simp only [hgm]; exact (hN _).2 (q3Impl _).2.1
  have hIsAlgebraicIdentity_2 : ξ a = U.x v := funext fun j => by rw [hξ, q2Impl]; rfl
  have ga : idealIdentity a = y := Matrix.ext fun i j => by rw [hgm, q2Impl]; rfl
  obtain ⟨hW, hμ⟩ := full.all
  obtain ⟨ψ, l1, l2Impl, expLeNorm⟩ := existsSubring_8 G m U C.f sep v hvImpl (C.chartImpl v (hW ▸ hvImpl))
  rw [← hIsAlgebraicIdentity_2] at l1 l2Impl expLeNorm
  have hIsAlgebraicEqIsAlgebraicField : AnalyticAt ℂ ξ a := analyticAt_pi_iff.2 fun j => analyticAtGtPolynomial _ (hTendstoEqDist j)
  have hAnalyticAtEqAnalyticAtPiIff_2 : AnalyticAt ℂ (fun w => ξ w ∘ C.f) a := analyticAt_pi_iff.2 fun p => analyticAtGtPolynomial _ (hTendstoEqDist (C.f p))
  obtain ⟨s, hs⟩ : ∃ s : (d1 ⊕ d2 → ℂ) → submoduleInProof_9 G, s = ψ ∘ fun w => ξ w ∘ C.f := ⟨_, rfl⟩
  have as : AnalyticAt ℂ s a := hs ▸ l1.comp (f := fun w => ξ w ∘ C.f) hAnalyticAtEqAnalyticAtPiIff_2
  have mulBoundInProof : s a = v := by rw [hs]; exact l2Impl
  have hZImpl : ∀ z, z ∈ U.x '' U.Ω ↔ ∀ P ∈ 𝒢, eval z P = 0 := fun z => by
    rw [← evalIdentity_18.2, MvPolynomial.zeroLocus_span]; rfl
  have e1 : ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w := by
    filter_upwards [hIsAlgebraicEqIsAlgebraicField.continuousAt.eventually expLeNorm, fin.eventually_all.2 fun P hP =>
      (h _ (evalEqZero_8 hK hTendstoEqDist (pMemIdeal P hP))).2.2.1 ((hZImpl _).1 ⟨v, hvImpl, hIsAlgebraicIdentity_2.symm⟩ P hP)] with w k1Impl k2Impl
    rw [hs]
    exact k1Impl ((hZImpl _).2 k2Impl)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w ∧ s w ∈ U.Ω ∧
      AnalyticAt ℂ s w ∧ (∀ x : nonUnitalSubalgebra G × nonUnitalSubalgebra G, AnalyticAt ℂ (fun w => idealIdentity w x.1 x.2) w) ∧ eval w Q.h ≠ 0 ∧
      (idealIdentity w).det ≠ 0 ∧ ∀ j, subInProof_4 (Q.P j) w (φ w j) = 0 from
    e1.and ((as.continuousAt.eventually (U.isOpen.mem_nhds (mulBoundInProof ▸ hvImpl))).and (as.eventually_analyticAt.and
      ((eventually_all.2 fun x : nonUnitalSubalgebra G × nonUnitalSubalgebra G => (analyticAtGtPolynomial _ (valuationSubringInProof_2 x.1 x.2)).eventually_analyticAt).and
        (((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne q1Impl).and
          (((analyticAtGtPolynomial _ (detMemAdjugate_2 valuationSubringInProof_2).1).continuousAt.eventually_ne (ga ▸ hdetImpl)).and (eventually_all.2 fun j => (q3Impl j).2.2)))))))
  choose n hn using full.isTranscendenceBasisEqTrdeg
  obtain ⟨E, hE⟩ : ∃ E : (d1 ⊕ d2 → ℂ) → (d1 ⊕ d2 → ℂ) → matrixSymplecticGroup G ℂ, ∀ w z, E w z = matrixInProof_35 ℂ idealIdentity w z -
    idealIdentity w * ∑ k, fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : matrixSymplecticGroup G ℂ) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ w ∈ ball a ε, (∀ z, matrixInProof_35 ℂ (fun w => idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹) w z = E w z * (C.subgroupInProof_15 (s w))⁻¹) ∧
      ∀ i, subringIdentity (fun w => idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹) i w = E w (Pi.single i 1) * (idealIdentity w)⁻¹ := by
    intro w hw
    obtain ⟨k1Impl, k2Impl, k3, k4, -⟩ := hb w hw
    have g0Impl := (C.ne _ (hW ▸ k2Impl)).2
    have u := isUnit_iff_ne_zero.2 g0Impl
    have g1 : AnalyticOnNhdMatrixCondition ℂ (fun w => C.subgroupInProof_15 (s w)) {w} := fun i j x hx => by
      rw [hx]
      exact AnalyticAt.comp (g := fun v => C.subgroupInProof_15 v i j) (f := s) (C.subgroupInProof_30 i j _ k2Impl) k3
    have g2 : AnalyticOnNhdMatrixCondition ℂ idealIdentity {w} := fun i j x hx => by rw [hx]; exact k4 (i, j)
    have continuousLinearMapInProof : ∀ z, matrixInProof_35 ℂ (fun w => idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹) w z = E w z * (C.subgroupInProof_15 (s w))⁻¹ := fun z => by
      have c1 := C.conn _ (hW ▸ k2Impl) (fderiv ℂ s w z)
      simp only [hμ, Pi.one_apply, inv_one, one_smul] at c1
      have c2 : ∀ k, fderiv ℂ (fun y => U.x y (C.f k)) (s w) (fderiv ℂ s w z) • C.B k (s w) =
          fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : matrixSymplecticGroup G ℂ) := fun k => by
        have c3Impl : (fun w => ξ w (C.f k)) =ᶠ[𝓝 w] (fun y => U.x y (C.f k)) ∘ s :=
          (isOpen_ball.eventually_mem hw).mono fun x hx => (congrFun (hb x hx).1 _).symm
        rw [c3Impl.fderiv_eq, fderiv_comp w (analyticAt_pi_iff.1 (U.analyticAtGtPolynomial _ k2Impl) _).differentiableAt k3.differentiableAt]
        congr 1
        exact Matrix.ext fun i j => by rw [hn k i j _ k2Impl, k1Impl]; rfl
      rw [((u1 ℂ _ {w}).1 _ _ _ _ _ g2 (((u1 ℂ _ {w}).2.2 _ _ g1).2.2 fun x hx => by rw [hx]; exact g0Impl)).2 w rfl,
        (primrecGtUnpair ℂ _ _ _ w z g1 g0Impl).1, matrixIdentity_78 (f := C.subgroupInProof_15) (fun i j => (C.subgroupInProof_30 i j _ k2Impl).differentiableAt)
          k3.differentiableAt, c1, Matrix.nonsing_inv_mul_cancel_left _ _ u, hE, Matrix.sub_mul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.mul_assoc]
      simp only [c2]
    exact ⟨continuousLinearMapInProof, fun i => by
      rw [subringIdentity, continuousLinearMapInProof, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ u]⟩
  have hSubmoduleMatrixEqPos : ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → ∀ j, fderiv ℂ (fun w => ξ w j) a z = 0 :=
    fun z hz j => flat _ (hTendstoEqDist j) (by simpa only [hIsAlgebraicIdentity_2] using hx j) z hz
  have isNonarchimedeanFactorial := key a (mem_ball_self hε)
  refine ⟨Q, ball a ε, s, idealIdentity, ⟨⟨isOpen_ball, convex_ball a ε, mem_ball_self hε⟩,
    ⟨fun w hw => (hb w hw).2.2.1, fun i j w hw => (hb w hw).2.2.2.1 (i, j)⟩, fun w hw => ?_, ?_⟩, mulBoundInProof, ga,
    fun j => (q3Impl j).1, fun j => andMono_5 ((hN _).1 (hTendstoEqDist j)) (e1.mono fun w hw => (congrFun hw j).symm),
    fun z hz => ?_, fun i p q => ?_, fun i => ?_, fun δ hδ e => ?_⟩
  · obtain ⟨k1Impl, k2Impl, -, -, k5, k6, frameInProof_6⟩ := hb w hw
    refine ⟨⟨k5, k2Impl, ?_⟩, k6⟩
    rintro (j | j)
    · rw [← frameInProof_6 (.inl j), ← hξ, ← k1Impl]; rfl
    · rw [← frameInProof_6 (.inr j), ← hgm]; rfl
  · rw [ga, mulBoundInProof, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hdetImpl)]
  · have h1 : fderiv ℂ (fun w => ξ w ∘ C.f) a z = 0 := by
      rw [show (fun w => ξ w ∘ C.f) = fun w p => ξ w (C.f p) from rfl,
        fderiv_pi fun p => (analyticAtGtPolynomial _ (hTendstoEqDist (C.f p))).differentiableAt]
      exact funext fun p => hSubmoduleMatrixEqPos z hz _
    rw [hs, fderiv_comp a l1.differentiableAt hAnalyticAtEqAnalyticAtPiIff_2.differentiableAt, ContinuousLinearMap.comp_apply, h1, map_zero]
  · refine andMono_5 (ψ := fun w => (E w (Pi.single i 1) * (idealIdentity w)⁻¹) p q) ((hN _).1 ?_)
      (Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => congrFun (congrFun ((key w hw).2 i).symm p) q)
    simp only [hE, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv, smul_eq_mul, of_apply, matrixInProof_35]
    exact sumMembership_55 _ fun l => 𝒩.mul_mem (𝒩.sub_mem ((h _ (valuationSubringInProof_2 p l)).1 i) (sumMembership_55 _ fun l' => 𝒩.mul_mem (valuationSubringInProof_2 p l')
      (sumMembership_55 _ fun k => 𝒩.mul_mem ((h _ (hTendstoEqDist _)).1 i) (hTendstoEqDist _))))
      (𝒩.mul_mem ((h _ (detMemAdjugate_2 valuationSubringInProof_2).1).2.1 (ga ▸ hdetImpl)) ((detMemAdjugate_2 valuationSubringInProof_2).2 l q))
  · have hz : ∀ j, (Pi.single (.inr i) 1 : d1 ⊕ d2 → ℂ) (.inl j) = 0 := fun j => Pi.single_eq_of_ne Sum.inl_ne_inr 1
    have evalEqOne : ∀ p q, (fun w => sym (τ w) p q) ∈ 𝒩 := fun p q => by
      by_cases e : p ≤ q
      · simp only [sym, of_apply, dif_pos e]; exact hFlag _
      · simp only [sym, of_apply, dif_neg e]; exact hFlag _
    rw [isNonarchimedeanFactorial.2, hE, ← t2]
    simp only [hSubmoduleMatrixEqPos _ hz, zero_smul, Finset.sum_const_zero, Matrix.mul_zero, sub_zero]
    refine coreInProof_19 G _ idealIdentity τ a _ (fun p q x hx => by rw [hx]; exact analyticAtGtPolynomial _ (valuationSubringInProof_2 p q))
      (analyticAt_pi_iff.2 fun p => analyticAtGtPolynomial _ (hFlag p)) ?_ (ga ▸ hdetImpl) ?_
    · refine (eventually_all.2 fun x : Fin G × Fin G => (h _ (𝒩.sub_mem (valuationSubringInProof_2 (.inl x.1) (.inr x.2))
        (sumMembership_55 Finset.univ fun l => 𝒩.mul_mem (evalEqOne x.1 l) (valuationSubringInProof_2 (.inr l) (.inr x.2))))).2.2.1 ?_).mono fun w hw =>
          Matrix.ext fun p q => sub_eq_zero.1 (hw (p, q))
      rw [← ga, ← t2] at flag
      exact sub_eq_zero.2 (congrFun (congrFun flag x.1) x.2)
    · rw [fderiv_pi fun p => (analyticAtGtPolynomial _ (hFlag p)).differentiableAt]
      exact funext fun p => flat _ (hFlag p) (by simpa only [t2] using hσ p) _ hz
  · have h1 : matrixInProof_35 ℂ idealIdentity a (fun i => δ (a i)) = y.map δ :=
      Matrix.ext fun i j => ((h _ (valuationSubringInProof_2 i j)).2.2.2 δ hδ).symm.trans (by rw [← ga]; rfl)
    have h2 : ∀ k, fderiv ℂ (fun w => ξ w (C.f k)) a (fun i => δ (a i)) • (of fun i j => ξ a (n k i j) : matrixSymplecticGroup G ℂ) =
        δ (U.x v (C.f k)) • C.B k v := fun k => by
      rw [← (h _ (hTendstoEqDist (C.f k))).2.2.2 δ hδ, hIsAlgebraicIdentity_2]
      congr 1
      exact Matrix.ext fun i j => (hn k i j v hvImpl).symm
    rw [isNonarchimedeanFactorial.1, hE, h1, ga]
    simp only [h2]
    rw [← e, sub_self, Matrix.zero_mul]

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
