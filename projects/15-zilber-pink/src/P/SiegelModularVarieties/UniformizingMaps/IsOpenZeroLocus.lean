import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.P
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition

def submoduleCompletion (φ : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ HsInProof, φ u ≤ C * Real.exp (C * u.im)

theorem expBound_91 {C C' t : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le h0

theorem submoduleCompletion_8 {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ HsInProof, φ u ≤ C * Real.exp (C * u.im)) : submoduleCompletion φ :=
  ⟨|C|, abs_nonneg C, fun u hu => (h u hu).trans (expBound_91 (le_abs_self C) (abs_nonneg C) (le_of_lt hu))⟩

theorem submoduleCompletion.mono {φ ψ : ℂ → ℝ} (h : submoduleCompletion ψ) (k : ∀ u ∈ HsInProof, φ u ≤ ψ u) : submoduleCompletion φ :=
  let ⟨C, h0, h1⟩ := h
  ⟨C, h0, fun u hu => (k u hu).trans (h1 u hu)⟩

theorem submoduleCompletionGtC (c : ℝ) : submoduleCompletion fun _ => c :=
  ⟨|c|, abs_nonneg c, fun u hu => (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_exp (mul_nonneg (abs_nonneg c) (le_of_lt hu))))⟩

theorem submoduleCompletion.add {φ ψ : ℂ → ℝ} (h : submoduleCompletion φ) (k : submoduleCompletion ψ) : submoduleCompletion fun u => φ u + ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, mvPolynomialInProof, k1Impl⟩ := k
  refine ⟨C + D, add_nonneg h0 mvPolynomialInProof, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  have a : Real.exp (C * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  have b : Real.exp (D * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [h1 u hu, k1Impl u hu, mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b mvPolynomialInProof]

theorem submoduleCompletion.mul {φ ψ : ℂ → ℝ} (h : submoduleCompletion φ) (k : submoduleCompletion ψ) (p : ∀ u, 0 ≤ ψ u) : submoduleCompletion fun u => φ u * ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, mvPolynomialInProof, k1Impl⟩ := k
  have cd := mul_nonneg h0 mvPolynomialInProof
  refine ⟨C * D + C + D, by linarith, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  refine (mul_le_mul (h1 u hu) (k1Impl u hu) (p u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)

theorem cardMembership_14 {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℝ) (h : ∀ i, submoduleCompletion (φ i)) : submoduleCompletion fun u => ∑ i ∈ s, φ i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submoduleCompletionGtC 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem submoduleCompletionGtMvPolynomial {d : Type} [Fintype d] {a : ℂ → d → ℂ} (h : submoduleCompletion fun u => ‖a u‖) (R : MvPolynomial d ℂ) :
    submoduleCompletion fun u => ‖MvPolynomial.eval (a u) R‖ := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using submoduleCompletionGtC ‖c‖
  | add p q hp hq => exact (hp.add hq).mono fun u _ => by rw [map_add]; exact norm_add_le _ _
  | mul_X p i hp =>
    refine (hp.mul h fun _ => norm_nonneg _).mono fun u _ => ?_
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a u) i) (norm_nonneg _)

theorem normLeRange {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (q : MvPolynomial d ℂ) (w : d → ℂ) (y : ℂ)
    (h0 : MvPolynomial.eval w (P.leadingCoeff * q) ≠ 0) (h : subInProof_4 P w y = 0) :
    ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) *
      (‖MvPolynomial.eval w q‖ * ‖MvPolynomial.eval w (P.leadingCoeff * q)‖⁻¹) + 1 := by
  rw [map_mul] at h0
  have analyticAtInProof := left_ne_zero_of_mul h0
  have q0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
  have e1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) analyticAtInProof
  have e2 := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) analyticAtInProof
  have b := (Polynomial.IsRoot.norm_lt_cauchyBound (p := P.map (MvPolynomial.eval w))
    (Polynomial.leadingCoeff_ne_zero.1 (e1 ▸ analyticAtInProof)) h).le
  have s : (Finset.range P.natDegree).sup (fun i => ‖(P.map (MvPolynomial.eval w)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval w (P.coeff i)‖₊) (fun _ _ => zero_le) hi
  rw [Polynomial.cauchyBound, e1, e2] at b
  have b2Impl := b.trans (add_le_add (div_le_div_of_nonneg_right s zero_le) le_rfl)
  have b3Impl : ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) /
      ‖MvPolynomial.eval w P.leadingCoeff‖ + 1 := by simpa using NNReal.coe_le_coe.2 b2Impl
  refine b3Impl.trans_eq ?_
  rw [map_mul, norm_mul, mul_inv, mul_comm _ ‖MvPolynomial.eval w q‖⁻¹, mul_inv_cancel_left₀ q0, div_eq_mul_inv]

theorem pNeNatDegree : PolynomialDifferentiableCondition := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.powDvdIdeal
  have g1 : submoduleCompletion fun u => ‖(β u).1‖ := submoduleCompletion_8 fun u hu => (hC u hu).1
  have g2 : submoduleCompletion fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := submoduleCompletion_8 fun u hu => (hC u hu).2
  have continuousLinearMapInProof : ∀ j, submoduleCompletion fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((cardMembership_14 (Finset.range (Q.P j).natDegree) _ fun i => submoduleCompletionGtMvPolynomial g1 ((Q.P j).coeff i)).mul
      ((submoduleCompletionGtMvPolynomial g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (submoduleCompletionGtC 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := normLeRange (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.analyticAtGtPolynomial u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := cardMembership_14 Finset.univ _ fun j : m => continuousLinearMapInProof (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := continuousLinearMapInProof (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem analyticAtAnalyticAtConst : IsOpenConvexCondition_2 := by
  intro κ _ D f ho hc hf u v hu hvImpl hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hn
  let l : ℂ → κ → ℂ := fun t => x + t • (y - x)
  have la : ∀ t, AnalyticAt ℂ l t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have analyticAtInProof : l 0 = x := by simp [l]
  have l1 : l 1 = y := by simp [l]
  have pc : IsPreconnected (l ⁻¹' D) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    show l _ ∈ D
    rw [this]
    exact hc hs ht ha hb hab
  have ga : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' D) := fun t ht => (hf _ ht).comp (la t)
  have m0 : (0 : ℂ) ∈ l ⁻¹' D := by show l 0 ∈ D; rw [analyticAtInProof]; exact hx.1
  have m1 : (1 : ℂ) ∈ l ⁻¹' D := by show l 1 ∈ D; rw [l1]; exact hy.1
  have off : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → l t ∈ v → (l ⁻¹' u).indicator (f ∘ l) =ᶠ[𝓝 t] 0 := by
    intro t ht h0 htv
    filter_upwards [(la t).continuousAt.eventually (ho.mem_nhds ht), (ga t ht).continuousAt.eventually_ne h0,
      (la t).continuousAt.eventually (hvImpl.mem_nhds htv)] with s a b c
    exact Set.indicator_of_notMem (fun k => hn ⟨l s, ⟨a, b⟩, k, c⟩) _
  have reg : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → AnalyticAt ℂ ((l ⁻¹' u).indicator (f ∘ l)) t := by
    intro t ht h0
    rcases hs ⟨ht, h0⟩ with k | k
    · refine (ga t ht).congr (((la t).continuousAt.eventually (hu.mem_nhds k)).mono fun s a => ?_)
      exact (Set.indicator_of_mem (show s ∈ l ⁻¹' u from a) _).symm
    · exact analyticAt_const.congr (off t ht h0 k).symm
  have AddSubgroupDiffDifferentiableData : AnalyticOnNhd ℂ ((l ⁻¹' u).indicator (f ∘ l)) (l ⁻¹' D) := by
    intro t ht
    by_cases h0 : f (l t) = 0
    swap
    · exact reg t ht h0
    rcases (ga t ht).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (analyticAtInProof ▸ ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc ht k m0 : f x = 0) hx.2
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [k, ((la t).continuousAt.eventually (ho.mem_nhds ht)).filter_mono nhdsWithin_le_nhds]
        with s a b using (reg s b a).differentiableAt
    · have e : (l ⁻¹' u).indicator (f ∘ l) t = 0 := Set.indicator_apply_eq_zero.2 fun _ => h0
      rw [ContinuousAt, e]
      refine squeeze_zero_norm (fun s => norm_indicator_le_norm_self _ _) ?_
      have := (ga t ht).continuousAt.norm.tendsto
      rwa [show ‖(f ∘ l) t‖ = 0 from norm_eq_zero.2 h0] at this
  have := AddSubgroupDiffDifferentiableData.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc m1
    (off 1 m1 (by rw [l1]; exact hy.2) (by rw [l1]; exact hyv)) m0
  rw [Set.indicator_of_mem (show (0 : ℂ) ∈ l ⁻¹' u by show l 0 ∈ u; rw [analyticAtInProof]; exact hxu)] at this
  exact hx.2 (analyticAtInProof ▸ this : f x = 0)

theorem equivFinMatrix : InlInrMatrixCondition := by
  intro n0 _ G m _ U v1 C δ hδ hW hA hI
  let e := Fintype.equivFin (m ⊕ Option (matrixInProof_34 G × nonUnitalSubalgebra G × nonUnitalSubalgebra G))
  let X : submoduleInProof_9 G → m ⊕ Option (matrixInProof_34 G × nonUnitalSubalgebra G × nonUnitalSubalgebra G) → ℂ := fun v =>
    Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ fun p => C.B p.1 v p.2.1 p.2.2
  have maxInProof_2 : ∀ v, v ∈ C.W ↔ v ∈ U.Ω ∧ δ v ≠ 0 := fun v => by rw [hW]; rfl
  obtain ⟨x, hx⟩ : ∃ x : submoduleInProof_9 G → Fin _ → ℂ, ∀ v k, x v (e k) = X v k :=
    ⟨fun v k => X v (e.symm k), fun v k => by simp⟩
  have hx1 : ∀ v j, x v (e (.inl j)) = U.x v j := fun v j => hx v _
  have st : ∀ γ ∈ U.Γ, ∀ v ∈ C.W, submoduleInProof_13 γ v ∈ C.W := fun γ hγ v hvImpl =>
    (maxInProof_2 _).2 ⟨(U.intermediateFieldAlgebraicNumbers γ hγ v (C.sub hvImpl)).1, by rw [(hI γ hγ v hvImpl).1]; exact ((maxInProof_2 v).1 hvImpl).2⟩
  let U' : IooCarrierCondition G (Fin _) :=
    { Γ := U.Γ
      Ω := C.W
      x := x
      isOpen := C.isOpen
      arrGt_2 := fun γ hγ v hvImpl => U.arrGt_2 γ hγ v (C.sub hvImpl)
      intermediateFieldAlgebraicNumbers := fun γ hγ v hvImpl => ⟨st γ hγ v hvImpl, funext fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx, X, (U.intermediateFieldAlgebraicNumbers γ hγ v (C.sub hvImpl)).2, (hI γ hγ v hvImpl).1, (hI γ hγ v hvImpl).2]⟩
      analyticAtGtPolynomial := fun v hvImpl => AnalyticAt.pi fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx]
        rcases k with j | _ | p
        · exact analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v (C.sub hvImpl)) j
        · exact (hδ v (C.sub hvImpl)).inv ((maxInProof_2 v).1 hvImpl).2
        · exact C.complexInProof_3 p.1 p.2.1 p.2.2 v hvImpl
      imm := fun v hvImpl => ⟨fun p => e (.inl (C.f p)), by simpa only [hx1] using C.chartImpl v hvImpl⟩
      proper := fun K hK => by
        obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (e (.inl j))) (by fun_prop))
        obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
        refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v hvImpl => (maxInProof_2 v).2 ⟨a1 hvImpl.1, fun k => ?_⟩,
          a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
            a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v hvImpl hk => ?_⟩
        · have : 1 ≤ M * ‖δ v‖ := hvImpl.2
          rw [k, norm_zero, mul_zero] at this
          linarith
        · obtain ⟨γ, hγ, b⟩ := a3 v (C.sub hvImpl) ⟨_, hk, funext fun j => hx1 v j⟩
          refine ⟨γ, hγ, b, ?_⟩
          show 1 ≤ M * ‖δ (submoduleInProof_13 γ v)‖
          have b1Impl := (norm_le_pi_norm (x v) (e (.inr none))).trans (hM _ hk)
          rw [hx] at b1Impl
          have b2Impl : ‖δ v‖⁻¹ ≤ M := by simpa [X] using b1Impl
          rw [(hI γ hγ v hvImpl).1]
          exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ((maxInProof_2 v).1 hvImpl).2)).1 b2Impl }
  have hx2 : ∀ v j, U'.x v (e (.inl j)) = U.x v j := hx1
  let C' : submonoidMatrix U' v1 :=
    { subgroupInProof_15 := C.subgroupInProof_15
      μ := C.μ
      f := fun p => e (.inl (C.f p))
      W := C.W
      B := C.B
      subgroupInProof_30 := fun i j => (C.subgroupInProof_30 i j).mono C.sub
      zMod_5 := fun γ hγ v hvImpl => C.zMod_5 γ hγ v (C.sub hvImpl)
      flag := fun v hvImpl => C.flag v (C.sub hvImpl)
      isOpen := C.isOpen
      mem := C.mem
      sub := subset_rfl
      chartImpl := by simpa only [hx2] using C.chartImpl
      analyticOnNhdInProof_7 := C.analyticOnNhdInProof_7
      ne := C.ne
      complexInProof_3 := C.complexInProof_3
      conn := by simpa only [hx2] using C.conn
      coeffNeEval := fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx2, show ∀ v, U'.x v (e k) = X v k from fun v => hx v k]
        rcases k with j | _ | p
        · exact C.coeffNeEval j
        · exact (n0 _ _ C.W _).2.2.2.1 δ hA fun v hvImpl => ((maxInProof_2 v).1 hvImpl).2
        · exact C.algB p.1 p.2.1 p.2.2
      algB := by simpa only [hx2] using C.algB }
  exact ⟨_, U', C', fun j => e (.inl j), rfl, rfl, rfl, rfl, rfl, rfl, hx1,
    fun k i j => ⟨e (.inr (some (k, i, j))), fun v => (hx v (.inr (some (k, i, j)))).symm⟩⟩

theorem elimIsOpen : SubmoduleAnalyticOnNhdCondition_2 := by
  intro G m κ _ _ U δ ψ hδ hψ hI
  refine ⟨{
    Γ := U.Γ
    Ω := {v ∈ U.Ω | δ v ≠ 0}
    x := fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
    isOpen := hδ.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ne
    arrGt_2 := fun γ hγ v hvImpl => U.arrGt_2 γ hγ v hvImpl.1
    intermediateFieldAlgebraicNumbers := fun γ hγ v hvImpl => ⟨⟨(U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl.1).1, by rw [(hI γ hγ v hvImpl.1 hvImpl.2).1]; exact hvImpl.2⟩, by
      simp only [(U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl.1).2, (hI γ hγ v hvImpl.1 hvImpl.2).1, (hI γ hγ v hvImpl.1 hvImpl.2).2]⟩
    analyticAtGtPolynomial := fun v hvImpl => AnalyticAt.pi ?_
    imm := fun v hvImpl => let ⟨f, hf⟩ := U.imm v hvImpl.1; ⟨fun p => .inl (f p), hf⟩
    proper := fun K hK => ?_ }, rfl, rfl, rfl⟩
  · rintro (j | _ | k)
    · exact analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v hvImpl.1) j
    · exact (hδ v hvImpl.1).inv hvImpl.2
    · exact analyticAt_pi_iff.1 (hψ v hvImpl) k
  · obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (.inl j)) (by fun_prop))
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v hvImpl => ⟨a1 hvImpl.1, fun k => ?_⟩,
      a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
        a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v hvImpl hk => ?_⟩
    · have : 1 ≤ M * ‖δ v‖ := hvImpl.2
      rw [k, norm_zero, mul_zero] at this
      linarith
    · obtain ⟨γ, hγ, b⟩ := a3 v hvImpl.1 ⟨_, hk, rfl⟩
      refine ⟨γ, hγ, b, ?_⟩
      show 1 ≤ M * ‖δ (submoduleInProof_13 γ v)‖
      have b2Impl : ‖δ v‖⁻¹ ≤ M := by simpa using (norm_le_pi_norm _ (Sum.inr none)).trans (hM _ hk)
      rw [(hI γ hγ v hvImpl.1 hvImpl.2).1]
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hvImpl.2)).1 b2Impl

theorem analyticAtGtMvPolynomial_2 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {v : E}
    (h : AnalyticAt ℂ ξ v) (R : MvPolynomial d ℂ) : AnalyticAt ℂ (fun y => MvPolynomial.eval (ξ y) R) v :=
  (AnalyticOnNhd.eval_mvPolynomial R _ trivial).comp h

theorem analyticAtGt_10 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {φ : E → ℂ}
    {v : E} (h : AnalyticAt ℂ ξ v) (k : AnalyticAt ℂ φ v) (P : Polynomial (MvPolynomial d ℂ)) :
    AnalyticAt ℂ (fun y => subInProof_4 P (ξ y) (φ y)) v := by
  simp only [subInProof_4, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAtGtMvPolynomial_2 h _).fun_mul (k.fun_pow i)

theorem mvPolynomialRenameGt {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} {φ : E → ℂ} (h : PolynomialMvPolynomialCondition_2 D ξ φ) (e : d' ≃ d) :
    PolynomialMvPolynomialCondition_2 D (fun w => ξ w ∘ e) φ := by
  obtain ⟨P, P0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename e.symm).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ e.symm.injective)).2 P0, fun w hw => ?_⟩
  rw [← hP w hw, subInProof_4, subInProof_4, Polynomial.map_map]
  congr 2
  ext <;> simp

theorem mvPolynomialRenameInjectiveGt {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} (h : MvPolynomialEvalCondition_14 D ξ) (e : d' ≃ d) :
    MvPolynomialEvalCondition_14 D fun w => ξ w ∘ e := fun P hP =>
  MvPolynomial.rename_injective _ e.injective ((h _ fun w hw => by
    rw [MvPolynomial.eval_rename]; exact hP w hw).trans (map_zero _).symm)

theorem pEqZero_3 {d : Type} [Fintype d] {R : MvPolynomial d ℂ} {z : d → ℂ}
    (h : ∀ᶠ y in 𝓝 z, MvPolynomial.eval y R = 0) : R = 0 :=
  MvPolynomial.funext fun y => by
    rw [map_zero]
    exact (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ y)

theorem valueEqZero_223 {d : Type} {P Q : Polynomial (MvPolynomial d ℂ)} {n : ℕ} (h : P ∣ Q ^ n) {w : d → ℂ} {y : ℂ}
    (k : subInProof_4 P w y = 0) : subInProof_4 Q w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun R => subInProof_4 R w y) hc
  simp only [subInProof_4, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul] at this k ⊢
  rw [k, zero_mul] at this
  exact eq_zero_of_pow_eq_zero this

section
variable {G : ℕ} {m : Type} [Fintype m] (U : IooCarrierCondition G m)

theorem analyticAtGt_30 (f : matrixInProof_34 G → m) {v : submoduleInProof_9 G} (hvImpl : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v hvImpl) (f p)

theorem submoduleEqZ_2 (coreInProof_23 : AnalyticAtInjectiveCondition) (f : matrixInProof_34 G → m) {v : submoduleInProof_9 G} (hvImpl : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : submoduleInProof_9 G → submoduleInProof_9 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := coreInProof_23 _ _ v (analyticAtGt_30 U f hvImpl) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact hvImpl))
end

theorem evalIdentity_18 : SymCondition_8 := by
  intro fill coreInProof_23 f2 G m _ U f hc ⟨v1, hv1, hi⟩ hx
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, hvImpl, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analyticAtGtMvPolynomial_2 (U.analyticAtGtPolynomial y hy) b) hc hvImpl ?_
    filter_upwards [(analyticAtGtMvPolynomial_2 (U.analyticAtGtPolynomial v hvImpl) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds hvImpl] with y y1Impl y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left y1Impl
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (matrixInProof_34 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (matrixInProof_34 G)) _ pr rfl
    (f2 m _ _ (f ∘ e) pr (mvPolynomialRenameInjectiveGt (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => mvPolynomialRenameGt (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := submoduleEqZ_2 U coreInProof_23 f hv1 hi
    refine pEqZero_3 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, subInProof_4 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, subInProof_4, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v hvImpl => ?_)
    rw [← ev]
    exact hP v hvImpl
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.analyticAtGtPolynomial.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, hvImpl, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v hvImpl (ball_subset_closedBall b)
    exact ⟨_, k, (U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl).2⟩
  · rintro _ ⟨v, hvImpl, rfl⟩ -
    let L : (Fin (Fintype.card (matrixInProof_34 G)) → ℂ) →L[ℂ] submoduleInProof_9 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using hvImpl)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.analyticAtGtPolynomial _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.analyticAtGtPolynomial v hvImpl).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', i1Impl⟩ := U.imm v hvImpl
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at i1Impl
    rw [d2.fderiv]
    intro a b k
    have k1Impl : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have k2Impl : L a = L b := i1Impl (by simp only [ContinuousLinearMap.comp_apply, k1Impl])
    funext i
    simpa [L] using congrFun k2Impl (e i)

theorem isAlgebraicInProof_11 : ElimConditionHcoordEachCondition_2 := by
  intro elimCondition coreInProof_13 coreInProof_23 c1 f1 f2 f3Impl rtImpl valuationBoundImage G m _ U P f hZImpl hc
  have part : ∀ j, PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j := by
    intro j
    rcases U.Ω.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    obtain ⟨s, s1, s2⟩ := (elimCondition _ m (MvPolynomial.zeroLocus ℂ P) id).1 (hZImpl.2 ▸ h0.image _)
    let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
    have t1 : MvPolynomialEvalCondition_14 (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := mvPolynomialRenameInjectiveGt s1 s.equivFin.symm
    have t2 : ∀ j, PolynomialMvPolynomialCondition_2 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
      mvPolynomialRenameGt (s2 j) s.equivFin.symm
    choose R intermediateFieldFrame hR using t2
    obtain ⟨Q, hQ⟩ := coreInProof_13 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [intermediateFieldFrame j, j.elim])
    have q1Impl : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, subInProof_4 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
      let ⟨_, _, k⟩ := hQ (.inl j)
      valueEqZero_223 k (hR j z hz)
    obtain ⟨finsuppStrictBound, σ, b1Impl, b2Impl⟩ := f3Impl G m _ U Q _ i (by
      simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) hZImpl.2.subset q1Impl fun w hw => by
      obtain ⟨z, z1Impl, z2Impl⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
        t1 q1Impl w hw
      exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) z1Impl, z2Impl⟩
    have le : s.card ≤ Fintype.card (matrixInProof_34 G) := by
      have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) finsuppStrictBound) finsuppStrictBound :=
        (analyticAt_fst.comp b1Impl).differentiableAt.hasFDerivAt
      have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial _ b2Impl.self_of_nhds.1.2.1) (i a)
        ).differentiableAt.hasFDerivAt
      have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) finsuppStrictBound d2 d1).unique
        ((hasFDerivAt_id finsuppStrictBound).congr_of_eventuallyEq (b2Impl.mono fun w hw => hw.2.2))
      have i1Impl : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) finsuppStrictBound) := fun a b k => by
        have e1 := congrArg (fun L => L a) d3
        have e2 := congrArg (fun L => L b) d3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
        rw [← e1, ← e2]
        exact congrArg _ k
      simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) finsuppStrictBound).toLinearMap) i1Impl
    obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (matrixInProof_34 G)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
    obtain ⟨T, powerSeries, hT⟩ := (f2 m _ P i hZImpl.1 t1 fun j => ⟨R j, intermediateFieldFrame j, hR j⟩).2
      fun a => MvPolynomial.X ((k a).elim j f)
    refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => powerSeries
      (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
        (map_zero _).symm)), fun v hvImpl => ?_⟩
    have z1Impl := (MvPolynomial.mem_zeroLocus_iff.1 (hZImpl.2.superset ⟨v, hvImpl, rfl⟩)) _ hT
    rw [subInProof_4, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← z1Impl,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext a
    rcases h : k a with _ | p <;> simp [h]
  refine ⟨part, fun v1 hv1 hi φ hφ hinv ht => ?_⟩
  choose R intermediateFieldFrame hR using part
  obtain ⟨Q, hQ⟩ := coreInProof_13 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [intermediateFieldFrame j, j.elim])
  have bindEqAdd : ∀ p ∈ openPartialHomeomorphEqTarget U Q, SubMatrixRelEqCases U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, powerSeries, hT⟩ := valuationBoundImage G _ Empty Q.h _ U.Γ (c1 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : inrIdentitySubmodule G (matrixInProof_34 G) Empty => p.2.1) (hφ _ (bindEqAdd p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (bindEqAdd p hp).2.1) fun β hβ => ht _ (rtImpl G m _ Empty U Q _ β bindEqAdd hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) powerSeries,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => subInProof_4 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v hvImpl => analyticAtGt_10 (analyticAtGt_30 U f hvImpl) (hφ v hvImpl) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := submoduleEqZ_2 U coreInProof_23 f hv1 hi
  filter_upwards [a1, (analyticAtGt_30 U f hv1).continuousAt.eventually a2.eventually_nhds] with v b1Impl b2Impl
  simp only [subInProof_4, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    b2Impl.self_of_nhds.1.prod analyticAt_const, by simp only [b1Impl], ?_⟩
  filter_upwards [b2Impl, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact valueEqZero_223 k this
  · exact j.elim

end OptimalSubvarieties.UniformizingMaps.P
