import P.SiegelThetaBounds.ThetaCharacteristics.IsForm

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ValuationSubringIntComputablePred
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure FamImpl (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  imm : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  existsIsUnitFactorial_2 : ∀ (w : E) (a b : ι), ∃ Q, IsFormImpl 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def OverValuationCondition_2 {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, IsFormImpl k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def coneImpl (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem FamImpl.fieldNeZero {φ : E → ι → ℂ} (h : FamImpl φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.imm z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem FamImpl.differentiableGtEval {φ : E → ι → ℂ} (h : FamImpl φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem FamImpl.existsHasStrictFDerivAtCone {φ : E → ι → ℂ} (h : FamImpl φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (coneImpl φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v hvImpl => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using hvImpl
  obtain ⟨e1, e2⟩ := h.imm _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem xIdentity_122 {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem powerSeriesEqMvPolynomial {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : FamImpl φ) (h' : FamImpl φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : OverValuationCondition_2 φ p K) (hd' : OverValuationCondition_2 φ' p' K)
    (hparImpl : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), coneImpl φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, hPowBound_73, hi₁⟩ := h.existsHasStrictFDerivAtCone (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := vIdentity_11 hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have hToExtEqBy : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := differentiableAtIdentity (t.hasStrictFDerivAt.comp (1, 0) hPowBound_73)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have hminImpl : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, hVolumeIdentity⟩ := hrel (W i)
    refine evalNeZero_31 (fun z => W i (φ z)) (fun l P hP h0 hvImpl => ?_) k F hF0 hF hVolumeIdentity
    refine pEqZero_6 h0 (hr₁.mono fun u hu => ⟨W i (coneImpl φ (r₁ u)), hu, ?_⟩)
    rw [coneImpl, map_smul, evalIdentity_86 hP, hvImpl, mul_zero]
  choose l Q hl hQ comapAlgebraMap_11 hNatDegreeEqLeAntisymm using hminImpl
  have hform : IsFormImpl (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    IsFormImpl.inlMemInr Finset.univ fun i => isFormGtEval (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := prodNeZero_5 Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (differentiableGtMvPolynomial (pderiv none (Q i))).comp ((W i).differentiable.comp h.differentiableGtEval)
      exact this) hNatDegreeEqLeAntisymm
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ hform hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have hEvalIdentity_22 : ∀ i (q : ℂ × E), eval (W i (coneImpl φ' q)) (Q i) = 0 := by
    intro i q
    have hf := isFormGtEval (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, mvPolynomialSubring⟩ := hparImpl c
      have h1 := comapAlgebraMap_11 i (p c)
      rw [mvPolynomialSubring, map_smul, evalIdentity_86 (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [coneImpl, map_smul, evalIdentity_86 (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, mvPolynomialSubring⟩ := hparImpl a
  have hx : coneImpl φ' (s, p' a) = φ (p a) := mvPolynomialSubring.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((evalPderiv_3 (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (hasStrictFDerivAtGtEval (Q i) _).comp _ (W i).hasStrictFDerivAt
  have hkerImpl : ∀ v, t v = 0 → (∀ i, evalPderiv_3 (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v hvImpl hq
    ext i
    have := hq i
    rw [evalPderivEqEval, Fintype.sum_option] at this
    simp only [hWs, hvImpl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hToExtEqBy] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := existsInjOn_2 hΨ ((injective_iff_map_eq_zero _).2 fun v hvImpl =>
    hkerImpl v (congrArg Prod.fst hvImpl) fun i => congrFun (congrArg Prod.snd hvImpl) i)
  obtain ⟨D', hD', hi'⟩ := h'.existsHasStrictFDerivAtCone (s, p' a) hs
  have hinjImpl : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v hvImpl => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (hkerImpl _ hvImpl fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((evalPderiv_3 (Q i) (W i (φ (p a)))).comp (W i))
        (coneImpl φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ coneImpl φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact hEvalIdentity_22 i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := differentiableAtIdentity (t.hasStrictFDerivAt.comp (s, p' a) hD') hinjImpl hdim
  simp only [hx] at hr hr0 hrd
  have hDifferentiableAtIdentity_11 : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.differentiableGtEval _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) hDifferentiableAtIdentity_11
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.differentiableGtEval _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), coneImpl φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (coneImpl φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, hDifferentiableAtIdentity_11.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (hEvalIdentity_22 i _).trans (comapAlgebraMap_11 i z).symm

theorem natDegreeEqAeval {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : FamImpl φ) (h' : FamImpl φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (expInProof_148 : 16 ≤ K) (hd : OverValuationCondition_2 φ p K) (hd' : OverValuationCondition_2 φ' p' K)
    (hparImpl : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, finsuppSingle_54, differentiableOnInProof_13, hψ⟩ := powerSeriesEqMvPolynomial h h' hdim hrel hk hK hd hd' hparImpl
  obtain ⟨b₀, hb₀⟩ := h.fieldNeZero ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.fieldNeZero ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.fieldNeZero (p' a)
  choose Q hQ eQImpl using fun i => h.existsIsUnitFactorial_2 (p a) i b₀
  choose Q' hQ' hAlgebraMapIdentity_58 using fun i => h'.existsIsUnitFactorial_2 (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 expInProof_148 _ (((hQ' i).mul (hQ j)).intermediateFieldGt ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, euImpl⟩ := hparImpl c
    obtain ⟨r, -, erImpl⟩ := hparImpl (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at erImpl
    have hi := eQImpl i (p c)
    have hj := eQImpl j (p c)
    rw [euImpl, (hQ i).powIdentity_131, erImpl] at hi
    rw [euImpl, (hQ j).powIdentity_131, erImpl] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← hAlgebraMapIdentity_58 i, ← hAlgebraMapIdentity_58 j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.differentiableGtEval.continuous
  have hc' := h'.differentiableGtEval.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [finsuppSingle_54] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := finsuppSingle_54 ▸ differentiableOnInProof_13.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have symDistinct : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [symDistinct] using this.tendsto (p a)
  have t3Impl : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [symDistinct] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have univPiFinset : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp t3Impl
  have ltOfLeOfNeSubAddCancel : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div univPiFinset ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.existsHasStrictFDerivAtCone (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := existsInjOn_2 hD' hi'
  have xRepInProof_3 : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, univPiFinset.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (ltOfLeOfNeSubAddCancel.prodMk_nhds t3Impl).eventually hU] with z e1 e2 m0 m1 prodEqMul u1 primrecGtUnpair
    refine congrArg Prod.snd (hinj u1 primrecGtUnpair (e2.trans (xIdentity_122 prodEqMul fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← hAlgebraMapIdentity_58 a₁, ← hAlgebraMapIdentity_58 j] at g
    have hi := eQImpl a₁ z
    have hj := eQImpl j z
    rw [← e1, coneImpl, (hQ _).powIdentity_131] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have hd0Impl : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have hlinImpl := metricEventuallyNhdsIffEq hd0Impl.hasFDerivAt (by simp [finsuppSingle_54]) ((tr.eventually xRepInProof_3).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have hminImpl : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.differentiableGtEval
    have d2 := h'.differentiableGtEval
    refine valueEqZero_356 (a := 0) (by fun_prop) ?_
    filter_upwards [hlinImpl, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, coneImpl]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.fieldNeZero z
  obtain ⟨j, hj⟩ := h'.fieldNeZero (R z + (p' a - R (p a)))
  have hpmImpl : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine xIdentity_122 hi fun c => ?_
    have := hminImpl i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, hpmImpl⟩
  rw [hpmImpl, h0, zero_smul, Pi.zero_apply]

end SiegelModularVarieties.ValuationSubringIntComputablePred
