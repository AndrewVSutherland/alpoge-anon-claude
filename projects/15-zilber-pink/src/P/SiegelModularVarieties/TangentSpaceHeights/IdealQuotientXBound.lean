import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
import P.SiegelModularVarieties.TangentSpaceHeights.ArtinLSeries
set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open SiegelModularVarieties SiegelModularVarieties.IntegralClosureBounds Filter Topology MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower Le)
open MixedSiegelBounds.H (comapIdentity)
variable {ι σ : Type}

theorem valuationIdentity [Fintype σ] (Q : Set (ℂ → ℂ)) (h : ∀ φ ∈ Q, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ ∃ a ψ : σ → ℂ → ℂ,
    (∀ s, AnalyticAt ℂ (a s) 0 ∧ ψ s ∈ Q) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), deriv φ t = ∑ s, a s t * ψ s t) :
    ∀ φ ∈ Q, ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := by
  have key : ∀ n : ℕ, ∀ φ ∈ Q, (n : ℕ∞) ≤ analyticOrderAt φ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro φ hφ
      obtain ⟨h1, h2, a, ψ, h3, h4⟩ := h φ hφ
      have a1 := h1.analyticOrderAt_deriv_add_one
      simp only [h2, sub_zero] at a1
      rw [← a1, Nat.cast_succ]
      gcongr
      choose G g1 g2 using fun s => (natCast_le_analyticOrderAt (h _ (h3 s).2).1).1 (ih _ (h3 s).2)
      refine (natCast_le_analyticOrderAt h1.deriv).2 ⟨fun t => ∑ s, a s t * G s t,
        Finset.analyticAt_fun_sum _ fun s _ => (h3 s).1.mul (g1 s), ?_⟩
      filter_upwards [h4, eventually_all.2 g2] with t t1 t2
      simp only [t1, t2, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact fun φ hφ => analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n φ hφ)

theorem hasDerivAtGtAeval_6 [Fintype ι] {y : ℂ → ι → ℂ} {w : ι → ℂ} {t : ℂ} (h : HasDerivAt y w t) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (natDegreeBound (y t) w f) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, polynomialIdentity_13]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add, matrixNegRight]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, mulEqEval, aeval_X, polynomialEqZero]
    exact (hp.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv (by ring)
theorem analyticAtGtEval [Fintype ι] {y : ℂ → ι → ℂ} (h : AnalyticAt ℂ y 0) (f : MvPolynomial ι ℤ) :
    AnalyticAt ℂ (fun s => aeval (y s) f) 0 := Complex.analyticAt_iff_eventually_differentiableAt.2
  ((Complex.analyticAt_iff_eventually_differentiableAt.1 h).mono fun _ a => (hasDerivAtGtAeval_6 a.hasDerivAt f).differentiableAt)
theorem addIff_12 {F : Type} [Field F] {X X' Z : ℕ} {z : ι → F} {I : σ → ι} {P} (h : HasDerivAtCondition X Z z I P) (l : X ≤ X') : HasDerivAtCondition X' Z z I P :=
  ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
theorem addBound_457 {X : ℕ} (h : ContainsSpecialLinearImpl X) : X + X * X ≤ iteratedTower 4 X := ((Le.subInProof_2 le_rfl).add ((Le.subInProof_2 (j := 2) le_rfl).mul (Le.subInProof_2 le_rfl))) h
theorem aevalIdentity_672 [Fintype ι] {k : OptimalSubvarieties.ThetaGaloisOrbits.snocLast} (z : ι → k) (f : MvPolynomial ι ℤ) : aeval (comapIdentity z) f = ((aeval z f : k) : ℂ) :=
  (aevalIdentity_96 (v := z) (algebraMap k ℂ) f).1.symm

theorem tanPairIdentity (p3Impl : subIff) (gen : SubfieldSubringCondition) : MvPolynomialMvPolynomialCondition_7 := by
  intro ι _ k X Y z 𝒟 c st sz tan y y0Impl hy f hf pairIdentity
  have idealQuotient : X ≤ Y := (SiegelOptimalBounds.xBound 4 X).trans st.le
  have toNNRealInProof_4 := st.factorialBound.mono idealQuotient
  obtain ⟨ρ, n, J, I, P, -, ch, -⟩ := valuationConditionIff (γ := Empty) st.adjoinLeSubmodule (le_trans (by norm_num) st.factorialBound)
    (idealQuotient.trans (SiegelOptimalBounds.xBound 40 Y)) Empty.elim
  obtain ⟨q, q1Impl, q2Impl, q3Impl, -⟩ := gen _ _ k (iteratedTower 5 Y) _ z _ P (addIff_12 ch ((addBound_457 st.factorialBound).trans (st.le.trans (SiegelOptimalBounds.xBound 5 Y))))
    (toNNRealInProof_4.mapDomainEqDegree 5) (st.card.trans (idealQuotient.trans (SiegelOptimalBounds.xBound 5 Y))) (by rw [SiegelOptimalBounds.addIdentity_19]; exact SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by norm_num) Y)
  replace q3Impl := q3Impl 𝒟 fun j => q2Impl _ (fun t r r1 r2 => ?_) (by
    rw [aevalIdentity_210]; exact tan _ (submoduleRename ((ch.sz j).mono (addBound_457 st.factorialBound)) _) (by rw [aeval_rename, ch.root]))
  · have maxMatrix : AnalyticAt ℂ y 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (hy.mono fun _ a => a.differentiableAt)
    refine valuationIdentity (σ := Unit) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, q2Impl f (hf.mono (SiegelOptimalBounds.xBound 5 Y)) pairIdentity, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨analyticAtGtEval maxMatrix f, by simp only [y0Impl, aevalIdentity_672, q1Impl f hf, ZeroMemClass.coe_zero], fun _ _ => c, _,
      fun _ => ⟨analyticAt_const, _, q3Impl f hf, rfl⟩, hy.mono fun t ht => ?_⟩
    rw [(hasDerivAtGtAeval_6 ht f).deriv, Fintype.sum_unique]
    simp only [aevalIdentity_210]
    simp only [natDegreeBound, Finset.mul_sum, mul_assoc]
  rw [pderivIdentity_22, map_sum]
  refine (norm_sum_le_of_le _ fun l _ => submoduleInProof_10.mul (sz l) ((p3Impl _ _ _ _ l).1
    (submoduleRename ((ch.sz j).mono ((addBound_457 st.factorialBound).trans st.le)) _)) t r r1 r2).trans ?_
  have a : ∀ j, Le j Y Y := fun _ => Le.subInProof_2 le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ one_le_two (((a 4).add ((a 3).add ((a 2).add (a 2)))) toNNRealInProof_4)))
    (pow_le_pow_right₀ r1 (((a 4).add (a 4)) toNNRealInProof_4)) (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
  rw [pow_add, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (st.card.trans idealQuotient).trans Nat.lt_two_pow_self.le)
    (by clear * -; positivity)

theorem existsAnalyticAtAeval [Fintype σ] (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (P : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ) (h0 : aeval x P = 0)
    (h1 : aeval x (pderiv none P) ≠ 0) : ∃ η : (σ → ℂ) → ℂ, AnalyticAt ℂ η (x ∘ some) ∧ η (x ∘ some) = x none ∧
      (∀ᶠ w in 𝓝 (x ∘ some), aeval (fun o : Option σ => o.elim (η w) w) P = 0) ∧
      ∀ᶠ p in 𝓝 (x ∘ some, x none), aeval (fun o : Option σ => o.elim p.2 p.1) P = 0 → p.2 = η p.1 := by
  have e : ∀ (f : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ),
      SequenceOfBlowupsCondition.subInProof_4 ((U f).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) = aeval x f := fun f x => by
    rw [aevalEqEval_15, SequenceOfBlowupsCondition.subInProof_4, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aevalIdentity_32]
  obtain ⟨η, a1, a2, a3, a4Impl⟩ := c0 σ ((U P).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) (by rwa [e])
    (by rwa [Polynomial.derivative_map, ← pderivEqPolynomial_2, e])
  exact ⟨η, a1, a2, a3.mono fun w h => (e P _).symm.trans h, a4Impl.mono fun p h h' => h ((e P _).trans h')⟩

theorem idealQuotientXBound (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (gen : SubfieldSubringCondition) : MvPolynomialElimCondition_3 := by
  intro γ ν _ _ k X Y κ x st v hvImpl
  have idealQuotient : X ≤ Y := (SiegelOptimalBounds.xBound 4 X).trans st.le
  have subIsSymm := (addBound_457 st.factorialBound).trans st.le
  obtain ⟨ρ, n, J, I₀, P, Q, ch, isAdicCompleteIdeal⟩ := valuationConditionIff st.adjoinLeSubmodule (le_trans (by norm_num) st.factorialBound) (idealQuotient.trans (SiegelOptimalBounds.xBound 40 Y))
    (Sum.inl : γ → γ ⊕ ν)
  obtain ⟨q, q1Impl, q2Impl, -, q4Impl⟩ := gen _ _ k Y _ _ _ P (addIff_12 ch subIsSymm) (st.factorialBound.mono idealQuotient) (st.card.trans idealQuotient)
    (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by norm_num) Y)
  rw [submoduleMembership_22] at hvImpl
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim κ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (0 : γ → k) v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Sum.elim J (Sum.inl ∘ I₀) := ⟨_, rfl⟩
  rw [← hz] at ch isAdicCompleteIdeal q1Impl q2Impl hvImpl
  rw [← hw] at hvImpl
  rw [← hI] at ch q4Impl
  have mvPolynomialNeZero_2 : ∀ {a : k}, a ≠ 0 → (a : ℂ) ≠ 0 := fun h e => h (ZeroMemClass.coe_eq_zero.1 e)
  choose η e1 e2 e3Impl _ using fun j => existsAnalyticAtAeval c0 (P j) (comapIdentity (z ∘ elimIdentity_3 I j)) (by rw [aevalIdentity_672, ch.root, ZeroMemClass.coe_zero])
    (by rw [aevalIdentity_672]; exact mvPolynomialNeZero_2 (ch.sep j))
  let l : ℂ → Fin ρ ⊕ Fin n → ℂ := fun t s => z (I s) + t * w (I s)
  have analyticAtInProof : l 0 = fun s => (z (I s) : ℂ) := funext fun s => by simp [l]
  have la : AnalyticAt ℂ l 0 := analyticAt_pi_iff.2 fun s => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have lt : Tendsto l (𝓝 0) (𝓝 fun s => (z (I s) : ℂ)) := analyticAtInProof ▸ la.continuousAt.tendsto
  obtain ⟨y, hy⟩ : ∃ y : ℂ → γ ⊕ ν → ℂ, ∀ t j, y t j = η j (l t) := ⟨_, fun _ _ => rfl⟩
  have maxMatrix : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun j => by
    simp only [hy]; exact (e1 j).comp_of_eq la analyticAtInProof
  have y0Impl : y 0 = comapIdentity z := funext fun j => by rw [hy, analyticAtInProof]; exact e2 j
  have r1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (fun o : Option (Fin ρ ⊕ Fin n) => o.elim (y t j) (l t)) (P j) = 0 :=
    eventually_all.2 fun j => by
      simp only [hy]; exact lt.eventually (e3Impl j)
  have r2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, y t (I s) = l t s := r1.mono fun t h s => by
    simpa [ch.free, sub_eq_zero] using h (I s)
  have addBound : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (y t) (rename (elimIdentity_3 I j) (P j)) = 0 := (r1.and r2).mono fun t h j => by
    rw [aeval_rename, ← h.1 j]
    congr 2
    funext o
    cases o
    exacts [rfl, h.2 _]
  have pa : ∀ j, AnalyticAt ℂ (fun t => aeval (y t ∘ elimIdentity_3 I j) (pderiv none (P j))) 0 := fun j => by
    simpa only [aeval_rename] using analyticAtGtEval maxMatrix (rename (elimIdentity_3 I j) (pderiv none (P j)))
  have p0 : ∀ j, aeval (y 0 ∘ elimIdentity_3 I j) (pderiv none (P j)) ≠ 0 := fun j => by
    rw [y0Impl]; exact (aevalIdentity_672 (z ∘ elimIdentity_3 I j) _).trans_ne (mvPolynomialNeZero_2 (ch.sep j))
  have zMod_4 := eventually_all.2 fun j => (pa j).continuousAt.eventually_ne (p0 j)
  have bindEqAdd : ∀ (a u : γ ⊕ ν → ℂ) j, aeval (a ∘ elimIdentity_3 I j) (pderiv none (P j)) ≠ 0 → natDegreeBound a u (rename (elimIdentity_3 I j) (P j)) = 0 →
      u j = ∑ s, u (I s) * fderivEqZero a I P s j := fun a u j h1 h2 => by
    rw [renameEqAeval_2] at h2
    simp only [fderivEqZero, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
    exact eq_div_of_mul_eq h1 (eq_neg_of_add_eq_zero_left h2)
  have hboundaryEq : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt y (fun j => ∑ s, w (I s) * fderivEqZero (y t) I P s j) t := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.1 maxMatrix, r2.eventually_nhds, addBound.eventually_nhds, zMod_4]
      with t t1 t2 t3Impl univPiFinset
    obtain ⟨u, hu⟩ : ∃ u, HasDerivAt y u t := ⟨_, t1.hasDerivAt⟩
    have a1 : ∀ s, u (I s) = w (I s) := fun s => by
      have a2 : HasDerivAt (fun t => l t s) (w (I s)) t := (hasDerivAt_mul_const (w (I s) : ℂ)).const_add (z (I s) : ℂ)
      have a3 : (fun t => y t (I s)) =ᶠ[𝓝 t] fun t => l t s := t2.mono fun _ h => h s
      exact (hasDerivAt_pi.1 hu (I s)).unique (a2.congr_of_eventuallyEq a3)
    refine hu.congr_deriv (funext fun j => ?_)
    have a4Impl : (fun t => aeval (y t) (rename (elimIdentity_3 I j) (P j))) =ᶠ[𝓝 t] fun _ => 0 := t3Impl.mono fun _ h => h j
    simpa only [a1] using bindEqAdd _ u j (univPiFinset j) ((hasDerivAtGtAeval_6 hu _).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq a4Impl))
  have hideal : ∀ f, subringInProof_5 Y f → aeval z f = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), aeval (y t) f = 0 := fun f s pairIdentity => by
    refine valuationIdentity (σ := Fin ρ ⊕ Fin n) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, q2Impl f s pairIdentity, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    choose f' g1 g2 using fun s => q4Impl s f hf
    refine ⟨analyticAtGtEval maxMatrix f, by simp only [y0Impl, aevalIdentity_672, q1Impl f hf, ZeroMemClass.coe_zero],
      fun s t => w (I s) * (∏ j, aeval (y t ∘ elimIdentity_3 I j) (pderiv none (P j)))⁻¹, _, fun s => ⟨analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun j _ => pa j).inv (Finset.prod_ne_zero_iff.2 fun j _ => p0 j)), _, g1 s, rfl⟩,
      (hboundaryEq.and zMod_4).mono fun t ht => ?_⟩
    simp only [(hasDerivAtGtAeval_6 ht.1 f).deriv, fun s => g2 s ℂ (y t) ht.2, mul_assoc,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun j _ => ht.2 j)]
    simp only [natDegreeBound, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have baseInProof_2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ c, y t (.inl c) = κ c := eventually_all.2 fun c => by
    obtain ⟨θ, -, a2, -, a4Impl⟩ := existsAnalyticAtAeval c0 (Q c) (comapIdentity ((z ∘ Sum.inl) ∘ elimIdentity_3 I₀ c))
      (by rw [aevalIdentity_672, isAdicCompleteIdeal.root, ZeroMemClass.coe_zero]) (by rw [aevalIdentity_672]; exact mvPolynomialNeZero_2 (isAdicCompleteIdeal.sep c))
    have ackBound_2 : Tendsto (fun t => y t (.inl c)) (𝓝 0) (𝓝 (y 0 (.inl c))) :=
      (analyticAt_pi_iff.1 maxMatrix (.inl c)).continuousAt.tendsto
    rw [y0Impl] at ackBound_2
    filter_upwards [(tendsto_const_nhds.prodMk_nhds ackBound_2).eventually a4Impl, r2, hideal (rename (Sum.inl ∘ elimIdentity_3 I₀ c) (Q c))
      (submoduleRename ((isAdicCompleteIdeal.sz c).mono subIsSymm) _) (by rw [aeval_rename]; exact isAdicCompleteIdeal.root c)] with t t1 t2 t3Impl
    refine (t1 ?_).trans (a2.trans (by rw [hz]; rfl))
    rw [← t3Impl, aeval_rename]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some s =>
      have := t2 (.inr s)
      simp only [l, hI, hw, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, Pi.zero_apply, ZeroMemClass.coe_zero,
        mul_zero, add_zero] at this
      exact this.symm
  refine ⟨fun t i => y t (.inr i), analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 maxMatrix _,
    funext fun i => by simp only [y0Impl, hz]; rfl, hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 hboundaryEq.self_of_nhds _).congr_deriv ?_,
    fun f s pairIdentity => ?_⟩
  · refine (bindEqAdd (y 0) (comapIdentity w) _ (p0 _) ?_).symm.trans (by rw [hw]; rfl)
    rw [y0Impl]
    refine (aevalIdentity_96 (algebraMap k ℂ) _).2.symm.trans ?_
    rw [hvImpl _ (submoduleRename ((ch.sz _).mono (addBound_457 st.factorialBound)) _) (by rw [aeval_rename, ch.root]), map_zero]
  · rw [show Sum.elim (comapIdentity κ) (comapIdentity x) = comapIdentity z from funext (by rw [hz]; rintro (_ | _) <;> rfl), aevalIdentity_672] at pairIdentity
    filter_upwards [hideal f s (ZeroMemClass.coe_eq_zero.1 pairIdentity), baseInProof_2] with t t1 t2
    rw [← t1]
    congr 2
    funext j
    rcases j with c | i
    exacts [(t2 c).symm, rfl]

end MixedSiegelBounds.ThetaHeightBounds
