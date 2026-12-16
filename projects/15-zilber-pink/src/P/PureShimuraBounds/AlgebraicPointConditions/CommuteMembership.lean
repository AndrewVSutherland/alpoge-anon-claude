import P.SiegelModularVarieties.PureShimuraAssembly.ResBox

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.addSubgroupLam
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.Dt SymplecticEmbeddingZilberPink.B PureShimura.N.AddEqOfEqSubTransposePowTheory PureShimura.N.IsNilpotentMulLeftMapNhdsEqOfEquivTheory PureShimura.N.EventuallyNhdsIffBallGermTheory Metric
open SiegelModularVarieties.CountImpl (ofRealIdentity_5)
variable {D : Dt} (auImpl : N.SubfieldCountableCondition) {x₀ : MatrixMvPolynomialCondition D.n ℝ} (h₀ : x₀ ∈ D.X) {a : D.IsCompactIndLinearIndependentYData} {k M : ℕ} {ξ : Fin k → MatrixMvPolynomialCondition D.n ℂ}
  (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) (fixedFieldMemIcc : N.NumberFieldSubmoduleCondition) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {η : ℝ}
  (hValuePos_3 : 0 < η) {Θ : (Fin a.m → ℂ) × MatrixMvPolynomialCondition D.n ℂ → κ → ℂ}
  (analyticAtGtPolynomial : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (lamBinEntropy : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.subringInProof_7 (a.subringExt z) x y →
    SiegelModularVarieties.IdealIndRenameBindData (Θ (fun j => SiegelModularVarieties.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))

include hM in
theorem matrixLeC (B : ℝ) : ∃ c : ℝ, 2 ≤ c ∧ ∀ (z : Fin a.m → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖z j - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
    ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B → ‖matrixInProof_65 a ℂ ((2 * M : ℂ) • z) + (2 * I) • comapIdentity y‖ ≤ c := by
  obtain ⟨c, hc⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : MatrixMvPolynomialCondition D.n ℝ) B)).exists_bound_of_continuousOn
      (f := fun p => matrixInProof_65 a ℂ ((2 * M : ℂ) • p.1) + (2 * I) • comapIdentity p.2) (Continuous.continuousOn (by
        have := (matrixInProof_65 a ℂ).continuous_of_finiteDimensional
        unfold comapIdentity
        fun_prop))
  refine ⟨max 2 c, le_max_left _ _, fun z t y h1 h3 => le_max_of_le_right (le_of_eq_of_le (congrArg _ (funext fun i => ?_))
    (hc (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1), mem_closedBall_zero_iff.2 h3⟩))⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [matrixEqSum_10, comapIdentity, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
    Finset.mul_sum]
  rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  field_simp
  ring

include auImpl h₀ fixedFieldMemIcc hM hValuePos_3 analyticAtGtPolynomial lamBinEntropy
include hξ in
theorem existsClosure : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ F : (Fin (a.m + k) → ℂ) → κ → ℂ,
    (∀ q ∈ closure (ofRealIdentity_5 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ElimSubmonoidCondition (subalgebraInProof_14 q) F) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ y →
      SiegelModularVarieties.IdealIndRenameBindData (F (ofRealIdentity_5 ζ)) (θ y) := by
  obtain ⟨ψ, r₁, tendstoGtAtTop, hψ⟩ := maxLeRange auImpl h₀ hξ fixedFieldMemIcc hValuePos_3 (a := a) lamBinEntropy
  clear lamBinEntropy fixedFieldMemIcc
  refine ⟨min r₁ η, lt_min tendstoGtAtTop hValuePos_3, fun r tendstoGtAtTop r1 r2 => ⟨fun q => Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => logLeNatAbs (q (Fin.natAdd a.m i))), fun q hq => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨q1Impl, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, ofRealIdentity_5, sub_add_cancel]⟩
      rw [ofRealIdentity_5, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at q1Impl hu
    have l := fun i => expEqAnalyticAt (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨b1Impl, b2Impl, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := subalgebraIffAnalyticAt.2 analyticAt_id
    have e' : (fun i => logLeNatAbs (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => logLeNatAbs (q (Fin.natAdd a.m i))) q :=
      subalgebraIffAnalyticAt.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      subalgebraIffAnalyticAt.1 fun j => analyticAt_const.mul (c _)
    refine (subalgebraIffAnalyticAt.2 ((analyticAtGtPolynomial _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (b1Impl.comp_of_eq c1 e')) rfl))
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans q1Impl)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at b2Impl
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((mvPolynomialPolynomial_2 auImpl h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * ofRealIdentity_5 ζ (Fin.castAdd k j)) =
        fun j => SiegelModularVarieties.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [SiegelModularVarieties.ex, ofRealIdentity_5, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (modelInProof_2 hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => logLeNatAbs (ofRealIdentity_5 ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, ofRealIdentity_5, sub_add_cancel] using (expEqAnalyticAt (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    rw [← e1, ← e2] at this
    exact this

theorem algebraMapIdentity_120 (sl : SubringExtCondition) (B : ℝ) : ∃ s ∈ 𝓝[D.X] x₀, commuteInProof θ (SSImpl a B s) := by
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, ComapIdentitySubmoduleCondition D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, ComapIdentitySubmoduleCondition D (G a ξ p) x₀ x → ComapIdentitySubmoduleCondition D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, tendstoGtAtTop, hr⟩ := existsClosure auImpl h₀ hξ fixedFieldMemIcc hM hValuePos_3 analyticAtGtPolynomial lamBinEntropy
  obtain ⟨r, tendstoGtAtTop, r1⟩ := exists_between (lt_min tendstoGtAtTop (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨F, hcoordEach, NumberFieldLamCondition⟩ := hr r tendstoGtAtTop r1.1 r1.2.2.le
  obtain ⟨c, c1, hc⟩ := matrixLeC (a := a) hM B
  clear hr lamBinEntropy analyticAtGtPolynomial sl
  have elimMono := lieInProof_4 a auImpl h₀ hξ
  refine ⟨_, s1 _ (ball_mem_nhds 0 tendstoGtAtTop), a.m + k, Fin k, inferInstance, x₀, fun ζ => G a ξ (P M r ζ),
    matrixInProof_65 a ℂ ∘ₗ ((2 * M : ℂ) • LinearMap.funLeft ℂ ℂ (Fin.castAdd k)), LinearMap.funLeft ℂ ℂ (Fin.natAdd a.m),
    {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, ComapIdentitySubmoduleCondition D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ ComapIdentitySubmoduleCondition D (G a ξ (P M r ζ)) x₀ (mvPolynomialEqAeval (G a ξ (P M r ζ)) x₀) ∧
      ‖mvPolynomialEqAeval (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}, c, F, ⟨h₀, ⟨fun ζ h i => ?_, fun ζ h i => h _⟩,
    fun _ _ ζ h => submonoidGt_2 a ξ (subMemMulMemGt M r h).1 (subMemMulMemGt M r h).2, fun _ => elimMono _, fun ζ s h => ?_, fun ζ ⟨t, ht, e, _, w, b⟩ => ?_,
    fun p ⟨t, ht, e, ⟨x, u⟩, w, _⟩ => ?_, fun q hq => hcoordEach q (closure_mono (Set.image_mono ?_) hq)⟩, fun y ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ => ?_⟩
  · rw [LinearMap.comp_apply, matrixEqSum_10, Finset.sum_apply]
    exact sum_mem fun l _ => mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ M)) (h _)) (intCast_mem _ _)
  · rw [addEqCastAdd M r ζ (congrFun h), addIdentity_39 a ξ auImpl, subringExtEqMatrix]
    rfl
  · obtain ⟨b1Impl, b2Impl, b3Impl, -⟩ := box hM e tendstoGtAtTop r1.2.2.le ht
    exact ⟨fun j => ⟨(b1Impl j).1, (b1Impl j).2.trans (by linarith)⟩, fun i => (b3Impl i).trans c1, hc _ t _ b2Impl b, w⟩
  · have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
      (continuous_const.add (continuousInProof_17 M r)).norm.continuousAt.eventually_lt continuousAt_const e
    exact ev.mono fun ζ e' => ⟨fun w' => injectiveInProof_70 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
      (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((mvPolynomialPolynomial_2 auImpl h₀ hξ w' _ x).1 ((mvPolynomialPolynomial_2 auImpl h₀ hξ w _ x).2 u)) u)),
      fun y => NumberFieldLamCondition _ _ (box hM e' tendstoGtAtTop r1.2.2.le ht).2.2.2 (isOpenMemTarget hM e').2⟩
  · exact fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e tendstoGtAtTop r1.2.2.le ht).1 j).1, (isOpenMemTarget hM e).2⟩
  · obtain ⟨ζ, e⟩ := surjectiveInProof_12 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (mvPolynomialPolynomial_2 auImpl h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := wittVectorIdentity auImpl h₀ (elimMono _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩

omit h₀ hValuePos_3 analyticAtGtPolynomial lamBinEntropy in
theorem commuteMembership (sl : SubringExtCondition) (valuationLePow : AnalyticOnNhdMetricCondition) (lamBinEntropy : AnalyticOnNhdMetricCondition_2) (h3 : 3 ∣ M) {𝒯} (b : D.Base M θ 𝒯) (a : D.IsCompactIndLinearIndependentYData) : ∃ (n : Type) (_ : Fintype n)
    (𝔊 : n → Set (MatrixMvPolynomialCondition D.n ℝ)), (∀ i, commuteInProof θ (𝔊 i)) ∧ ∀ y ∈ a.set, ∃ i, y ∈ 𝔊 i := by
  obtain ⟨B, hB⟩ := valuationLePow D a
  choose s s1 s2 using fun x (hx : x ∈ a.K) => show ∃ s ∈ 𝓝[a.K] x, commuteInProof θ (SSImpl a B s) by
    obtain ⟨η, hValuePos_3, Θ, analyticAtGtPolynomial, m⟩ := lamBinEntropy D M κ θ 𝒯 hM h3 b a x hx
    obtain ⟨s, hs, h⟩ := algebraMapIdentity_120 auImpl (a.existsValuationSubringAlgebraMap.2 hx) fixedFieldMemIcc hM hValuePos_3 analyticAtGtPolynomial m sl B
    exact ⟨s, nhdsWithin_mono _ a.existsValuationSubringAlgebraMap.2 hs, h⟩
  obtain ⟨T, hT⟩ := a.existsValuationSubringAlgebraMap.1.elim_nhdsWithin_subcover' s s1
  refine ⟨T, inferInstance, fun x => SSImpl a B (s x.1 x.1.2), fun x => s2 _ _, fun y hy => ?_⟩
  obtain ⟨t, ht, x, m, w⟩ := hB hy
  obtain ⟨i, hi, m'⟩ := Set.mem_iUnion₂.1 (hT m)
  exact ⟨⟨i, hi⟩, t, ht, x, m', w⟩
end PureShimuraBounds.F.addSubgroupLam
