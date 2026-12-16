import P.InvariantKernelsAndNorms.RootOfUnityAverages.StarIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialCondition_2
open Metric Filter Topology Set MeasureTheory

theorem differentiableAtGtIntegral {α ι : Type} [MeasurableSpace α] [Fintype ι] {μ : Measure α} {F : (ι → ℂ) → α → ℂ} {v : ι → ℂ} {r : ℝ} {b : α → ℝ}
    (hr : 0 < r) (m : ∀ x ∈ ball v r, AEStronglyMeasurable (F x) μ) (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) (ball v r) ∧ ∀ x ∈ ball v r, ‖F x a‖ ≤ b a) :
    DifferentiableAt ℂ (fun x => ∫ a, F x a ∂μ) v := by
  classical
  have v0 := mem_ball_self (x := v) hr
  obtain ⟨F', d⟩ : ∃ F' : α → (ι → ℂ) →L[ℂ] ℂ, ∀ᵐ a ∂μ, HasFDerivAt (F · a) (F' a) v :=
    ⟨_, h.mono fun a ha => (ha.1.differentiableAt (ball_mem_nhds v hr)).hasFDerivAt⟩
  obtain ⟨c, c1, c2⟩ : ∃ c : ℕ → ℂ, (∀ n, ‖c n‖⁻¹ < r) ∧ Tendsto (fun n => ‖c n‖) atTop atTop := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨fun n => (n + (N + 1) : ℕ), fun n => lt_of_le_of_lt ?_ hN, ?_⟩ <;> simp only [Complex.norm_natCast]
    · rw [one_div]; push_cast; exact inv_anti₀ (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
    · exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have m' : ∀ i, AEStronglyMeasurable (fun a => F' a (Pi.single i 1)) μ := fun i =>
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun n a => c n • (F (v + (c n)⁻¹ • Pi.single i 1) a - F v a))
      (fun n => ((m _ (by simpa [norm_smul, Pi.norm_single] using c1 n)).sub (m v v0)).const_smul (c n))
      (d.mono fun a ha => (ha.lim (Pi.single i 1) c2 :))
  have l : ∀ᵐ a ∂μ, ∀ x ∈ ball v r, ‖F x a - F v a‖ ≤ 2 * b a / r * ‖x - v‖ := h.mono fun a ha x hx => (equivPerm ha.1 ha.2 hx :)
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds v hr) m (hb.mono' (m v v0) (h.mono fun a ha => ha.2 v v0))
    ?_ l ((hb.const_mul 2).div_const r) d).2.differentiableAt
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (m' i).smul_const
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)).congr (Eventually.of_forall fun a => ?_)
  refine ContinuousLinearMap.ext fun x => ?_
  nth_rw 2 [pi_eq_sum_univ' x]
  simp [mul_comm]

namespace submoduleAddSubmonoid
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : submoduleAddSubmonoid G X e d}
  {j : G → X → ℂ} {w : X → ℝ} [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]

theorem eNNRealLeBall (isAdicCompleteIdeal_2 : Continuous fun g : G => S.A (g • S.y)) {ω : G → ℝ} (hω : Integrable ω μ)
    (aevalIdentity_12 : ∀ l : ℂ, ‖l‖ = 1 → ∃ r : G, r • S.y = S.y ∧ ∀ x, S.A (r • x) = l • S.A x)
    (lieLeNorm : ∀ r : G, r • S.y = S.y → ∀ g, ω (r * g) = ω g) {I : Set ℝ} (hI : MeasurableSet I) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (hρ : ∀ s ∈ I, 0 ≤ s → S.c * s < ρ) {ψ : (Fin e → ℂ) → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 (3 * ρ))) :
    IntegrableOn (fun g => ψ (S.A (g • S.y)) * ω g) {g | S.q S.y (g • S.y) ∈ I} μ ∧
      ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (S.A (g • S.y)) * ω g ∂μ = ψ 0 * ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ω g ∂μ := by
  have iterateAttributeLe : MeasurableSet {g : G | S.q S.y (g • S.y) ∈ I} := S.qc.measurable hI
  have sub : closedBall (0 : Fin e → ℂ) (2 * ρ) ⊆ ball 0 (3 * ρ) := closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hψ.continuousOn.mono sub)
  have mp : ∀ l : ℂ, ‖l‖ ≤ 2 → ∀ g : G, S.q S.y (g • S.y) ∈ I → l • S.A (g • S.y) ∈ closedBall 0 (2 * ρ) := fun l hl g hg => by
    have := hρ _ hg (S.q0 _ _)
    rw [mem_closedBall_zero_iff, norm_smul]
    exact mul_le_mul hl ((S.normLeMul (by linarith)).trans this.le) (norm_nonneg _) zero_le_two
  have ms : ∀ l : ℂ, ‖l‖ ≤ 2 → AEStronglyMeasurable (fun g => ψ (l • S.A (g • S.y)) * ω g)
      (μ.restrict {g | S.q S.y (g • S.y) ∈ I}) := fun l hl => ((hψ.continuousOn.comp (isAdicCompleteIdeal_2.const_smul l).continuousOn
    fun g hg => sub (mp l hl g hg)).aestronglyMeasurable iterateAttributeLe).mul hω.ofReal.1.restrict
  have valuationLePow : ∀ l : ℂ, ‖l‖ ≤ 2 → ∀ g : G, S.q S.y (g • S.y) ∈ I → ‖ψ (l • S.A (g • S.y)) * ω g‖ ≤ M * ‖ω g‖ := fun l hl g hg => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM _ (mp l hl g hg)) (norm_nonneg _)
  have ib := (hω.norm.const_mul M).restrict (s := {g | S.q S.y (g • S.y) ∈ I})
  refine ⟨by simpa only [one_smul, IntegrableOn] using ib.mono' (ms 1 (by simp)) (ae_restrict_of_forall_mem iterateAttributeLe (valuationLePow 1 (by simp))), ?_⟩
  have D : DifferentiableOn ℂ (fun l : ℂ => ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (l • S.A (g • S.y)) * ω g ∂μ)
      (closedBall 0 1) := fun l hl => by
    have n : ∀ x ∈ ball (fun _ : Unit => l) 1, ‖x ()‖ ≤ 2 := fun x hx => by
      have : ‖x () - l‖ < 1 := (norm_le_pi_norm (x - fun _ => l) ()).trans_lt (mem_ball_iff_norm.1 hx)
      linarith [mem_closedBall_zero_iff.1 hl, norm_sub_norm_le (x ()) l]
    exact ((differentiableAtGtIntegral (F := fun x g => ψ (x () • S.A (g • S.y)) * ω g) one_pos (fun x hx => ms _ (n x hx)) ib
      (ae_restrict_of_forall_mem iterateAttributeLe fun g hg => ⟨(hψ.comp (f := fun x : Unit → ℂ => x () • S.A (g • S.y)) (by fun_prop)
        fun x hx => sub (mp _ (n x hx) g hg)).mul_const _, fun x hx => valuationLePow _ (n x hx) g hg⟩)).comp l (f := fun l _ => l)
      (by fun_prop)).differentiableWithinAt
  have := Complex.eqOn_of_eqOn_frontier isBounded_ball (D.diffContOnCl_ball subset_rfl) (diffContOnCl_const
    (c := ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (S.A (g • S.y)) * ω g ∂μ)) (fun l hl => by
      obtain ⟨r, r1, r2⟩ := aevalIdentity_12 l (mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hl))
      simp only [← integral_indicator iterateAttributeLe]
      refine Eq.trans (congrArg _ (funext fun g => ?_)) (integral_mul_left_eq_self _ r)
      have : S.q S.y (r • g • S.y) = S.q S.y (g • S.y) := by rw [← S.submoduleMatrix_20 r S.y (g • S.y), r1]
      classical
      simp only [indicator_apply, mem_ofPred_eq, mul_smul, r2, lieLeNorm r r1, this]) (mem_ball_self one_pos)
  simpa only [zero_smul, integral_const_mul, integral_complex_ofReal] using this.symm

theorem LstSubgroupCondition.proj (J : S.LstSubgroupCondition j w) (st : ∀ g, j g⁻¹ S.y = star (j g S.y)) (measurableGtMvPolynomial : ∀ x, Measurable fun g => j g⁻¹ x)
    (isAdicCompleteIdeal_2 : Continuous fun g : G => S.A (g • S.y)) (bjImpl : ∀ R, ∃ M, ∀ s z, S.q S.y (s • S.y) ≤ R → ‖j s z‖ ≤ M)
    (aevalIdentity_12 : ∀ l : ℂ, ‖l‖ = 1 → ∃ r : G, r • S.y = S.y ∧ ∀ x, S.A (r • x) = l • S.A x) {k : ℕ} {C ε ρ : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hρ : ∀ s ∈ I, 0 ≤ s → S.c * s < ρ) (expSymElim : 0 ∈ I)
    (k1Impl : Integrable (fun g : G => √(w (g • S.y) ^ k)) μ) (k2Impl : 0 < ∫ g : G, w (g • S.y) ^ k ∂μ)
    (k3 : ∫ g : G, √(w (g • S.y) ^ k) ∂μ ≤ C * ∫ g : G, w (g • S.y) ^ k ∂μ)
    (k4 : ∫ g in {g | S.q S.y (g • S.y) ∈ I}ᶜ, √(w (g • S.y) ^ k) ∂μ ≤ ε * ∫ g : G, w (g • S.y) ^ k ∂μ)
    {Φ : G → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ u : X → ℂ, (∀ N (p : (Fin N → ℂ) → X) v r R, 0 < r →
      (∀ g, DifferentiableOn ℂ (fun a => j g (p a)) (ball v r)) → (∀ a ∈ ball v r, S.q S.y (p a) ≤ R) →
      DifferentiableAt ℂ (fun a => u (p a)) v) ∧ ∀ h : G, ‖u (h • S.y) / j h S.y ^ k‖ ≤ C ∧
      ((∀ g, Φ (h * g) = Φ g) → ∀ x, u (h • x) = j h x ^ k * u x) ∧ ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * ρ)) →
        (∀ g : G, S.q S.y (g • S.y) ∈ I → ‖Φ (h * g) * j g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖u (h • S.y) / j h S.y ^ k - ψ 0‖ ≤ δ + ε * (1 + ‖ψ 0‖) := by
  have wyImpl : w S.y = 1 := le_antisymm (J.finsuppStrictBound _).2.1 (by simpa [S.atTopElim] using (J.finsuppStrictBound S.y).2.2)
  have matrixInProof_104 : ∀ g : G, w (g • S.y) = ‖j g S.y‖⁻¹ ^ 2 := fun g => by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left ((J.finrankEqProd g S.y).trans wyImpl)
  have sq : ∀ g : G, √(w (g • S.y) ^ k) = ‖j g S.y‖⁻¹ ^ k := fun g => by
    rw [matrixInProof_104, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
  have mu : ∀ (h g : G) x, j (h * g)⁻¹ (h • x) * j h x = j g⁻¹ x := fun h g x => by rw [← J.mul, mul_inv_rev, inv_mul_cancel_right]
  have evalEqOne : ∀ g, ‖j g⁻¹ S.y‖ = ‖j g S.y‖ := fun g => by rw [st, norm_star]
  have submoduleInProof_59 := Integrable.of_integral_ne_zero k2Impl.ne'
  have finsuppStrictBound : ∀ g : G, 0 ≤ w (g • S.y) ^ k := fun g => pow_nonneg (J.finsuppStrictBound _).1.le k
  generalize hW : ∫ g : G, w (g • S.y) ^ k ∂μ = W at k2Impl k3 k4
  have submoduleInProof_24 : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 k2Impl.ne'
  have nW := Complex.norm_of_nonneg k2Impl.le
  have T : ∀ h x, ∫ g, Φ g * (j g⁻¹ (h • x))⁻¹ ^ k ∂μ = j h x ^ k * ∫ g, Φ (h * g) * (j g⁻¹ x)⁻¹ ^ k ∂μ := fun h x => by
    rw [← integral_mul_left_eq_self _ h, ← integral_const_mul]
    refine congrArg _ (funext fun g => ?_)
    rw [← mu h g x, mul_left_comm, ← mul_pow, mul_inv_rev _ (j h x), mul_inv_cancel_left₀ (J.evalIffFilter h x)]
  refine ⟨fun x => (∫ g, Φ g * (j g⁻¹ x)⁻¹ ^ k ∂μ) * (W : ℂ)⁻¹, fun N p v r R tendstoGtAtTop p1 p2 => ?_, fun h => ?_⟩
  · obtain ⟨M, hM⟩ := bjImpl R
    refine (differentiableAtGtIntegral (F := fun a g => Φ g * (j g⁻¹ (p a))⁻¹ ^ k) tendstoGtAtTop (fun x _ => (m.mul ((measurableGtMvPolynomial _).inv.pow_const k)).aestronglyMeasurable) (k1Impl.const_mul ((M * M) ^ k))
      (Eventually.of_forall fun g => ⟨(((p1 _).inv fun _ _ => J.evalIffFilter _ _).pow k).const_mul _, fun a ha => ?_⟩)).mul_const _
    obtain ⟨s, e⟩ := S.tr (p a)
    obtain ⟨g, rfl⟩ : ∃ g', g = s * g' := ⟨s⁻¹ * g, by simp⟩
    have l := fun z => hM s z (e ▸ p2 a ha)
    have e1 := congrArg norm (mu s g S.y)
    have n1 := norm_pos_iff.2 (J.evalIffFilter s S.y)
    have n2Impl := norm_pos_iff.2 (J.evalIffFilter s (g • S.y))
    have toNNRealSubmodule := norm_pos_iff.2 (J.evalIffFilter (s * g)⁻¹ (p a))
    rw [norm_mul, evalEqOne, e] at e1
    rw [norm_mul, norm_pow, norm_inv, sq, ← mul_pow, J.mul s g, norm_mul, ← e1]
    refine (mul_le_of_le_one_left (by positivity) (b _)).trans (pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul (l S.y) (l (g • S.y)) n2Impl.le (n1.le.trans (l _))) (by positivity))) k)
    field_simp
  simp only [T h S.y, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k (J.evalIffFilter h S.y))]
  have existsNumberFieldFinrank : ∀ g, ‖Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k‖ ≤ √(w (g • S.y) ^ k) := fun g => by
    rw [norm_mul, norm_pow, norm_inv, evalEqOne, sq]
    exact mul_le_of_le_one_left (by positivity) (b _)
  refine ⟨?_, fun i x => by simp only [T h x, i, mul_assoc], fun ψ δ p1 p2 => ?_⟩
  · rw [← div_eq_mul_inv, norm_div, nW, div_le_iff₀ k2Impl]
    exact (norm_integral_le_of_norm_le k1Impl (Eventually.of_forall existsNumberFieldFinrank)).trans k3
  have iterateAttributeLe : MeasurableSet {g : G | S.q S.y (g • S.y) ∈ I} := S.qc.measurable hI
  have f1 : Integrable (fun g => Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k) μ :=
    k1Impl.mono' ((m.comp (measurable_const_mul h)).mul ((measurableGtMvPolynomial S.y).inv.pow_const k)).aestronglyMeasurable
    (Eventually.of_forall existsNumberFieldFinrank)
  obtain ⟨a1, a2⟩ := eNNRealLeBall isAdicCompleteIdeal_2 submoduleInProof_59 aevalIdentity_12 (fun r e g => by
    have e' := inv_smul_eq_iff.2 e.symm
    have := J.finrankEqProd r⁻¹ S.y
    rw [e', wyImpl, one_mul, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [matrixInProof_104, matrixInProof_104, ← evalEqOne, mul_inv_rev, J.mul, e', norm_mul, this, mul_one, evalEqOne]) hI h0 h1 hρ p1
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (p2 1 (by rwa [one_smul, S.atTopElim]))
  have a3 := (norm_integral_le_of_norm_le (f := fun g => Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k - ψ (S.A (g • S.y)) * (w (g • S.y) ^ k : ℝ))
    (submoduleInProof_59.const_mul δ).restrict (ae_restrict_of_forall_mem iterateAttributeLe fun g hg => by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (p2 g hg) (finsuppStrictBound g))
      have : (j g⁻¹ S.y)⁻¹ = j g S.y * w (g • S.y) := by
        have := J.evalIffFilter g S.y
        rw [st, matrixInProof_104, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.mul_conj', mul_inv, mul_inv_cancel_left₀ this]; rfl
      rw [this, mul_pow, ← mul_assoc, ← Complex.ofReal_pow, ← sub_mul, norm_mul, Complex.norm_of_nonneg (finsuppStrictBound g)])).trans
    (setIntegral_le_integral (submoduleInProof_59.const_mul δ) (Eventually.of_forall fun g => mul_nonneg d0 (finsuppStrictBound g)))
  have a4Impl := (norm_integral_le_of_norm_le k1Impl.restrict (Eventually.of_forall existsNumberFieldFinrank)).trans k4
  have ackBound_2 := (norm_integral_le_of_norm_le (f := fun g : G => w (g • S.y) ^ k) k1Impl.restrict (Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (finsuppStrictBound g)]
    exact Real.le_sqrt_self_iff.2 (pow_le_one₀ (J.finsuppStrictBound _).1.le (J.finsuppStrictBound _).2.1))).trans k4
  have ackBound_3 := congrArg Complex.ofReal ((integral_add_compl iterateAttributeLe submoduleInProof_59).trans hW)
  rw [integral_sub f1.restrict a1, a2, integral_const_mul, hW] at a3
  rw [← Complex.norm_real] at ackBound_2
  have a7 := mul_le_mul_of_nonneg_left ackBound_2 (norm_nonneg (ψ 0))
  rw [← norm_mul] at a7
  rw [← div_eq_mul_inv, div_sub' submoduleInProof_24, norm_div, nW, div_le_iff₀ k2Impl]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le a3 (norm_sub_le_of_le a4Impl a7)).trans (le_of_eq (by ring)))
  rw [Complex.ofReal_add] at ackBound_3
  linear_combination ψ 0 * ackBound_3 - integral_add_compl iterateAttributeLe f1
end submoduleAddSubmonoid
end PureShimura.SupportMonomialCondition_2
