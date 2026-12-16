import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HselfUnfoldHcommSubmodule
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMatrix
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMemInf
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.MonLine
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HmapsMapsTo
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HnormalHc

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.FirstCountableTopologyFirstTheory
open Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem spanBoundGt_2 {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (hL : MatrixZModCondition g M 𝒯) (j : toLexInProof g M) :
    SpanBoundBddAevalIdentityData M 1 (fun τ => spanBound M τ j) := by
  simpa [eval_X] using (submoduleMatrix_24 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem invMemInvMulCancelEq (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl (γ⁻¹).1 (arithmeticActionImpl γ.1 τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := zmultiplesInProof g
  have hmul : derivationInProof (γ⁻¹).1 * derivationInProof γ.1 = 1 := by
    have h : (γ⁻¹).1 * γ.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      rfl
    have hm := Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hm
    unfold derivationInProof
    rw [← hm, h, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [h1, h1, ← ((h4 _ (h2 γ).1).2 τ hτ).2.2 _ (h2 γ⁻¹).1, hmul, (h3 τ).1]

private theorem xMemCone {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (hL : MatrixZModCondition g M 𝒯)
    {𝔩 : Lie g} {τ₀ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ₀) {κ : Type} [Fintype κ] (B : toLexInProof g M ⊕ κ → ℕ)
    (U : toLexInProof g M ⊕ κ → Pt g → ℂ) (hU : ∀ i, SpanBoundBddAevalIdentityData M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (extInProof : ∀ j τ, U (.inl j) τ = spanBound M τ j) (T : Finset (toLexInProof g M)) (hT : T ∈ 𝒯)
    (x : toLexInProof g M ⊕ κ → ℂ) (hx : x ∈ closure (coneImpl B U (submoduleSubmodule 𝔩 τ₀)))
    (hxTImpl : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ coneImpl B U (submoduleSubmodule 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := submoduleMatrix_24 g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 hxTImpl
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKs, hK, hOneLeMul_2⟩ := hnormalHc g M 𝒯 hL ε hε
  obtain ⟨xs, hMemClosureIffSeqLimit, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ hxsInProof using hMemClosureIffSeqLimit
  let F : (toLexInProof g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have hstalk : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have logHeightLeFinrank : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt hstalk
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ adjoinLeSubmodule g M, ∃ τ' ∈ K, τ n = arithmeticActionImpl γ.1 τ' := by
    intro n hn
    have mulLeAdd : (fun j => xs n (.inl j)) = s n • spanBound M (τ n) := by
      funext j
      simp [hxsInProof n (.inl j), hB, extInProof]
    have hprodImpl : ∏ i ∈ T, xs n (.inl i) = s n ^ N * aevalIdentity_3 M T (τ n) := by
      simp only [hxsInProof, hB, extInProof, pow_one, aevalIdentity_3]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖aevalIdentity_3 M T (τ n)‖ - ε * ‖spanBound M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [hprodImpl, mulLeAdd, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    exact hOneLeMul_2 T hT (τ n) (hτ n).1 (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 logHeightLeFinrank
  choose γ hγ τ' hSym_6 hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (Pt g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', hMatrixEqBy_7, φ, hφ, hlim⟩ := hK.tendsto_subseq hSym_6
  have hHxs := hKs hMatrixEqBy_7
  have hparImpl : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ spanBound M (τ (n + N₀)) = c • spanBound M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hγ n) (τ' n) (hKs (hSym_6 n))
  choose c hc hxsInProof_2 using hparImpl
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [hxsInProof, (hU i).inv (τ' n) (hKs (hSym_6 n)) (τ (n + N₀)) (hτ _).1 (c n) (hxsInProof_2 n), mul_pow]
    ring
  have hTendstoIdentity_11 : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).differentiableAtGtTop.continuousOn τ'' hHxs).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKs (hSym_6 _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' hHxs)
  have hden : Tendsto (fun n => spanBound M (τ' (φ n)) j) atTop (𝓝 (spanBound M τ'' j)) := by
    simpa [extInProof] using hTendstoIdentity_11 (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / spanBound M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / spanBound M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, extInProof, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / spanBound M τ'' j
  have aevalInProof_84 : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (hTendstoIdentity_11 i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hTne
    exact hxTImpl (Finset.prod_eq_zero hi (by rw [aevalInProof_84, h0, hB]; simp))
  have hmem : ∀ n, τ' n ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ₀) := fun n =>
    ⟨(γ n)⁻¹, inv_mem (hγ n), τ (n + N₀), hτ _, by rw [hττ' n, invMemInvMulCancelEq _ (hKs (hSym_6 n))]⟩
  have hclImpl : τ'' ∈ closure (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ₀)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hmem (φ n))
  obtain ⟨δ, hδ, ρ, hρ, hErrEqMulLeMulOfNonnegRight⟩ := ((hselfUnfoldHcommSubmodule g 𝔩 τ₀ hN).2 (adjoinLeSubmodule g M)).1 τ'' hHxs hclImpl
  obtain ⟨d, hd, hHstab_9⟩ := (hstab δ).1 hδ ρ hρ.1
  refine ⟨σ * d, mul_ne_zero hσ hd, ρ, hρ, fun i => ?_⟩
  rw [aevalInProof_84 i, hErrEqMulLeMulOfNonnegRight, (hU i).inv ρ hρ.1 (arithmeticActionImpl δ.1 ρ) (hErrEqMulLeMulOfNonnegRight ▸ hHxs) d hHstab_9, mul_pow, mul_assoc]

private theorem coneMembership {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (hL : MatrixZModCondition g M 𝒯)
    {𝔩 : Lie g} {τ₀ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ₀) {κ : Type} [Fintype κ] (B : toLexInProof g M ⊕ κ → ℕ)
    (U : toLexInProof g M ⊕ κ → Pt g → ℂ) (hU : ∀ i, SpanBoundBddAevalIdentityData M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (extInProof : ∀ j τ, U (.inl j) τ = spanBound M τ j) (x : toLexInProof g M ⊕ κ → ℂ)
    (hx : x ∈ coneImpl B U (submoduleSubmodule 𝔩 τ₀)) :
    ∃ (Φ : (Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ) → toLexInProof g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ coneImpl B U (submoduleSubmodule 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, hMulNonnegIdentity_3⟩ := hx
  obtain ⟨-, frameInProof_13, -⟩ := hselfUnfold g 𝔩 τ₀ hN
  obtain ⟨hAddEqBy_5, hws, hmdImpl⟩ := frameInProof_13 τ hτ
  have hchart := submoduleMemInf g 𝔩 τ hAddEqBy_5
  rw [hws, hmdImpl] at hchart
  obtain ⟨D, Φ, hC⟩ := hchart
  obtain ⟨t2SpaceInProof_4, hinj⟩ := hmapsMapsTo g M 𝒯 hL (submoduleSubmodule 𝔩 τ₀) τ (minpolyIdentity 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ) → toLexInProof g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have complexInProof_16 : ∀ w ∈ Metric.ball (0 : Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (t2SpaceInProof_4 (U i) (hU i).differentiableAtGtTop).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, hMulNonnegIdentity_3, Pi.zero_apply, add_zero]
  · let π : (toLexInProof g M ⊕ κ → ℂ) →L[ℂ] (toLexInProof g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (minpolyIdentity 𝔩 τ₀ + 1) → ℂ => (s + w 0) • spanBound M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, extInProof, smul_eq_mul]
    have hXIdentity_4 : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 hXIdentity_4).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, complexInProof_16 w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.evalDistinct]
    exact ⟨_, htail w hw, rfl⟩

theorem dsimpElim (hF : IdealMvPolynomialCondition_4) : BasisAevalIdentityCondition := by
  intro g M 𝒯 hL 𝔩 τ₀ hN κ _ b u hu
  dsimp only
  intro x hx ⟨T, hT, hxTImpl⟩
  set B : toLexInProof g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : toLexInProof g M ⊕ κ → Pt g → ℂ := Sum.elim (fun i τ => spanBound M τ i) u
  have hU : ∀ i, SpanBoundBddAevalIdentityData M (B i) (U i) := by
    rintro (j | i)
    exacts [spanBoundGt_2 hL j, hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have extInProof : ∀ j τ, U (.inl j) τ = spanBound M τ j := fun _ _ => rfl
  have tailInProof_6 := monInProof g M 𝒯 hL 𝔩 τ₀ hN (toLexInProof g M ⊕ κ) B U hU
  have hh : ∀ y : toLexInProof g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (toLexInProof g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (minpolyIdentity 𝔩 τ₀ + 1) (coneImpl B U (submoduleSubmodule 𝔩 τ₀)) tailInProof_6.1 rfl
    tailInProof_6.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact xMemCone hL hN B U hU hB extInProof T hT y hy hyT
  · intro y hy _
    exact coneMembership hL hN B U hU hB extInProof y hy

end SiegelModularVarieties.FirstCountableTopologyFirstTheory
