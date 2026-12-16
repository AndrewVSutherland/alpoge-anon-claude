import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.Hscalar
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex

variable {g M : ℕ}

private theorem mvPolynomialIdentity_5 {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdegImpl]
  ring

private theorem mvPolynomialMemSubmodule_8 (j2Impl : NumberFieldIsCMCondition) (f5 : CardMvPolynomialCondition_2) {c₀ : toLexInProof g M}
    {T : Finset (toLexInProof g M)} (hcard : T.card = 4 ^ g) {W : Set (Pt g)}
    (hW : ClosedCondition (univSubgroup M) W) (hNeInProof : ∃ v ∈ submoduleInProof M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (elimSpanBound M c₀ T '' {v ∈ submoduleInProof M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, hBallMembership_2⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, hSym_8⟩ := hNeInProof
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, hSym_8⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (f5 g M c₀ T hcard).1 f
    obtain ⟨F', hF', hHFHcard⟩ := (f5 g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ univSubgroup M, ClosedImpl (univSubgroup M) {τ ∈ pNeEval g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ pNeEval g | F τ = 0} ∪ {τ ∈ pNeEval g | F' τ = 0} := by
      intro τ hτ
      have tendstoAtTop_25 : τ ∈ pNeEval g := by rw [hBallMembership_2] at hτ; exact hτ.1
      have hsym : sym (isTranscendenceBasisEqTrdeg τ) = τ := ((j2Impl g).1 τ tendstoAtTop_25)
      have hdropHyp : isTranscendenceBasisEqTrdeg τ ∈ submoduleInProof_11 g := by show sym (isTranscendenceBasisEqTrdeg τ) ∈ pNeEval g; rw [hsym]; exact tendstoAtTop_25
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨submoduleInProof_682, hfne⟩ := (hFf _ hdropHyp).1 (by rw [hsym]; exact hcon.1 tendstoAtTop_25)
      obtain ⟨-, hHdropHyp_3⟩ := (hHFHcard _ hdropHyp).1 (by rw [hsym]; exact hcon.2 tendstoAtTop_25)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨isTranscendenceBasisEqTrdeg τ, ⟨submoduleInProof_682, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne hHdropHyp_3
    have hmem : ∀ (G : Pt g → ℂ) (p : MvPolynomial (Option (toLexInProof g M)) ℂ),
        (∀ v ∈ submoduleInProof_11 g, (G (sym v) ≠ 0 ↔ v ∈ submoduleInProof M c₀ T ∧ MvPolynomial.eval (elimSpanBound M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ pNeEval g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (elimSpanBound M c₀ T '' {v ∈ submoduleInProof M c₀ T | sym v ∈ W}) := by
      intro G p inlInProof_58 evalInProof_32
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨submoduleInProof_682, hvW⟩, rfl⟩
      by_contra hne0
      exact (inlInProof_58 v submoduleInProof_682.1).2 ⟨submoduleInProof_682, hne0⟩ (evalInProof_32 hvW).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' hHFHcard h)

private theorem mvPolynomialIffSym (f5 : CardMvPolynomialCondition_2) {c₀ : toLexInProof g M} {T : Finset (toLexInProof g M)}
    (hcard : T.card = 4 ^ g) {W : Set (Pt g)} (hW : ClosedCondition (univSubgroup M) W) {v : submoduleInProof_9 g}
    (hvImpl : v ∈ submoduleInProof M c₀ T) :
    elimSpanBound M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
            (MvPolynomial.vanishingIdeal ℂ (elimSpanBound M c₀ T '' {u ∈ submoduleInProof M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun hvW => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨hvImpl, hvW⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, hBallMembership_2⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (toLexInProof g M)) ℂ,
      (∀ u ∈ submoduleInProof M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (elimSpanBound M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (elimSpanBound M c₀ T '' {u ∈ submoduleInProof M c₀ T | sym u ∈ W}) := by
    intro F flatAlgebraMap f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, hElimInrIdentity⟩, rfl⟩
    rw [hBallMembership_2] at hElimInrIdentity
    exact (hf u hu).1 (hElimInrIdentity.2 F flatAlgebraMap)
  rw [hBallMembership_2]
  refine ⟨hvImpl.1, fun F flatAlgebraMap => ?_⟩
  obtain ⟨f, hf⟩ := (f5 g M c₀ T hcard).2 F (hS flatAlgebraMap)
  exact (hf v hvImpl).2 (hx f (hfP F flatAlgebraMap f hf))

private theorem xMemSubmodule_14 {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (j2Impl : NumberFieldIsCMCondition)
    (hB : Base g M c 𝒯) {c₀ : toLexInProof g M} {T : Finset (toLexInProof g M)} (hT : T ∈ 𝒯)
    (x : Option (toLexInProof g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (toLexInProof g M)) ℂ,
      (∀ v ∈ submoduleInProof M c₀ T, MvPolynomial.eval (elimSpanBound M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ elimSpanBound M c₀ T '' submoduleInProof M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v hvImpl => by
      simp [elimSpanBound, matrixIdentity_3, hvImpl.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v hvImpl => by
      obtain ⟨-, hn, hχ⟩ := hvImpl
      unfold aevalIdentity_3 at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, elimSpanBound, Option.elim_none,
        Option.elim_some, matrixIdentity_3, aevalIdentity_3]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have hprodImpl : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have hvan : ∀ (k : ℕ) (Q : MvPolynomial (toLexInProof g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ pNeEval g, MvPolynomial.eval (spanBound M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ hzeroImpl
    have := hx (MvPolynomial.rename some Q) fun v hvImpl => by
      rw [MvPolynomial.eval_rename]
      have infinitePlaceInProof_41 : elimSpanBound M c₀ T v ∘ some = (spanBound M (sym v) c₀)⁻¹ • spanBound M (sym v) := by
        funext i
        simp [elimSpanBound, matrixIdentity_3, div_eq_inv_mul]
      rw [infinitePlaceInProof_41, mvPolynomialIdentity_5 hQ, hzeroImpl _ hvImpl.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, hysImpl⟩ := hB.image (fun i => x (some i)) ⟨T, hT, hprodImpl⟩ hvan
  have hsym : sym (isTranscendenceBasisEqTrdeg τ) = τ := (j2Impl g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * spanBound M τ i := fun i => congrFun hysImpl i
  have hn : spanBound M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * aevalIdentity_3 M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, aevalIdentity_3]
  refine ⟨isTranscendenceBasisEqTrdeg τ, ⟨by show sym (isTranscendenceBasisEqTrdeg τ) ∈ pNeEval g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply hprodImpl
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [elimSpanBound, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [elimSpanBound, Option.elim_some, matrixIdentity_3, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem hcardCard_3 : SubmoduleConditionCondition_9 := by
  intro j2Impl f5 g M 𝒯 hL c₀ T hT W hW hNeInProof
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (elimSpanBound M c₀ T '' {v ∈ submoduleInProof M c₀ T | sym v ∈ W}),
    mvPolynomialMemSubmodule_8 j2Impl f5 hcard hW hNeInProof, fun x hx => ?_,
    fun v hvImpl => mvPolynomialIffSym f5 hcard hW hvImpl⟩
  refine xMemSubmodule_14 j2Impl hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, hvImpl, rfl⟩
  exact hp v hvImpl.1

end SiegelModularVarieties.SequenceOfBlowupsCondition
