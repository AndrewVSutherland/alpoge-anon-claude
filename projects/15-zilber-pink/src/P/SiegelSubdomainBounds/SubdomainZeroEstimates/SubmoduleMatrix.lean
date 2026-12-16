import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem mvPolynomialIdentity_5 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

private theorem evalLeMultiset {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (x : ι → ℂ) :
    ‖eval x P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖x‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  rw [← hk, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

private theorem normIdentity_72 {ι : Type} [Fintype ι] (π : ι ≃ ι) (a b : ι → ℂ)
    (h : ∀ i, ‖a (π i)‖ = ‖b i‖) : ‖a‖ = ‖b‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [← π.apply_symm_apply j, h]; exact norm_le_pi_norm b _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← h]; exact norm_le_pi_norm a _)

private theorem oneNeZeroOneSmul {κ : Type} (x : κ → ℂ) : IdealIndRenameBindData x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

private theorem invNeZeroSmulSmul {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem mulNeZeroSmulSmul {κ : Type} {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := by
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)
  exact Matrix.map_mul

private theorem oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem arithmeticActionMembership (hL : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem arithmeticActionIdentity (hL : TendstoFilterCondition) (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) := by
  simp only [(hL g).1]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, mulIdentity_12]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 γ).1

private theorem arithmeticActionEqEval (hL : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  rw [(hL g).1, show (1 : submoduleAddSubmonoid g).1 = 1 from rfl, oneIdentity_5]
  exact ((hL g).2.2.1 τ).1

private theorem arithmeticActionIdentity_50 (hL : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 (arithmeticActionImpl γ⁻¹.1 τ) = τ := by
  rw [← arithmeticActionIdentity hL _ _ hτ, mul_inv_cancel, arithmeticActionEqEval hL]

private theorem invMemInvMulCancelEq (hL : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 τ) = τ := by
  rw [← arithmeticActionIdentity hL _ _ hτ, inv_mul_cancel, arithmeticActionEqEval hL]

private theorem spanBoundIff (hL : TendstoFilterCondition) {M : ℕ} (γ : submoduleAddSubmonoid g) :
    γ ∈ adjoinLeSubmodule g M ↔ ∀ τ ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) (spanBound M (arithmeticActionImpl γ.1 τ)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro τ _; rw [arithmeticActionEqEval hL]; exact oneNeZeroOneSmul _
  | mul x y _ _ hx hy =>
    intro τ hτ
    rw [arithmeticActionIdentity hL _ _ hτ]
    exact mulNeZeroSmulSmul (hy τ hτ) (hx _ (arithmeticActionMembership hL y hτ))
  | inv x _ hx =>
    intro τ hτ
    have h := hx _ (arithmeticActionMembership hL x⁻¹ hτ)
    rw [arithmeticActionIdentity_50 hL x hτ] at h
    exact invNeZeroSmulSmul h

section Base
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

private theorem powNeDen (hM : 0 < M) (hB : Base g M c 𝒯) (hL : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) :
    ∃ (π : toLexInProof g M ≃ toLexInProof g M) (ζ : toLexInProof g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
      ∀ τ ∈ pNeEval g, ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ^ 2 = ‖(den γ.1 τ).det‖ ∧
        ∀ i, spanBound M (arithmeticActionImpl γ.1 τ) (π i) = s * ζ i * spanBound M τ i := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  refine ⟨π, ζ, hζ, fun τ hτ => ?_⟩
  obtain ⟨s, hs, hi⟩ := h τ hτ
  have hd : (den γ.1 τ).det ≠ 0 := (((hL g).2.1 γ).2 τ hτ).1
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at hs
    exact hd ((pow_eq_zero_iff hn).1 hs.symm)
  refine ⟨s, hs0, ?_, hi⟩
  have h2 := congrArg norm hs
  rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at h2
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hn).1 h2

private theorem coeffMembershipIdentity_2 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ₁ τ₂ : Pt g}
    (h₁ : τ₁ ∈ pNeEval g) (h₂ : τ₂ ∈ pNeEval g) (h : IdealIndRenameBindData (spanBound M τ₁) (spanBound M τ₂)) :
    IdealIndRenameBindData (spanBound M (arithmeticActionImpl γ.1 τ₁)) (spanBound M (arithmeticActionImpl γ.1 τ₂)) := by
  obtain ⟨π, ζ, -, hm⟩ := powNeDen hM hB hL γ
  obtain ⟨s₁, hs₁, -, e₁⟩ := hm τ₁ h₁
  obtain ⟨s₂, hs₂, -, e₂⟩ := hm τ₂ h₂
  obtain ⟨t, ht, e⟩ := h
  refine ⟨s₂ * t / s₁, div_ne_zero (mul_ne_zero hs₂ ht) hs₁, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Pi.smul_apply, smul_eq_mul, e₁, e₂, e, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hs₁]
  ring

private theorem univSubgroupArithmeticAction (hM : 0 < M) (hB : Base g M c 𝒯) (hL : TendstoFilterCondition) (γ : submoduleAddSubmonoid g)
    {f : Pt g → ℂ} (hf : f ∈ univSubgroup (g := g) M) :
    ∃ f' ∈ univSubgroup (g := g) M, ∀ τ ∈ pNeEval g, (f' τ = 0 ↔ f (arithmeticActionImpl γ.1 τ) = 0) := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨π, ζ, -, hm⟩ := powNeDen hM hB hL γ
  let q : toLexInProof g M → MvPolynomial (toLexInProof g M) ℂ := fun j => C (ζ (π.symm j)) * X (π.symm j)
  have hQ : (bind₁ q P).IsHomogeneous k := by
    have h := hP.aeval q (n := 1) fun j => isHomogeneous_C_mul_X _ _
    rwa [one_mul, aeval_eq_bind₁] at h
  refine ⟨fun τ => eval (spanBound M τ) (bind₁ q P), ⟨k, _, hQ, fun _ => trivial, rfl⟩, fun τ hτ => ?_⟩
  obtain ⟨s, hs, -, e⟩ := hm τ hτ
  have hact : spanBound M (arithmeticActionImpl γ.1 τ) = s • fun j => ζ (π.symm j) * spanBound M τ (π.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [e, Pi.smul_apply, smul_eq_mul, π.symm_apply_apply]
    ring
  have logHeightLeFinrank : eval (spanBound M τ) (bind₁ q P) = eval (fun j => ζ (π.symm j) * spanBound M τ (π.symm j)) P := by
    change aeval (spanBound M τ) (bind₁ q P) = aeval (fun j => ζ (π.symm j) * spanBound M τ (π.symm j)) P
    rw [aeval_bind₁]
    refine congrArg (fun F => aeval F P) (funext fun j => ?_)
    simp [q]
  show eval (spanBound M τ) (bind₁ q P) = 0 ↔ eval (spanBound M (arithmeticActionImpl γ.1 τ)) P = 0
  rw [hact, mvPolynomialIdentity_5 hP, logHeightLeFinrank, mul_eq_zero_iff_left (pow_ne_zero k hs)]

private theorem evalGt_38 (hB : Base g M c 𝒯) (P : MvPolynomial (toLexInProof g M) ℂ) :
    DifferentiableOnMatrixCondition fun τ => eval (spanBound M τ) P := by
  unfold DifferentiableOnMatrixCondition
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hB.differentiableAtGtTop i)

end Base

theorem submoduleMatrix_24 : submoduleMatrix_4 := by
  intro g M 𝒯 hstabInProof
  obtain ⟨hM, -, c, c', η, -, -, -, -, -, hB⟩ := hstabInProof
  have hL := zmultiplesInProof
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hN : (adjoinLeSubmodule g M).Normal := ⟨fun n hn γ => by
    rw [spanBoundIff hL] at hn ⊢
    intro τ hτ
    have h₁ := arithmeticActionMembership hL γ⁻¹ hτ
    have h := coeffMembershipIdentity_2 hM hB hL γ h₁ (arithmeticActionMembership hL n h₁) (hn _ h₁)
    rwa [arithmeticActionIdentity_50 hL γ hτ, ← arithmeticActionIdentity hL _ _ h₁, ← arithmeticActionIdentity hL _ _ hτ] at h⟩
  refine ⟨spanBoundIff hL, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have key : ∀ γ : submoduleAddSubmonoid g, ∃ p : (toLexInProof g M ≃ toLexInProof g M) × (toLexInProof g M → ℂ), (∀ i, p.2 i ^ (8 * M ^ 2) = 1) ∧
        ∀ τ ∈ pNeEval g, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, spanBound M (arithmeticActionImpl γ.1 τ) (p.1 i) = s * p.2 i * spanBound M τ i :=
      fun γ => by
        obtain ⟨π, ζ, hζ, h⟩ := powNeDen hM hB hL γ
        exact ⟨(π, ζ), hζ, fun τ hτ => by
          obtain ⟨s, hs, -, e⟩ := h τ hτ
          exact ⟨s, hs, e⟩⟩
    choose Φ hΦ using key
    have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite :=
      (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
        exact hz
    have hfin : (Set.range Φ).Finite :=
      ((Set.finite_univ (α := toLexInProof g M ≃ toLexInProof g M)).prod
        (Set.Finite.pi (t := fun _ : toLexInProof g M => {z : ℂ | z ^ (8 * M ^ 2) = 1}) fun _ => hroots)).subset
        (by rintro _ ⟨γ, rfl⟩; exact ⟨trivial, fun i _ => (hΦ γ).1 i⟩)
    have hValuationIff : ∀ γ δ, Φ γ = Φ δ → δ * γ⁻¹ ∈ adjoinLeSubmodule g M := by
      intro γ δ e
      rw [spanBoundIff hL]
      intro τ hτ
      have h₁ := arithmeticActionMembership hL γ⁻¹ hτ
      obtain ⟨s, hs, mvPolynomialSubring⟩ := (hΦ γ).2 _ h₁
      obtain ⟨t, -, etaleLam⟩ := (hΦ δ).2 _ h₁
      have es' : ∀ i, spanBound M τ ((Φ δ).1 i) = s * (Φ δ).2 i * spanBound M (arithmeticActionImpl γ⁻¹.1 τ) i := by
        intro i
        have h := mvPolynomialSubring i
        rwa [e, arithmeticActionIdentity_50 hL γ hτ] at h
      refine ⟨t / s, div_ne_zero ?_ hs, funext fun j => ?_⟩
      · rintro rfl
        obtain ⟨T, hT, hT0Impl⟩ := hB.aevalIdentity_3 _ (arithmeticActionMembership hL δ h₁)
        obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
        obtain ⟨i', rfl⟩ := (Φ δ).1.surjective i
        exact hT0Impl (Finset.prod_eq_zero hi (by rw [etaleLam, zero_mul, zero_mul]))
      · obtain ⟨i, rfl⟩ := (Φ δ).1.surjective j
        rw [arithmeticActionIdentity hL _ _ hτ, etaleLam, Pi.smul_apply, smul_eq_mul, es', div_mul_eq_mul_div, eq_div_iff hs]
        ring
    have : Finite (submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) := by
      have : Finite (Set.range Φ) := hfin.to_subtype
      refine Finite.of_surjective
        (fun p : Set.range Φ => (QuotientGroup.mk p.2.choose : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H γ =>
        refine ⟨⟨Φ γ, γ, rfl⟩, ?_⟩
        have hc := (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose_spec
        show (QuotientGroup.mk _ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) = QuotientGroup.mk γ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hN.conj_mem _ (hValuationIff _ _ hc) (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose⁻¹
    exact Subgroup.finiteIndex_of_finite_quotient
  ·
    intro τ hτ h0
    obtain ⟨T, hT, hT0Impl⟩ := hB.aevalIdentity_3 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    exact hT0Impl (Finset.prod_eq_zero hi (congrFun h0 i))
  ·
    rintro γ W ⟨T, hT, rfl⟩
    refine ⟨{f' | f' ∈ univSubgroup M ∧ ∃ f ∈ T, ∀ τ ∈ pNeEval g, (f' τ = 0 ↔ f (arithmeticActionImpl γ⁻¹.1 τ) = 0)},
      fun f' hf' => hf'.1, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, ⟨hσ, hz⟩, rfl⟩
      refine ⟨arithmeticActionMembership hL γ hσ, fun f' ⟨_, f, hf, hiff⟩ => (hiff _ (arithmeticActionMembership hL γ hσ)).2 ?_⟩
      rw [invMemInvMulCancelEq hL γ hσ]
      exact hz f hf
    · rintro ⟨hτ, hz⟩
      refine ⟨arithmeticActionImpl γ⁻¹.1 τ, ⟨arithmeticActionMembership hL _ hτ, fun f hf => ?_⟩, arithmeticActionIdentity_50 hL γ hτ⟩
      obtain ⟨f', hf', hiff⟩ := univSubgroupArithmeticAction hM hB hL γ⁻¹ (hT hf)
      exact (hiff τ hτ).1 (hz f' ⟨hf', f, hf, hiff⟩)
  ·
    rintro W ⟨T, hT, rfl⟩
    ext τ
    constructor
    · rintro ⟨γ, hγ, τ', ⟨hτ', hz⟩, rfl⟩
      refine ⟨arithmeticActionMembership hL γ hτ', fun f hf => ?_⟩
      obtain ⟨t, -, e⟩ := (spanBoundIff hL γ).1 hγ τ' hτ'
      have h0 := hz f hf
      obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      show eval (spanBound M (arithmeticActionImpl γ.1 τ')) P = 0
      have h0Impl : eval (spanBound M τ') P = 0 := h0
      rw [e, mvPolynomialIdentity_5 hP, h0Impl, mul_zero]
    · intro hτ
      exact ⟨1, one_mem _, τ, hτ, (arithmeticActionEqEval hL τ).symm⟩
  ·
    intro γ τ hτ
    obtain ⟨π, ζ, hζ, hm⟩ := powNeDen hM hB hL γ
    obtain ⟨s, -, hs, e⟩ := hm τ hτ
    have h : ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ = ‖s‖ * ‖spanBound M τ‖ := by
      rw [← norm_smul]
      refine normIdentity_72 π _ _ fun i => ?_
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one (hζ i) hn, mul_one]
    rw [h, mul_pow, hs]
  ·
    intro k P hP
    refine ⟨evalGt_38 hB P, fun τ _ τ' _ s e => ?_, ⟨∑ d ∈ P.support, ‖P.coeff d‖, fun τ _ => ?_⟩⟩
    · show eval (spanBound M τ') P = s ^ k * eval (spanBound M τ) P
      rw [e, mvPolynomialIdentity_5 hP]
    · exact evalLeMultiset hP _

end SiegelModularVarieties
