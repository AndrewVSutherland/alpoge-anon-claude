import P.SiegelSubdomainBounds.SubdomainZilberPink.HImageDisjointAckConditionCondition

set_option autoImplicit false

noncomputable section
namespace SubdomainZilberPink.subringConditionYPairCondition_2
open Matrix Complex
open SiegelModularVarieties hiding IsFormImpl formsImpl
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w M k : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → Pt g → Pt g} {j : G → Pt g → ℂ} {G₀ : Subgroup G}
  {𝒯 : Finset (Finset (toLexInProof g M))} {f : Pt g → ℂ}

structure filterInProof_5 : Prop where
  l1 : coefficientNormImpl
  l2Impl : TendstoFilterCondition
  dimInProof_5 : LieSubmoduleSubmoduleCondition_3
  s4Impl : mvPolynomialInProof_18
  valuationSubringMembership : SubmoduleCondition_9
  a2 : submoduleMatrix_4
  st : SubgroupOverCondition
  submoduleInProof_37 : RelBoundSubmoduleSubmoduleCondition
  ac : SubringCoreConditionCondition

theorem arithmeticActionIdentity (l2Impl : TendstoFilterCondition) (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) := by
  obtain ⟨a1, a2, -, a4Impl⟩ := l2Impl g
  rw [a1, a1, a1, ← ((a4Impl _ (a2 δ).1).2 τ h).2.2 _ (a2 γ).1]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem arithmeticActionIdentity_2 (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 τ) = τ := by
  rw [← arithmeticActionIdentity l2Impl _ _ h, inv_mul_cancel, (l2Impl g).1]
  refine Eq.trans ?_ ((l2Impl g).2.2.1 τ).1
  congr 1
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem arithmeticActionEqMatrix_2 (ac : SubringCoreConditionCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl γ.1 τ ∈ pNeEval g ∧
    ofRealIdentity (arithmeticActionImpl γ.1 τ) = matrixInProof_65 γ * ofRealIdentity τ * (matrixInProof_65 γ)⁻¹ ∧ ‖(den γ.1 τ).det‖ ^ 2 * ((arithmeticActionImpl γ.1 τ).map im).det = (τ.map im).det := by
  obtain ⟨a1, a2, -, a4Impl⟩ := ac g
  obtain ⟨b1Impl, b2Impl, b3Impl, -⟩ := (a4Impl _ (a2 γ)).2.2 τ h
  rw [(a1 γ τ).1] at b1Impl b2Impl b3Impl
  rw [(a1 γ τ).2] at b3Impl
  exact ⟨b1Impl, b2Impl, b3Impl⟩

theorem traceLePow_4 {n : Type} [Fintype n] (P Q : Matrix n n ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix n n ℝ) (x : ℝ),
    (∀ p q, |Y p q| ≤ x) → ((P * Y * Q)ᵀ * (P * Y * Q)).trace ≤ K * x ^ 2 := by
  refine ⟨∑ q, ∑ p, (∑ t, ∑ s, |P p s| * |Q t q|) ^ 2, by positivity, fun Y x h => ?_⟩
  simp only [trace, diag_apply, Matrix.mul_apply (M := (P * Y * Q)ᵀ), transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
  rw [← sq, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_))
  rw [abs_mul, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (h s t) (by positivity)

theorem expLeK {δ : ℝ} (h : 0 < δ) (n : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-(δ * t)) * (1 + t) ^ n ≤ K := by
  refine ⟨n.factorial * Real.exp δ / δ ^ n, fun t ht => ?_⟩
  have := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at this
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem detNonneg (s4Impl : mvPolynomialInProof_18) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ ρ : Pt g, MatrixIsSymmHermiteHermiteData c ρ → 0 ≤ relBoundArithmeticAction ρ ∧
    (∀ p q, |ofRealIdentity ρ p q| ≤ B * (1 + relBoundArithmeticAction ρ)) ∧ 1 ≤ B * (ρ.map im).det ∧ (ρ.map im).det ≤ B * (1 + relBoundArithmeticAction ρ) ^ g := by
  obtain ⟨c', h', h⟩ := s4Impl g c hc
  have i1Impl := inv_pos.2 hc
  have i2Impl := inv_pos.2 h'
  have p1 : (0 : ℝ) ≤ g.factorial * c'⁻¹ ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g.factorial * c⁻¹ ^ g := by positivity
  refine ⟨c⁻¹ + c'⁻¹ + g.factorial * c'⁻¹ ^ g + g.factorial * c⁻¹ ^ g, by linarith, fun ρ r => ?_⟩
  have y0Impl : ∀ i, 0 ≤ (ρ i i).im := fun i => hc.le.trans (r.2.1 i)
  have t0 : 0 ≤ relBoundArithmeticAction ρ := Finset.sum_nonneg fun i _ => y0Impl i
  have b1Impl : ∀ p q, |(ρ p q).im| ≤ c⁻¹ * (1 + relBoundArithmeticAction ρ) := fun p q => by
    rw [le_inv_mul_iff₀ hc]
    linarith [r.2.2.1 p q, show (ρ p p).im ≤ relBoundArithmeticAction ρ from
      Finset.single_le_sum (f := fun i => (ρ i i).im) (fun i _ => y0Impl i) (Finset.mem_univ p)]
  have b2Impl : ∀ p q, |(ofRealIdentity ρ + aevalEqZero_2 (ρ.map im)) p q| ≤ c'⁻¹ := fun p q => by
    rw [← mul_one c'⁻¹, le_inv_mul_iff₀ h']
    exact (h ρ r).2 p q
  have d0 : 0 < (ρ.map im).det := r.1.2.det_pos
  refine ⟨t0, fun p q => ?_, ?_, ?_⟩
  · have b3Impl : |aevalEqZero_2 (ρ.map im) p q| ≤ c⁻¹ * (1 + relBoundArithmeticAction ρ) := by
      have : 0 ≤ c⁻¹ * (1 + relBoundArithmeticAction ρ) := by positivity
      rcases p with p | p <;> rcases q with q | q <;> simp [aevalEqZero_2, b1Impl, this]
    have b4Impl := abs_sub ((ofRealIdentity ρ + aevalEqZero_2 (ρ.map im)) p q) (aevalEqZero_2 (ρ.map im) p q)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at b4Impl
    nlinarith [b2Impl p q]
  · have := Matrix.det_le (A := (ρ.map im)⁻¹) (abv := AbsoluteValue.abs) (x := c'⁻¹) fun p q => by
      simpa [ofRealIdentity, aevalEqZero_2] using b2Impl (.inr p) (.inl q)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply, abs_of_pos (inv_pos.2 d0), Fintype.card_fin,
      nsmul_eq_mul, inv_le_iff_one_le_mul₀ d0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  · have := Matrix.det_le (A := ρ.map im) (abv := AbsoluteValue.abs) b1Impl
    rw [AbsoluteValue.abs_apply, abs_of_pos d0, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem detIdentity_11 (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) (γ : G) {τ : Pt g} (t : τ ∈ existsSurjectiveMapRingHom 𝔥) (x : ℂ) :
    ‖j γ τ ^ k * x‖ ^ 2 * ((a γ τ).map im).det ^ (w * k) = ‖x‖ ^ 2 * (τ.map im).det ^ (w * k) := by
  rw [pow_mul, pow_mul, ← d.aevalIdentity γ τ t, norm_mul, norm_pow]
  ring

theorem arithmeticActionNonneg (H : filterInProof_5) (S : mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯) (hf : IsFormImpl 𝔥 a j w G₀ k f) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ∀ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ) →
      ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + relBoundArithmeticAction (arithmeticActionImpl γ.1 τ)) ^ n := by
  obtain ⟨τ₀, t₀, Y, y1Impl, y2⟩ := S.existsMvPolynomialIdeal.ne
  obtain ⟨n1, n2Impl, -⟩ := (H.dimInProof_5 g τ₀).2.1 𝔥 ⟨t₀, S.existsMvPolynomialIdeal.sp, (((H.l1 g).1 τ₀ t₀).2.2.2.2 Y).1 y2 ▸ y1Impl⟩
  have fin := H.submoduleInProof_37 g c 𝔥 τ₀ hc n1
  rw [← n2Impl] at fin
  haveI := (H.a2 g M 𝒯 S.maxIdentity).2.2.1
  obtain ⟨C, n, hC⟩ := hf.matrixEqFinitePlace
  obtain ⟨B, constantZeroImpl, hB⟩ := detNonneg (g := g) H.s4Impl hc
  choose K K0 hK using fun γ : submoduleAddSubmonoid g => traceLePow_4 (matrixInProof_65 γ⁻¹) (matrixInProof_65 γ⁻¹)⁻¹
  let φ : submoduleAddSubmonoid g → Set (Pt g) × (submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) := fun γ => (arithmeticActionImpl γ.1 '' existsSurjectiveMapRingHom 𝔥, γ)
  obtain ⟨L, hL⟩ := ((fin.prod Set.finite_univ).image fun x => K (Function.invFun φ x)).bddAbove
  refine ⟨|C| * (1 + |L| * B ^ 2) ^ n, 2 * n, by positivity, fun τ t γ r => ?_⟩
  have kl := (hL ⟨φ γ, ⟨⟨⟨γ, rfl⟩, _, ⟨τ, t, rfl⟩, r⟩, trivial⟩, rfl⟩).trans (le_abs_self L)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Function.invFun_eq (f := φ) ⟨γ, rfl⟩)
  dsimp only at kl
  generalize Function.invFun φ (φ γ) = β at kl e1 e2
  obtain ⟨σ, s, e⟩ : arithmeticActionImpl γ.1 τ ∈ arithmeticActionImpl β.1 '' existsSurjectiveMapRingHom 𝔥 := e1.superset ⟨τ, t, rfl⟩
  have e3Impl : arithmeticActionImpl β⁻¹.1 (arithmeticActionImpl γ.1 τ) = σ := by rw [← e, arithmeticActionIdentity_2 H.l2Impl β s.1]
  obtain ⟨γ', m, x⟩ := S.sep _ (QuotientGroup.eq.1 e2) τ t (by rwa [arithmeticActionIdentity H.l2Impl _ _ t.1, e3Impl])
  have e4 : a γ' τ = σ := by rw [(x τ t).1, arithmeticActionIdentity H.l2Impl _ _ t.1, e3Impl]
  obtain ⟨t0, b1Impl, -⟩ := hB _ r
  have b2Impl := hK β _ _ b1Impl
  rw [← (arithmeticActionEqMatrix_2 H.ac β⁻¹ r.1).2.1, e3Impl] at b2Impl
  have b0Impl : 0 ≤ ((ofRealIdentity σ)ᵀ * ofRealIdentity σ).trace := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg (s := Finset.univ) fun q _ => mul_self_nonneg (ofRealIdentity σ q p)
  rw [← detIdentity_11 S.existsMvPolynomialIdeal γ' t, ← hf.inv γ' m τ t, e4, pow_mul _ 2, mul_assoc, ← mul_pow]
  refine (hC σ s _ ((((H.l1 g).1 σ s.1).2.2.2.2 _).2 rfl)).trans
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) ?_ n) (by positivity) (abs_nonneg C))
  nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg (B * (1 + relBoundArithmeticAction (arithmeticActionImpl γ.1 τ))))]

theorem sqrtBound (H : filterInProof_5) (S : mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯) (hf : IsFormImpl 𝔥 a j w G₀ k f) : ∃ (C δ : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < δ ∧
    ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ∃ t : ℝ, 0 ≤ t ∧ ‖f τ‖ ^ 2 ≤ C * (1 + t) ^ n * ‖spanBound M τ‖ ^ (4 * (w * k)) ∧
      (∀ T ∈ 𝒯, ‖aevalIdentity_3 M T τ‖ ≤ C * Real.exp (-(δ * t)) * ‖spanBound M τ‖ ^ 4 ^ g) ∧
      ‖spanBound M τ‖ ^ 4 * (τ.map im).det ≤ C * (1 + t) ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id S.maxIdentity
  obtain ⟨C, n, C0, hC⟩ := arithmeticActionNonneg H S hf hc
  obtain ⟨B, constantZeroImpl, hB⟩ := detNonneg (g := g) H.s4Impl hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  have p1 : 0 ≤ C * (B / δ ^ 4) ^ (w * k) := by positivity
  have p2 : 0 ≤ |D| / δ ^ 4 ^ g := by positivity
  have p3Impl : 0 ≤ |D| ^ 4 * B := by positivity
  refine ⟨C * (B / δ ^ 4) ^ (w * k) + |D| / δ ^ 4 ^ g + |D| ^ 4 * B, δ, n, by linarith, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t.1
  replace r := (H.valuationSubringMembership g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, b1Impl, b2Impl⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have d0 : 0 < (τ.map im).det := t.1.2.det_pos
  have hslInProof : 0 < ((arithmeticActionImpl γ.1 τ).map im).det := r.1.2.det_pos
  have e : ‖spanBound M τ‖ ^ 4 * (τ.map im).det = ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ 4 * ((arithmeticActionImpl γ.1 τ).map im).det := by
    rw [← (arithmeticActionEqMatrix_2 H.ac γ t.1).2.2, pow_mul ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ 2 2, (H.a2 g M 𝒯 S.maxIdentity).2.2.2.2.2.2.1 γ τ t.1]
    ring
  refine ⟨_, t0, ?_, fun T hT => ?_, ?_⟩
  · have l1 : 1 ≤ B / δ ^ 4 * (‖spanBound M τ‖ ^ 4 * (τ.map im).det) := by
      rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
      exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans
        (le_mul_of_one_le_right (by positivity) b1Impl)
    refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos d0 (w * k))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C * (B / δ ^ 4) ^ (w * k) ≤ _ by linarith) (by positivity)) (by positivity))
    refine ((hC τ t γ r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1 (n := w * k)))).trans_eq ?_
    rw [mul_pow, mul_pow, pow_mul _ 4]
    ring
  · obtain ⟨π, ζ, z, tt, finsuppAntidiagIffDegree⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := finsuppAntidiagIffDegree τ t.1
    have z1Impl : ∀ i, ‖spanBound M (arithmeticActionImpl γ.1 τ) (π i)‖ = ‖s‖ * ‖spanBound M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have z2Impl := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, z1Impl, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at z2Impl
    have powMemAddSubmonoid : δ ≤ ‖s‖ * ‖spanBound M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (z1Impl i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show |D| / δ ^ 4 ^ g ≤ _ by linarith) (Real.exp_pos _).le) (by positivity))
    rw [aevalIdentity_3, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le powMemAddSubmonoid _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (z2Impl.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le))
      (by positivity)
  · rw [e]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) b2Impl hslInProof.le (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem prodMemMvPolynomial (l : MatrixZModCondition g M 𝒯) {T : Finset (toLexInProof g M)} (hT : T ∈ 𝒯) :
    (∏ i ∈ T, MvPolynomial.X i : MvPolynomial (toLexInProof g M) ℂ).IsHomogeneous (4 ^ g) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  simpa [bs.card T hT] using MvPolynomial.IsHomogeneous.prod T (fun i => MvPolynomial.X i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ i

theorem maxIdentityAevalIdentity (H : filterInProof_5) : subringConditionYPairCondition_2 := by
  rintro g 𝔥 G _ a j w G₀ M 𝒯 S f ⟨k, hf⟩ T hT
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 S.maxIdentity
  obtain ⟨-, -, -, nz, -, -, -, afImpl⟩ := H.a2 g M 𝒯 S.maxIdentity
  have ch : SpanBoundBddAevalIdentityData M (4 ^ g) (aevalIdentity_3 M T) := by
    convert afImpl _ _ (prodMemMvPolynomial S.maxIdentity hT) using 1
    funext τ
    simp [aevalIdentity_3]
  refine ⟨2 * e, 4 ^ g + 4 * (w * k) * e, by omega, (ch.differentiableAtGtTop.mono fun τ t => t.1).mul (hf.holo.pow _),
    fun τ t τ' t' s hs => ?_, ?_⟩
  · obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := S.maxIdentity
    obtain ⟨δ, m, rfl⟩ := bs.sep τ t.1 τ' t'.1 ⟨s, fun z => nz τ' t'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, u, x⟩ := S.sep δ m τ t t'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz τ t.1)
    have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t.1
    simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
    have e2 := mul_right_cancel₀ (pow_ne_zero _ hi) e1
    have e3Impl : (j γ τ ^ k) ^ (2 * e) = s ^ (4 * (w * k) * e) :=
      calc _ = (j γ τ ^ 2) ^ (k * e) := by ring
        _ = (s ^ (2 * e)) ^ (2 * w * k) := by rw [(x τ t).2, e2]; ring
        _ = _ := by ring
    rw [ch.inv τ t.1 _ t'.1 s hs, ← (x τ t).1, hf.inv γ u τ t, mul_pow, e3Impl]
    ring
  · obtain ⟨C, δ, n, C0, δ0, h⟩ := sqrtBound H S hf
    obtain ⟨K, hK⟩ := expLeK δ0 (n * e)
    refine ⟨C * C ^ e * K, fun τ t => ?_⟩
    obtain ⟨x, x0, h1, h2, -⟩ := h τ t
    rw [norm_mul, norm_pow, pow_mul]
    refine (mul_le_mul (h2 T hT) (pow_le_pow_left₀ (by positivity) h1 e) (by positivity) (by positivity)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x x0)
        (show 0 ≤ C * C ^ e by positivity)) (by positivity)))
    generalize 4 ^ g = q
    generalize 1 + x = z
    ring

end SubdomainZilberPink.subringConditionYPairCondition_2
