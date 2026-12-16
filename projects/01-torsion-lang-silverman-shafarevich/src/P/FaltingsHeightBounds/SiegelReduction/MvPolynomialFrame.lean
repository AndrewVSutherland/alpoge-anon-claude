module

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition6

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial Filter Topology

private def frameInProof_79 {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * expInProof M τ c) (fun f => s ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ f)

private lemma addIdentity_1166 {g : ℕ} (p : arithmeticAbelianHeights g) (a b : Fin g) :
    matrixInProof_67 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [matrixInProof_67, Matrix.single_apply]

private lemma sumEqX_5 {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : arithmeticAbelianHeights g → ℂ, ∑ q, t q • matrixInProof_67 q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, addIdentity_1166]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : arithmeticAbelianHeights g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : arithmeticAbelianHeights g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma siegelMatrix_2 (g : ℕ) : SiegelImpl (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma siegel_17 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : SiegelImpl A)
    (hB : SiegelImpl B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    SiegelImpl (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma siegelGtAdd {g M : ℕ} (hθ : MatrixSiegelCondition_5) (hW : MatrixSiegelCondition_50)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : SiegelImpl (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, SiegelImpl (τ₀ + z • D)) ∧
    (∀ c : CharZeroDerivationRankGermData g M,
      DifferentiableAt ℂ (fun z => expInProof M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => genFinsuppMembership M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := sumEqX_5 hD
  set σ := τ₀ + z₀ • D with hσ
  have hLogBound_36 : ∀ z : ℂ, τ₀ + z • D = matrixInProof_77 σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • matrixInProof_67 p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [matrixInProof_77, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [hLogBound_36]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => expInProof M (matrixInProof_77 σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => expInProof M (τ₀ + z • D) c) =
        (fun u => expInProof M (matrixInProof_77 σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, hLogBound_36 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => genFinsuppMembership M (matrixInProof_77 σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => genFinsuppMembership M (τ₀ + z • D) f) =
        (fun u => genFinsuppMembership M (matrixInProof_77 σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, hLogBound_36 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma differentiableAtGtAeval {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun z => x z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (x z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx n)

private lemma aevalEqZero_192 {g M : ℕ} (hθ : MatrixSiegelCondition_5) (hW : MatrixSiegelCondition_50)
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ frameInProof_39 g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (isSymmInProof_32 : SiegelImpl τ₀) (hτ₁ : SiegelImpl τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (frameInProof_79 M s₀ τ₀) P ≠ 0) : aeval (frameInProof_79 M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with denInProof_12
  have hD : D.IsSymm := hτ₁.1.sub isSymmInProof_32.1
  set Ω : Set ℂ := {z | SiegelImpl (τ₀ + z • D)} with mvPowerSeriesPderiv
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (siegelGtAdd (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show SiegelImpl _
    rw [e]
    exact siegel_17 hz hw ha hb hab
  have hfunImpl : ∀ R : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (frameInProof_79 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := siegelGtAdd (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (differentiableAtGtAeval (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set mvPolynomialPowerSeries := fun z => aeval (frameInProof_79 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set mvPolynomialEval_2 := fun z => aeval (frameInProof_79 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [mvPowerSeriesPderiv] using isSymmInProof_32
  have h1 : (1 : ℂ) ∈ Ω := by simpa [mvPowerSeriesPderiv, denInProof_12] using hτ₁
  have hprodImpl : ∀ z ∈ Ω, mvPolynomialPowerSeries z * mvPolynomialEval_2 z = 0 := by
    intro z hz
    have := hPQ (frameInProof_79 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [mvPolynomialPowerSeries, mvPolynomialEval_2, frameInProof_79] using this
  have hP0 : mvPolynomialPowerSeries 0 ≠ 0 := by simpa [mvPolynomialPowerSeries] using hP
  have hHopen : ∀ᶠ z in 𝓝 (0 : ℂ), mvPolynomialPowerSeries z ≠ 0 :=
    ((hfunImpl P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have hConstRingHom : mvPolynomialEval_2 =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hHopen, hopen.mem_nhds h0] with z hz hPullEqBy
    exact (mul_eq_zero.1 (hprodImpl z hPullEqBy)).resolve_left hz
  have hzeroImpl := ((hfunImpl Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 hConstRingHom h1
  simpa [mvPolynomialEval_2, denInProof_12] using hzeroImpl

public theorem mvPolynomialFrame_2 : ArithmeticAbelianHeightsCondition_111 := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ) ∈ idealMvPolynomial_19 g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [idealMvPolynomial_19, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, siegelMatrix_2 g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [idealMvPolynomial_19, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, isSymmInProof_32, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact aevalEqZero_192 hθ hW hPQ isSymmInProof_32 hτ₁ s₁ hx₀

end Arithmetic.AbelianHeights
