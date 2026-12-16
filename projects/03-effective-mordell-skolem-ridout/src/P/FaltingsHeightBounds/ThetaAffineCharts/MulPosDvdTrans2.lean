module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ChartDomain
public import P.ThetaIntegralModels.GenericSmoothness.ANeMvPolynomial2
public import P.ThetaNullHeights.SiegelMatrices.Derivation
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Filter Topology

variable {g : ℕ}

open Classical in
private def chartDomain_3 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CharZeroDerivationRankGermData g M}
    (f : chartDomain M τ b → ℂ) : (Fin g → ℂ) → ℂ :=
  fun w => if h : w ∈ chartDomain M τ b then f ⟨w, h⟩ else 0

private theorem analyticOnNhdIdentity_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ)
    (b : CharZeroDerivationRankGermData g M) {f : chartDomain M τ b → ℂ} (hf : f ∈ subalgebraChartDomain M τ b) :
    ∃ (N : ℕ) (F : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : chartDomain M τ b, expInProof_2 M τ z b ^ N * f z = F z := by
  have hθ := lamLamBound g M τ hτ b
  unfold subalgebraChartDomain at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    refine ⟨1, fun z => expInProof_2 M τ z c, lamLamBound g M τ hτ c, fun z => ?_⟩
    have hz : expInProof_2 M τ z b ≠ 0 := z.2
    simp only [chartDomain_2, pow_one]
    exact mul_div_cancel₀ _ hz
  | algebraMap r =>
    exact ⟨0, fun _ => r, analyticOnNhd_const, fun z => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => expInProof_2 M τ z b ^ N₂ * F₁ z +
      expInProof_2 M τ z b ^ N₁ * F₂ z, ((hθ.pow N₂).mul hF₁).add ((hθ.pow N₁).mul hF₂),
      fun z => ?_⟩
    simp only [Pi.add_apply]
    rw [← e₁ z, ← e₂ z]
    ring
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => F₁ z * F₂ z, hF₁.mul hF₂, fun z => ?_⟩
    simp only [Pi.mul_apply]
    rw [← e₁ z, ← e₂ z]
    ring

private theorem isDomainInProof_19 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ)
    (b : CharZeroDerivationRankGermData g M) (z₀ : chartDomain M τ b) : IsDomain (subalgebraChartDomain M τ b) := by
  have hθ := lamLamBound g M τ hτ b
  have : Nontrivial (subalgebraChartDomain M τ b) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (fun f : subalgebraChartDomain M τ b => (f : chartDomain M τ b → ℂ) z₀) h
    simp at this
  have : NoZeroDivisors (subalgebraChartDomain M τ b) := by
    refine ⟨fun {f₁ f₂} h12 => ?_⟩
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨h1, h2⟩ := hNeInProof
    obtain ⟨y, hy⟩ : ∃ y : chartDomain M τ b, (f₂ : chartDomain M τ b → ℂ) y ≠ 0 := by
      by_contra hallImpl
      push Not at hallImpl
      exact h2 (Subtype.ext (funext hallImpl))
    obtain ⟨N, F, hF, iooCarrier⟩ := analyticOnNhdIdentity_3 M τ hτ b f₁.2
    obtain ⟨N', G, hG, hDLeG⟩ := analyticOnNhdIdentity_3 M τ hτ b f₂.2
    have hprodImpl : ∀ w, expInProof_2 M τ w b * F w * G w = 0 := by
      intro w
      by_cases hw : expInProof_2 M τ w b = 0
      · simp [hw]
      · have hfh : (f₁ : chartDomain M τ b → ℂ) ⟨w, hw⟩ * (f₂ : chartDomain M τ b → ℂ) ⟨w, hw⟩
            = 0 := by
          have := congrArg
            (fun k : subalgebraChartDomain M τ b => (k : chartDomain M τ b → ℂ) ⟨w, hw⟩) h12
          simpa using this
        have e1 := iooCarrier ⟨w, hw⟩
        have e2 := hDLeG ⟨w, hw⟩
        simp only at e1 e2
        rw [← e1, ← e2]
        calc _ = expInProof_2 M τ w b * expInProof_2 M τ w b ^ N * expInProof_2 M τ w b ^ N' *
              ((f₁ : chartDomain M τ b → ℂ) ⟨w, hw⟩ * (f₂ : chartDomain M τ b → ℂ) ⟨w, hw⟩) := by
              ring
          _ = 0 := by rw [hfh, mul_zero]
    have polynomialEval_19 : G y ≠ 0 := by
      rw [← hDLeG y]
      exact mul_ne_zero (pow_ne_zero _ y.2) hy
    have valuationAlgebraMap_5 : ∀ᶠ w in 𝓝 (y : Fin g → ℂ), G w ≠ 0 :=
      (hG y (Set.mem_univ _)).continuousAt.eventually_ne polynomialEval_19
    have hzeroImpl : (fun w => expInProof_2 M τ w b * F w) =ᶠ[𝓝 (y : Fin g → ℂ)] 0 := by
      filter_upwards [valuationAlgebraMap_5] with w hw
      exact (mul_eq_zero.mp (hprodImpl w)).resolve_right hw
    have hallImpl := (hθ.mul hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hzeroImpl
    apply h1
    apply Subtype.ext
    funext z
    have hz : expInProof_2 M τ z b ≠ 0 := z.2
    have h0 := hallImpl (Set.mem_univ (z : Fin g → ℂ))
    simp only [Pi.zero_apply] at h0
    have hFMemDep : F z = 0 := (mul_eq_zero.mp h0).resolve_left hz
    have e := iooCarrier z
    rw [hFMemDep] at e
    simpa using (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hz)
  exact NoZeroDivisors.to_isDomain _

private theorem isOpenChartDomain (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ)
    (b : CharZeroDerivationRankGermData g M) : IsOpen (chartDomain M τ b) :=
  isOpen_ne_fun (f := fun z => expInProof_2 M τ z b) (g := fun _ => (0 : ℂ))
    (continuousOn_univ.mp (lamLamBound g M τ hτ b).continuousOn) continuous_const

private theorem chartDomainIdentity_3 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CharZeroDerivationRankGermData g M}
    (f : chartDomain M τ b → ℂ) (z : chartDomain M τ b) : chartDomain_3 f z = f z := by
  simp [chartDomain_3, z.2]

private theorem chartDomainIdentity_5 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CharZeroDerivationRankGermData g M}
    (f f' : chartDomain M τ b → ℂ) : chartDomain_3 (f + f') = chartDomain_3 f + chartDomain_3 f' := by
  funext w
  simp only [chartDomain_3, Pi.add_apply]
  split_ifs <;> simp

private theorem chartDomainIdentity_2 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CharZeroDerivationRankGermData g M}
    (f f' : chartDomain M τ b → ℂ) : chartDomain_3 (f * f') = chartDomain_3 f * chartDomain_3 f' := by
  funext w
  simp only [chartDomain_3, Pi.mul_apply]
  split_ifs <;> simp

private theorem chartDomainIdentity {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CharZeroDerivationRankGermData g M}
    (r : ℂ) (f : chartDomain M τ b → ℂ) : chartDomain_3 (r • f) = r • chartDomain_3 f := by
  funext w
  simp only [chartDomain_3, Pi.smul_apply]
  split_ifs <;> simp

private theorem chartDomainIdentity_4 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {b : CharZeroDerivationRankGermData g M} (f : chartDomain M τ b → ℂ) (F : (Fin g → ℂ) → ℂ)
    (hF : ∀ w (hw : w ∈ chartDomain M τ b), f ⟨w, hw⟩ = F w) {z : Fin g → ℂ}
    (hz : z ∈ chartDomain M τ b) : chartDomain_3 f =ᶠ[𝓝 z] F := by
  filter_upwards [(isOpenChartDomain M τ hτ b).mem_nhds hz] with w hw
  simp [chartDomain_3, hw, hF w hw]

private theorem analyticAtChartDomain {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {b : CharZeroDerivationRankGermData g M} {f : chartDomain M τ b → ℂ} (hf : f ∈ subalgebraChartDomain M τ b)
    {z : Fin g → ℂ} (hz : z ∈ chartDomain M τ b) : AnalyticAt ℂ (chartDomain_3 f) z := by
  unfold subalgebraChartDomain at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    have hA : AnalyticAt ℂ (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) z :=
      ((lamLamBound g M τ hτ c) z (Set.mem_univ z)).div
        ((lamLamBound g M τ hτ b) z (Set.mem_univ z)) hz
    exact hA.congr (chartDomainIdentity_4 hτ _ _ (fun w hw => rfl) hz).symm
  | algebraMap r =>
    exact (analyticAt_const (v := r)).congr
      (chartDomainIdentity_4 hτ _ _ (fun w hw => by simp) hz).symm
  | add f f' _ _ hf hf' => rw [chartDomainIdentity_5]; exact hf.add hf'
  | mul f f' _ _ hf hf' => rw [chartDomainIdentity_2]; exact hf.mul hf'

private def chartDomain_9 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : CharZeroDerivationRankGermData g M}
    (k : Fin g) (f : chartDomain M τ b → ℂ) : chartDomain M τ b → ℂ :=
  fun z => fderiv ℂ (chartDomain_3 f) z (Pi.single k 1)

private theorem aevalEqEval_27 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {b : CharZeroDerivationRankGermData g M} (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) (z : chartDomain M τ b) :
    aeval (chartDomain_2 M τ b) P z =
      eval (fun a => expInProof_2 M τ z a / expInProof_2 M τ z b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, chartDomain_2]

private theorem chartDomainMembership {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {b : CharZeroDerivationRankGermData g M}
    (hP : ∀ (c : CharZeroDerivationRankGermData g M) (k : Fin g), ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      ∀ z, expInProof_2 M τ z b ≠ 0 →
        fderiv ℂ (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) z (Pi.single k 1) =
          eval (fun a => expInProof_2 M τ z a / expInProof_2 M τ z b) P)
    (k : Fin g) {f : chartDomain M τ b → ℂ} (hf : f ∈ subalgebraChartDomain M τ b) :
    chartDomain_9 k f ∈ subalgebraChartDomain M τ b := by
  unfold subalgebraChartDomain at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨P, hPc⟩ := hP c k
    have h : chartDomain_9 k (chartDomain_2 M τ b c) = aeval (chartDomain_2 M τ b) P := by
      funext z
      rw [chartDomain_9, (chartDomainIdentity_4 hτ _
        (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) (fun w hw => rfl) z.2).fderiv_eq,
        hPc z z.2, aevalEqEval_27]
    rw [h, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  | algebraMap r =>
    have h : chartDomain_9 k (algebraMap ℂ (chartDomain M τ b → ℂ) r) = 0 := by
      funext z
      rw [chartDomain_9, (chartDomainIdentity_4 hτ _ (fun _ => r) (fun w hw => by simp)
        z.2).fderiv_eq]
      simp
    rw [h]
    exact zero_mem _
  | add f f' hf hf' hfInProof_12 hfInProof_15 =>
    have h : chartDomain_9 k (f + f') = chartDomain_9 k f + chartDomain_9 k f' := by
      funext z
      simp only [chartDomain_9, Pi.add_apply, chartDomainIdentity_5]
      rw [fderiv_add (analyticAtChartDomain hτ hf z.2).differentiableAt
        (analyticAtChartDomain hτ hf' z.2).differentiableAt]
      rfl
    rw [h]
    exact add_mem hfInProof_12 hfInProof_15
  | mul f f' hf hf' hfInProof_12 hfInProof_15 =>
    have h : chartDomain_9 k (f * f') = f * chartDomain_9 k f' + f' * chartDomain_9 k f := by
      funext z
      simp only [chartDomain_9, Pi.add_apply, Pi.mul_apply, chartDomainIdentity_2]
      rw [fderiv_mul (analyticAtChartDomain hτ hf z.2).differentiableAt
        (analyticAtChartDomain hτ hf' z.2).differentiableAt]
      simp [chartDomainIdentity_3]
    rw [h]
    exact add_mem (mul_mem hf hfInProof_15) (mul_mem hf' hfInProof_12)

private def derivationInProof_89 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ)
    (b : CharZeroDerivationRankGermData g M)
    (hP : ∀ (c : CharZeroDerivationRankGermData g M) (k : Fin g), ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      ∀ z, expInProof_2 M τ z b ≠ 0 →
        fderiv ℂ (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) z (Pi.single k 1) =
          eval (fun a => expInProof_2 M τ z a / expInProof_2 M τ z b) P)
    (k : Fin g) : Derivation ℂ (subalgebraChartDomain M τ b) (subalgebraChartDomain M τ b) :=
  Derivation.mk'
    { toFun := fun f => ⟨chartDomain_9 k f, chartDomainMembership hτ hP k f.2⟩
      map_add' := fun f f' => by
        ext z
        change fderiv ℂ (chartDomain_3 (f + f' : chartDomain M τ b → ℂ)) z (Pi.single k 1) = _
        rw [chartDomainIdentity_5, fderiv_add (analyticAtChartDomain hτ f.2 z.2).differentiableAt
          (analyticAtChartDomain hτ f'.2 z.2).differentiableAt]
        rfl
      map_smul' := fun r f => by
        ext z
        change fderiv ℂ (chartDomain_3 (r • f : chartDomain M τ b → ℂ)) z (Pi.single k 1) = _
        rw [chartDomainIdentity,
          fderiv_const_smul (analyticAtChartDomain hτ f.2 z.2).differentiableAt]
        rfl }
    fun f f' => by
      ext z
      change fderiv ℂ (chartDomain_3 (f * f' : chartDomain M τ b → ℂ)) z (Pi.single k 1) = _
      rw [chartDomainIdentity_2, fderiv_mul (analyticAtChartDomain hτ f.2 z.2).differentiableAt
        (analyticAtChartDomain hτ f'.2 z.2).differentiableAt]
      simp [chartDomainIdentity_3, chartDomain_9]

private theorem fderivIdentity_100 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ)
    (b : CharZeroDerivationRankGermData g M)
    (hP : ∀ (c : CharZeroDerivationRankGermData g M) (k : Fin g), ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      ∀ z, expInProof_2 M τ z b ≠ 0 →
        fderiv ℂ (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) z (Pi.single k 1) =
          eval (fun a => expInProof_2 M τ z a / expInProof_2 M τ z b) P)
    (k : Fin g) (c : CharZeroDerivationRankGermData g M) (z : chartDomain M τ b) :
    ((derivationInProof_89 M τ hτ b hP k
      ⟨chartDomain_2 M τ b c, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : subalgebraChartDomain M τ b) :
        chartDomain M τ b → ℂ) z =
      fderiv ℂ (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) z (Pi.single k 1) := by
  change fderiv ℂ (chartDomain_3 (chartDomain_2 M τ b c)) z (Pi.single k 1) = _
  rw [(chartDomainIdentity_4 hτ _
    (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) (fun w hw => rfl) z.2).fderiv_eq]

private theorem evalMemIdeal_7 {n : Type*} (c : n → ℂ) (P : MvPolynomial n ℂ) :
    P - C (eval c P) ∈ Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have h : P + Q - C (eval c (P + Q)) = (P - C (eval c P)) + (Q - C (eval c Q)) := by
      simp only [map_add]; ring
    rw [h]
    exact add_mem hP hQ
  | mul_X P j hP =>
    have hX : (X j - C (c j) : MvPolynomial n ℂ) ∈
        Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) :=
      Ideal.subset_span ⟨j, rfl⟩
    have h : P * X j - C (eval c (P * X j)) =
        P * (X j - C (c j)) + C (c j) * (P - C (eval c P)) := by
      simp only [eval_X, map_mul]; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hP)

private theorem isLocalRingEqIdeal_2 {C : Type*} [CommRing C] [Algebra ℂ C] {n : Type*}
    (p : Ideal C) [p.IsPrime] (x : n → C) (c : n → ℂ)
    (hxc : ∀ j, x j - algebraMap ℂ C (c j) ∈ p) (u : C) (hu : u ∉ p)
    (het : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away u) (x i)) :
        MvPolynomial n ℂ →ₐ[ℂ] Localization.Away u).toRingHom.Etale) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span (Set.range fun j =>
        algebraMap C (Localization.AtPrime p) (x j - algebraMap ℂ C (c j))) := by
  classical
  let pairIdentity : MvPolynomial n ℂ →+* C := (MvPolynomial.aeval x).toRingHom
  have rEqZero : ∀ j, pairIdentity (X j - MvPolynomial.C (c j)) = x j - algebraMap ℂ C (c j) := by
    intro j; simp [pairIdentity]
  set J : Ideal (MvPolynomial n ℂ) :=
    Ideal.span (Set.range fun j => (X j - MvPolynomial.C (c j) : MvPolynomial n ℂ)) with hJImpl
  have hJq : J ≤ p.comap pairIdentity := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change pairIdentity _ ∈ p
    rw [rEqZero]; exact hxc j)
  have realInProof_60 : p.comap pairIdentity = J := by
    refine le_antisymm (fun P hP => ?_) hJq
    have h1 := evalMemIdeal_7 c P
    have h2 : MvPolynomial.C (eval c P) ∈ p.comap pairIdentity := by
      have := sub_mem hP (hJq h1); simpa using this
    have h3 : eval c P = 0 := by
      by_contra hNeInProof
      apply (inferInstance : p.IsPrime).ne_top
      have h4 : pairIdentity (MvPolynomial.C (eval c P)) ∈ p := h2
      rw [show pairIdentity (MvPolynomial.C (eval c P)) = algebraMap ℂ C (eval c P) by simp [pairIdentity]]
        at h4
      exact Ideal.eq_top_of_isUnit_mem _ h4 ((IsUnit.mk0 _ hNeInProof).map _)
    simpa [h3] using h1
  let L := Localization.Away u
  let S := Localization.AtPrime p
  have hle : Submonoid.powers u ≤ p.primeCompl := Submonoid.powers_le.mpr hu
  let : Algebra L S :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L S (Submonoid.powers u) p.primeCompl hle
  have : IsScalarTower C L S :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L S _ _ hle
  have : IsLocalization ((p.primeCompl).map (algebraMap C L)) S :=
    IsLocalization.isLocalization_of_submonoid_le L S _ _ hle
  let fL : MvPolynomial n ℂ →+* L :=
    (MvPolynomial.aeval (fun i ↦ algebraMap C L (x i)) : MvPolynomial n ℂ →ₐ[ℂ] L).toRingHom
  let : Algebra (MvPolynomial n ℂ) L := fL.toAlgebra
  have : Algebra.Etale (MvPolynomial n ℂ) L := het
  let : Algebra (MvPolynomial n ℂ) S := ((algebraMap L S).comp fL).toAlgebra
  have : IsScalarTower (MvPolynomial n ℂ) L S := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified L S :=
    Algebra.FormallyUnramified.of_isLocalization ((p.primeCompl).map (algebraMap C L))
  have : Algebra.FormallyUnramified (MvPolynomial n ℂ) S :=
    Algebra.FormallyUnramified.comp _ L _
  have : Algebra.EssFiniteType L S :=
    Algebra.EssFiniteType.of_isLocalization _ ((p.primeCompl).map (algebraMap C L))
  have : Algebra.EssFiniteType (MvPolynomial n ℂ) S := Algebra.EssFiniteType.comp _ L _
  have hfSImpl : algebraMap (MvPolynomial n ℂ) S = (algebraMap C S).comp pairIdentity := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap L S (fL (MvPolynomial.C a)) = algebraMap C S (pairIdentity (MvPolynomial.C a))
      simp only [fL, pairIdentity, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ C L, ← IsScalarTower.algebraMap_apply C L S]
    · intro i
      change algebraMap L S (fL (X i)) = algebraMap C S (pairIdentity (X i))
      simp only [fL, pairIdentity, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [← IsScalarTower.algebraMap_apply C L S]
  have : (p.comap pairIdentity).IsPrime := Ideal.comap_isPrime pairIdentity p
  let subringInProof_35 := Localization.AtPrime (p.comap pairIdentity)
  let φ : subringInProof_35 →+* S := Localization.localRingHom (p.comap pairIdentity) p pairIdentity rfl
  let : Algebra subringInProof_35 S := φ.toAlgebra
  have : IsLocalHom (algebraMap subringInProof_35 S) := Localization.isLocalHom_localRingHom (p.comap pairIdentity) p pairIdentity rfl
  have : IsScalarTower (MvPolynomial n ℂ) subringInProof_35 S := IsScalarTower.of_algebraMap_eq (fun P => by
    change algebraMap _ S P = φ (algebraMap _ subringInProof_35 P)
    rw [Localization.localRingHom_to_map, hfSImpl]; rfl)
  have : Algebra.FormallyUnramified subringInProof_35 S :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial n ℂ) subringInProof_35 S
  have : Algebra.EssFiniteType subringInProof_35 S := Algebra.EssFiniteType.of_comp (MvPolynomial n ℂ) subringInProof_35 S
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := subringInProof_35) (S := S)
  change IsLocalRing.maximalIdeal S = _
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal (p.comap pairIdentity) subringInProof_35, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, realInProof_60, hJImpl, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun j => ?_))
  simp only [Function.comp_apply, hfSImpl, RingHom.comp_apply, rEqZero]
  rfl

private theorem isDomainFractionRing_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ)
    (b : CharZeroDerivationRankGermData g M)
    (hP : ∀ (c : CharZeroDerivationRankGermData g M) (k : Fin g), ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      ∀ z, expInProof_2 M τ z b ≠ 0 →
        fderiv ℂ (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) z (Pi.single k 1) =
          eval (fun a => expInProof_2 M τ z a / expInProof_2 M τ z b) P)
    (htrImpl : Algebra.trdeg ℂ (subalgebraChartDomain M τ b) ≤ Fintype.card (Fin g))
    (z₀ : chartDomain M τ b) (I : Fin g → CharZeroDerivationRankGermData g M)
    (hJImpl : matrixFderiv_3 M τ b I z₀ ≠ 0) : IsLocalRingMaximalIdealCondition_2 M τ b z₀ I := by
  classical
  have := isDomainInProof_19 M τ hτ b z₀
  let φ : subalgebraChartDomain M τ b →ₐ[ℂ] FractionRing (subalgebraChartDomain M τ b) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let D := derivationInProof_89 M τ hτ b hP
  let x : Fin g → subalgebraChartDomain M τ b := fun j =>
    ⟨chartDomain_2 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩
  let t : subalgebraChartDomain M τ b := (Matrix.of fun a j => D a (x j)).det
  let ev : subalgebraChartDomain M τ b →+* ℂ :=
    (Pi.evalRingHom (fun _ : chartDomain M τ b => ℂ) z₀).comp (subalgebraChartDomain M τ b).val.toRingHom
  have ht0Impl : ev t = matrixFderiv_3 M τ b I z₀ := by
    rw [RingHom.map_det, matrixFderiv_3, ← Matrix.det_transpose]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact fderivIdentity_100 M τ hτ b hP k (I j) z₀
  have ht : t ≠ 0 := fun h => hJImpl (by rw [← ht0Impl, h, map_zero])
  let d : Fin g → Derivation ℂ (FractionRing (subalgebraChartDomain M τ b))
      (FractionRing (subalgebraChartDomain M τ b)) :=
    fun a => Arithmetic.MatrixConditionSubmonoidSingleData.Derivation.derivationInProof_20 (D a)
  have hd : ∀ a y, d a (φ y) = φ (D a y) := fun a y =>
    Arithmetic.MatrixConditionSubmonoidSingleData.Derivation.derivationDerivation (D a) y
  let s : Set (subalgebraChartDomain M τ b) := Subtype.val ⁻¹' Set.range (chartDomain_2 M τ b)
  have hfin : s.Finite := (Set.finite_range _).preimage Subtype.val_injective.injOn
  have hgen : Algebra.adjoin ℂ s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hφt : φ t ≠ 0 := fun h => ht (hφ (by rw [h, map_zero]))
  have hAdjoinEqBy : ∀ y, φ y ∈ Algebra.adjoin ℂ (insert (φ t)⁻¹ (φ '' s)) := by
    intro y
    refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
    rw [← AlgHom.map_adjoin, hgen]
    exact ⟨y, Algebra.mem_top, rfl⟩
  have hdetImpl : (φ t)⁻¹ * (Matrix.of fun a j => d a (φ (x j))).det = 1 := by
    have : (Matrix.of fun a j => d a (φ (x j))) =
        (φ : subalgebraChartDomain M τ b →+* FractionRing (subalgebraChartDomain M τ b)).mapMatrix
          (Matrix.of fun a j => D a (x j)) := by
      ext a j
      simp [hd]
    rw [this, ← RingHom.map_det]
    exact inv_mul_cancel₀ hφt
  obtain ⟨a, ha, het⟩ := AwayLocalizationTheory.aNeMvPolynomial_2 (K := ℂ) φ hφ s hfin
    hgen t (φ t)⁻¹ (mul_inv_cancel₀ hφt) x d (φ t)⁻¹
    (Algebra.subset_adjoin (Set.mem_insert _ _)) hdetImpl (fun y _ a => by rw [hd]; exact hAdjoinEqBy _) htrImpl
  refine isLocalRingEqIdeal_2 (idealInProof_29 M τ b z₀) x
    (fun j => chartDomain_2 M τ b (I j) z₀) (fun j => ?_) _ ?_ het
  · change ev _ = 0
    simp [ev, x]
  · change ev _ ≠ 0
    rw [map_mul, ht0Impl]
    simpa [ev] using mul_ne_zero ha hJImpl

theorem mulPosDvdTrans_5 : MatrixSiegelCondition_91 := by
  intro ofSymmApply hTr g
  obtain ⟨M₁, hM₁, hD⟩ := ofSymmApply g
  obtain ⟨M₂, hM₂, hT⟩ := hTr g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ hτ b z₀ I hJImpl => ?_⟩
  exact isDomainFractionRing_2 M τ hτ b (hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ b)
    (hT M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ b) z₀ I hJImpl

end Arithmetic.AbelianHeights
