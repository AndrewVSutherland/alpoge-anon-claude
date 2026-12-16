module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma mvPolynomialIdentity_613 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => expInProof_2 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, eval₂_add] at *; rw [hp, hq]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, eval₂_mul, eval₂_X] at *; rw [hp]; simp

private lemma mvPolynomialIff_27 {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (hρ : RingHomKerCondition L i τ M F ρ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    ρ P = 0 ↔ ∀ z, MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) P = 0 := by
  rw [← RingHom.mem_ker, hρ, idealMvPolynomial_3, RingHom.mem_ker, funext_iff]
  simp only [mvPolynomialIdentity_613, Pi.zero_apply]

private lemma continuousGtMvPolynomial_3 (hAn : MatrixSiegelCondition) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) {L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) P := by
  have h : (fun z => MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) P) =
      fun z => MvPolynomial.eval (fun c => expInProof_2 M τ z c) (MvPolynomial.map i P) := by
    funext z
    rw [MvPolynomial.eval_map]
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun c => continuousOn_univ.mp (hAn g M τ hτ c).continuousOn)

private lemma equivEqMvPolynomial (hAn : MatrixSiegelCondition) (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {L : Type} [Field L] (i : L →+* ℂ)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (hρ : RingHomKerCondition L i τ M F ρ) (P₀ Q₀ : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P₀ / ρ Q₀) =ᶠ[𝓝 z]
      fun w => MvPolynomial.eval₂ i (fun c => expInProof_2 M τ w c) P₀ /
        MvPolynomial.eval₂ i (fun c => expInProof_2 M τ w c) Q₀ := by
  have hvalImpl : ∀ P w, mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => (1 : ℂ)) P w =
      MvPolynomial.eval₂ i (fun c => expInProof_2 M τ w c) P := by
    intro P w
    simp [mvPolynomialEval_3]
  by_cases inrInProof_38 : ρ Q₀ = 0
  · have h0 := (mvPolynomialIff_27 hρ Q₀).1 inrInProof_38
    refine Eventually.of_forall fun z => Eventually.of_forall fun w => ?_
    beta_reduce
    rw [inrInProof_38, div_zero, h0 w, div_zero]
    unfold mvPolynomialInProof_34
    split_ifs with h
    · obtain ⟨hQ, hk⟩ := h.choose_spec
      have hP : ρ h.choose.1 = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hQ
      rw [hvalImpl, hvalImpl, (mvPolynomialIff_27 hρ _).1 hP w, zero_div]
    · rfl
  · have hrep : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
        ρ PQ.2 ≠ 0 ∧ ρ P₀ / ρ Q₀ = ρ PQ.1 / ρ PQ.2 := ⟨(P₀, Q₀), inrInProof_38, rfl⟩
    obtain ⟨hQ, hk⟩ := hrep.choose_spec
    have hPowIdentity_9 : ρ (P₀ * hrep.choose.2 - hrep.choose.1 * Q₀) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff inrInProof_38 hQ).mp hk
    have hcz := (mvPolynomialIff_27 hρ _).1 hPowIdentity_9
    have hnot : ∀ Q, ρ Q ≠ 0 → Q ∉ idealMvPolynomial_3 L i τ M := by
      intro Q hQ' hmem
      rw [← hρ, RingHom.mem_ker] at hmem
      exact hQ' hmem
    filter_upwards [existsMemOfMeasureNeZeroOfAe g M τ hτ L i _ (hnot _ hQ), existsMemOfMeasureNeZeroOfAe g M τ hτ L i _ (hnot _ inrInProof_38)]
      with z hz hz₀
    filter_upwards [(continuousGtMvPolynomial_3 hAn hτ i _).continuousAt.eventually_ne hz,
      (continuousGtMvPolynomial_3 hAn hτ i _).continuousAt.eventually_ne hz₀] with w hw hw₀
    have e := hcz w
    simp only [eval₂_sub, eval₂_mul] at e
    unfold mvPolynomialInProof_34
    simp only [hrep, ↓reduceDIte, hvalImpl]
    rw [div_eq_div_iff hw hw₀]
    linear_combination -e

private lemma valueNeZero_560 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (hg : 0 < g) :
    ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
  intro h0
  have hbot : intermediateFieldInProof_4 hM ρ = ⊥ := by
    rw [intermediateFieldInProof_4, IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    have h0Impl : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CharZeroDerivationRankGermData g M)) = 0 := h0
    simp only [h0Impl, div_zero]
    exact zero_mem _
  have hmem : ((m.coord ⟨0, hg⟩ : intermediateFieldInProof_4 hM ρ) : F) ∈ (⊥ : IntermediateField L F) :=
    hbot ▸ (m.coord ⟨0, hg⟩ : intermediateFieldInProof_4 hM ρ).2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  have hxa : (m.coord ⟨0, hg⟩ : intermediateFieldInProof_4 hM ρ) =
      algebraMap L (intermediateFieldInProof_4 hM ρ) a := Subtype.ext ha.symm
  apply m.isTranscendenceBasis.1.transcendental ⟨0, hg⟩
  show IsAlgebraic L ((m.coord ⟨0, hg⟩ : intermediateFieldInProof_4 hM ρ))
  rw [hxa]
  exact isAlgebraic_algebraMap a

private lemma intermediateFieldIdentity_36 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (hd : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) (c b : CharZeroDerivationRankGermData g M) :
    ((expInProof_10 hM ρ c / expInProof_10 hM ρ b : intermediateFieldInProof_4 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  rw [IntermediateField.coe_div]
  simp only [expInProof_10, expInProof_10]
  exact div_div_div_cancel_right₀ hd _ _

private lemma analyticOnNhdDistinct (hAn : MatrixSiegelCondition) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (b : CharZeroDerivationRankGermData g M) (I : Fin g → CharZeroDerivationRankGermData g M) :
    AnalyticOnNhd ℂ (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
        (Pi.single k 1)).det) {z | expInProof_2 M τ z b ≠ 0} := by
  intro z hz
  have hNormLeX : ∀ j k : Fin g, AnalyticAt ℂ (fun z =>
      fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
        (Pi.single k 1)) z := by
    intro j k
    have hf : AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b)
        {z | expInProof_2 M τ z b ≠ 0} :=
      ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
        ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun _ h => h
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).analyticAt _).comp
      (hf.fderiv z hz)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hNormLeX (σ j) j)

public theorem mulPosDvdTrans_3 : ArithmeticAbelianHeightsCondition_60 := by
  intro hAn existsMemOfMeasureNeZeroOfAe schemeInProof_21 reflInProof_16 updateInProof_19 g
  obtain ⟨M₁, hM₁, hD⟩ := reflInProof_16 g
  obtain ⟨M₂, hM₂, hR⟩ := updateInProof_19 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  obtain ⟨c, hc, hFderiv_5⟩ :=
    hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ L i y hy F ρ hρ m hm
  refine ⟨c, hc, fun b I => ?_⟩
  obtain ⟨J, hFderiv_6, fderivInProof_27⟩ := schemeInProof_21 g M hM τ hτ L i F ρ hρ m
    (fun j => expInProof_10 hM ρ (I j) / expInProof_10 hM ρ b)
  have hdetImpl : ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((expInProof_10 hM ρ (I j) / expInProof_10 hM ρ b : intermediateFieldInProof_4 hM ρ)) : F))
        z (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
          (Pi.single k 1)).det := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      exact Eventually.of_forall fun z => by simp [Matrix.det_isEmpty]
    have hd := valueNeZero_560 hM ρ m hg
    have hallImpl : ∀ᵐ z, ∀ j, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((expInProof_10 hM ρ (I j) / expInProof_10 hM ρ b : intermediateFieldInProof_4 hM ρ)) : F)
          =ᶠ[𝓝 z] fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b := by
      rw [ae_all_iff]
      intro j
      rw [intermediateFieldIdentity_36 hM ρ hd]
      simpa using equivEqMvPolynomial hAn existsMemOfMeasureNeZeroOfAe hτ i ρ hρ (X (I j)) (X b)
    filter_upwards [hallImpl] with z hz
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv_eq]
  have key : ∀ᵐ z, c * mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
      (((J : intermediateFieldInProof_4 hM ρ)) : F) z =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
          (Pi.single k 1)).det := by
    filter_upwards [hFderiv_5, fderivInProof_27, hdetImpl] with z h1 h2 h3
    rw [← h3, ← h2, h1, mul_comm]
  refine ⟨J, hR M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ L i y hy F ρ hρ b J
    ⟨fun z => (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
          (Pi.single k 1)).det / c,
      fun z hz => (analyticOnNhdDistinct hAn hτ b I z hz).div_const, ?_⟩, hFderiv_6, key⟩
  filter_upwards [key] with z hz
  rw [← hz, mul_div_cancel_left₀ _ hc]

end Arithmetic.AbelianHeights
