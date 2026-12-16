module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition4

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma mvPolynomialIdentity_203 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => expInProof_2 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma continuousGtMvPolynomial_4 (hAn : MatrixSiegelCondition) {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) P := by
  have hθ : ∀ c, Continuous fun z => expInProof_2 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hθ c)

private lemma ringHomEqEquiv {L : Type} [Field L] {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
    (hρ : RingHomKerCondition L i τ M F ρ) :
    RingHom.ker ρ = idealMvPolynomial_7 L i τ M (Equiv.refl _) (fun _ => 1) := by
  rw [hρ]
  simp only [idealMvPolynomial_3, idealMvPolynomial_7, one_mul, Equiv.refl_apply]

private lemma continuousNeEquiv (hAn : MatrixSiegelCondition) (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69) (hM : 0 < M)
    {L : Type} [Field L] (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
    (hρ : RingHomKerCondition L i τ M F ρ) (h0 : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0)
    (c : CharZeroDerivationRankGermData g M) :
    ∃ Q : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      (Continuous fun z => MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) Q) ∧
      (∀ᵐ z, MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) Q ≠ 0) ∧
      ∀ z, MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) Q ≠ 0 →
        expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) ≠ 0 →
        mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
            (ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) z =
          expInProof_2 M τ z c / expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) := by
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)) = ρ PQ.1 / ρ PQ.2 :=
    ⟨(X c, X (arithmeticAbelianHeights_5 hM)), h0, rfl⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hQrel : hex.choose.2 ∉ idealMvPolynomial_3 L i τ M := by
    rw [← hρ]; exact fun h => hQ (RingHom.mem_ker.mp h)
  have hrel : X c * hex.choose.2 - hex.choose.1 * X (arithmeticAbelianHeights_5 hM) ∈
      idealMvPolynomial_3 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff h0 hQ).mp hPQ
  refine ⟨hex.choose.2, continuousGtMvPolynomial_4 hAn i hτ _, existsMemOfMeasureNeZeroOfAe g M τ hτ L i _ hQrel,
    fun z hQz filterUpwardsInProof_6 => ?_⟩
  have hz := congrFun (RingHom.mem_ker.mp hrel) z
  rw [mvPolynomialIdentity_203] at hz
  simp only [eval₂_sub, eval₂_mul, eval₂_X] at hz
  simp only [mvPolynomialInProof_34, hex, ↓reduceDIte]
  simp only [mvPolynomialEval_3, one_mul, Equiv.refl_apply]
  rw [div_eq_div_iff hQz filterUpwardsInProof_6]
  exact (sub_eq_zero.mp hz).symm

theorem mulPosHnorm : ArithmeticAbelianHeightsCondition_338 := by
  intro updateInProof_19 iSupConstZero hAn existsMemOfMeasureNeZeroOfAe reflInProof_13 schemeInProof_21 g
  obtain ⟨M₁, hM₁, hS⟩ := iSupConstZero g
  obtain ⟨M₂, hM₂, hI⟩ := reflInProof_13 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  have hkerImpl := ringHomEqEquiv hρ
  have hnorm : ∀ c : CharZeroDerivationRankGermData g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => by simp
  have hsep := hS M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy F ρ hρ i τ
    (Equiv.refl _) (fun _ => 1) hτ hnorm hkerImpl
  obtain ⟨c, hc⟩ := updateInProof_19 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m hτ hnorm hkerImpl hsep hm
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have hzeroImpl : ∀ r : Fin g → intermediateFieldInProof_4 hM ρ, ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
        ((r j : intermediateFieldInProof_4 hM ρ) : F)) z (Pi.single k 1)).det = 0 := by
    intro r
    obtain ⟨J, -, hJImpl⟩ := schemeInProof_21 g M hM τ hτ L i F ρ hρ m r
    filter_upwards [hJImpl, hc] with z hz hcz
    rw [← hz, hcz, mul_zero]
  by_cases h0 : ρ (X (arithmeticAbelianHeights_5 hM)) = 0
  · have hg : g = 0 := by
      by_contra hg
      have hbot : intermediateFieldInProof_4 hM ρ ≤ ⊥ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨c, rfl⟩
        have h0Impl : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
        simp only [h0Impl, div_zero, SetLike.mem_coe]
        exact zero_mem _
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        (hbot (m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : intermediateFieldInProof_4 hM ρ).2)
      apply m.isTranscendenceBasis.1.transcendental ⟨0, Nat.pos_of_ne_zero hg⟩
      have hk : ((m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : intermediateFieldInProof_4 hM ρ)) =
          algebraMap L (intermediateFieldInProof_4 hM ρ) a := Subtype.ext ha.symm
      rw [hk]
      exact isAlgebraic_algebraMap a
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    obtain ⟨z, -, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (ae_restrict_of_ae (hzeroImpl isEmptyElim))
    simp [Matrix.det_isEmpty] at hz
  have hθ : ∀ c, Continuous fun z => expInProof_2 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, expInProof_2 M τ z₀ (arithmeticAbelianHeights_5 hM) ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    apply h0
    have hX : X (arithmeticAbelianHeights_5 hM) ∈ RingHom.ker ρ := by
      rw [hρ, idealMvPolynomial_3, RingHom.mem_ker]
      funext z
      rw [mvPolynomialIdentity_203]
      simpa using hallImpl z
    exact RingHom.mem_ker.mp hX
  obtain ⟨I, hI⟩ :=
    hI M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ (arithmeticAbelianHeights_5 hM) z₀ hz₀
  choose Q hQc hIhx hQ using fun j => continuousNeEquiv hAn existsMemOfMeasureNeZeroOfAe hM i hτ hρ h0 (I j)
  have hDrestrict : ContinuousAt (fun z => (Matrix.of fun j k : Fin g => fderiv ℂ
      (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z (arithmeticAbelianHeights_5 hM)) z
        (Pi.single k 1)).det) z₀ := by
    have hmat : ContinuousAt (fun z => Matrix.of fun j k : Fin g => fderiv ℂ
        (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z (arithmeticAbelianHeights_5 hM)) z
          (Pi.single k 1)) z₀ :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
        (((hAn g M τ hτ (I j) z₀ (Set.mem_univ _)).fun_div
          (hAn g M τ hτ _ z₀ (Set.mem_univ _)) hz₀).fderiv.continuousAt).clm_apply
          continuousAt_const
    exact continuous_id.matrix_det.continuousAt.comp hmat
  obtain ⟨U, hU, hUo, hMetricIdentity_8⟩ :=
    eventually_nhds_iff.1 (((hθ _).continuousAt.eventually_ne hz₀).and (hDrestrict.eventually_ne hI))
  obtain ⟨z, hzUImpl, hMeasureExistsMemOfMeasureNeZeroOf, hzQ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hUo.measure_ne_zero volume ⟨z₀, hMetricIdentity_8⟩)
    (ae_restrict_of_ae ((hzeroImpl fun j => expInProof_10 hM ρ (I j)).and (ae_all_iff.2 hIhx)))
  obtain ⟨hz0Impl, hDz⟩ := hU z hzUImpl
  refine hDz (Eq.trans ?_ hMeasureExistsMemOfMeasureNeZeroOf)
  congr 1
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((hθ _).continuousAt.eventually_ne hz0Impl).and
    ((hQc j).continuousAt.eventually_ne (hzQ j))] with w hw
  exact (hQ j w hw.2 hw.1).symm

end Arithmetic.AbelianHeights
