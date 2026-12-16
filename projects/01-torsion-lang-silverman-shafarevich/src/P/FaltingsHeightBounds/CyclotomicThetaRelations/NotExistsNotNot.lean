module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma mulIdentity_176 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (R : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * expInProof_2 M τ w (σ c)) R z = mvPolynomialEval_3 s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [mvPolynomialEval_3]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [mvPolynomialEval_3, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [mvPolynomialEval_3, eval₂_mul]

private lemma ringHomIffEval {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (R : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    R ∈ idealMvPolynomial_7 L s τ M σ ε ↔ ∀ z, mvPolynomialEval_3 s τ σ ε R z = 0 := by
  rw [idealMvPolynomial_7, RingHom.mem_ker, funext_iff]
  simp only [mulIdentity_176, Pi.zero_apply]

private lemma analyticOnNhdUniv_5 (hAn : MatrixSiegelCondition) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (R : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    AnalyticOnNhd ℂ (mvPolynomialEval_3 s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : mvPolynomialEval_3 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [mvPolynomialEval_3]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : mvPolynomialEval_3 s τ σ ε (p + q) =
        fun z => mvPolynomialEval_3 s τ σ ε p z + mvPolynomialEval_3 s τ σ ε q z := by
      funext z; simp [mvPolynomialEval_3, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : mvPolynomialEval_3 s τ σ ε (p * X c) =
        fun z => mvPolynomialEval_3 s τ σ ε p z * (ε c * expInProof_2 M τ z (σ c)) := by
      funext z; simp [mvPolynomialEval_3, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem notExistsNotNot : ArithmeticAbelianHeightsCondition_246 := by
  intro hAn reflInProof_12 g M L _ F _ _ ρ s τ' σ ε hτ' _ hkerImpl P Q hQ
  set v := mvPolynomialEval_3 s τ' σ ε with hvImpl
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have hNeInProof : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, hkerImpl, ringHomIffEval]
      exact h
    have mvPolynomialInProof_1019 := reflInProof_12 g (v R) (analyticOnNhdUniv_5 hAn s hτ' σ ε R) hNeInProof
    rw [ae_iff]
    simpa only [not_not] using mvPolynomialInProof_1019
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨inrInProof_38, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have hRealEqTrue : mvPolynomialInProof_34 s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [mvPolynomialInProof_34, hex, ↓reduceDIte]
    rfl
  have hPowIdentity_9 : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ idealMvPolynomial_7 L s τ' M σ ε := by
      rw [← hkerImpl, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ inrInProof_38).mp hPQ
    intro z
    have h := (ringHomIffEval s τ' σ ε _).mp hmem z
    simp only [hvImpl, mvPolynomialEval_3, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (analyticOnNhdUniv_5 hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with hUdef
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have hAndIdentity_3 : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ inrInProof_38)
  have hon : ∀ z ∈ U, mvPolynomialInProof_34 s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [hRealEqTrue]
    exact (div_eq_div_iff hz.2 hz.1).mpr (hPowIdentity_9 z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [hAndIdentity_3] with z hz
    exact hon z hz
  · filter_upwards [hAndIdentity_3] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end Arithmetic.AbelianHeights
