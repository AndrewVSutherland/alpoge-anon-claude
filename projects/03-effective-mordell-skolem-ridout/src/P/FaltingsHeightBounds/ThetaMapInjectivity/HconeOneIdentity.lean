module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem mulGt_114 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * expInProof_2 M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * expInProof_2 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (CharZeroDerivationRankGermData g M) L →+* ℂ => φ P) h).symm

private theorem analyticOnNhdUniv_7 (hAn : MatrixSiegelCondition) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    AnalyticOnNhd ℂ (mvPolynomialEval_3 s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : mvPolynomialEval_3 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [mvPolynomialEval_3]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : mvPolynomialEval_3 s τ σ ε (p + q) =
        fun z => mvPolynomialEval_3 s τ σ ε p z + mvPolynomialEval_3 s τ σ ε q z := by
      funext z; simp [mvPolynomialEval_3]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : mvPolynomialEval_3 s τ σ ε (p * X c) =
        fun z => mvPolynomialEval_3 s τ σ ε p z * (ε c * expInProof_2 M τ z (σ c)) := by
      funext z; simp [mvPolynomialEval_3]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem ringHomMemKerEq_3 {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
    {ε : CharZeroDerivationRankGermData g M → ℂ} (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = mvPolynomialEval_3 s τ σ ε Q z := by
  have hmem : P - Q ∈ idealMvPolynomial_7 L s τ M σ ε := by
    rw [← hkerImpl, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * expInProof_2 M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [mulGt_114, mulGt_114, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem valueNeZero_64 (hAn : MatrixSiegelCondition) (reflInProof_12 : AnalyticOnNhdUnivCondition)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
    {ε : CharZeroDerivationRankGermData g M → ℂ} (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, mvPolynomialEval_3 s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, mvPolynomialEval_3 s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ idealMvPolynomial_7 L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * expInProof_2 M τ z (σ c)) Q = 0
      funext z
      rw [← mulGt_114]
      exact hcon z
    rw [← hkerImpl, RingHom.mem_ker] at hmem
    exact hmem
  have mvPolynomialInProof_1019 := reflInProof_12 g _ (analyticOnNhdUniv_7 hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using mvPolynomialInProof_1019)

private theorem oneIdentity_447 (hAn : MatrixSiegelCondition) (reflInProof_12 : AnalyticOnNhdUnivCondition)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) :
    ∀ᵐ z, mvPolynomialInProof_34 s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [valueNeZero_64 hAn reflInProof_12 hτ hkerImpl hQ] with z hz
  rw [mvPolynomialInProof_34, dite_eq_left_of_eq_true (eq_true hex),
    ringHomMemKerEq_3 hkerImpl hPQ' z, div_self hz]

theorem hconeOneIdentity : ArithmeticAbelianHeightsCondition_129 := by
  intro hAn reflInProof_12 g M hM hRI hAlg τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hcone s τ' σ ε hτ' hε hkerImpl k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := oneIdentity_447 hAn reflInProof_12 ρ s hτ' σ ε hkerImpl
  obtain ⟨e, he, hNeInProof, hsum⟩ := hRI τ hτ L i y hy hdefImpl F ρ hcone s τ' σ ε hτ' hε hkerImpl 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz hSubDistinct; simp [Fin.sum_univ_two, hz, hSubDistinct])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have h1Impl : e 1 = 0 := by simpa [h0] using hsum
    exact hNeInProof (funext (Fin.forall_fin_two.2 ⟨h0, h1Impl⟩))
  have hAddLeB : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [hAddLeB, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy hdefImpl hζ F ρ hcone k halg

end Arithmetic.AbelianHeights
