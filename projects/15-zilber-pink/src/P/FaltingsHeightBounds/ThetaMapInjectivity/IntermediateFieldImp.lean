module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private theorem rangeMembership_32 {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L →ₐ[L] F)
    (k : intermediateFieldInProof_4 hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : intermediateFieldInProof_4 hM ρ ≤ ⊥ := by
    unfold intermediateFieldInProof_4
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CharZeroDerivationRankGermData 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem isAlgebraicInProof_132 {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L →ₐ[L] F)
    (k : intermediateFieldInProof_4 hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := rangeMembership_32 hM ρ k
  have hk : k = algebraMap L (intermediateFieldInProof_4 hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem valueNeZero_373 {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : CharZeroDerivationRankGermData 0 M ≃ CharZeroDerivationRankGermData 0 M)
    (ε : CharZeroDerivationRankGermData 0 M → ℂ) (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (P : MvPolynomial (CharZeroDerivationRankGermData 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, hkerImpl, idealMvPolynomial_7, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem valueNeZero_350 {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : CharZeroDerivationRankGermData 0 M ≃ CharZeroDerivationRankGermData 0 M)
    (ε : CharZeroDerivationRankGermData 0 M → ℂ) (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (k : intermediateFieldInProof_4 hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    mvPolynomialInProof_34 s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := rangeMembership_32 hM ρ k
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData 0 M) L × MvPolynomial (CharZeroDerivationRankGermData 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [mvPolynomialInProof_34, hex, ↓reduceDIte]
  obtain ⟨hQ, hKIdentity⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at hKIdentity
    exact hk (Subtype.ext hKIdentity)
  exact div_ne_zero (valueNeZero_373 ρ s τ σ ε hkerImpl _ hP z)
    (valueNeZero_373 ρ s τ σ ε hkerImpl _ hQ z)

public theorem intermediateFieldImp : ArithmeticAbelianHeightsCondition_121 := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ hkerImpl n r c hc hae
  refine (?_ : ∃ e : Fin n → intermediateFieldInProof_4 hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => isAlgebraicInProof_132 hM ρ (e j), he⟩
  by_cases hzeroImpl : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := hzeroImpl
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : intermediateFieldInProof_4 hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at hzeroImpl
  match n, r, c, hc, hae, hzeroImpl with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, hzeroImpl =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (valueNeZero_350 hM ρ s τ' σ ε hkerImpl (r 0) (hzeroImpl 0) z) hz
  | m + 2, r, _, _, _, hzeroImpl =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => hzeroImpl 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end Arithmetic.AbelianHeights
