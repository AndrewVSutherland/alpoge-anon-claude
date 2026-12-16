module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionCondition
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne

@[expose] public section

namespace Arithmetic.Roth
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_4 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWeightTheory.numberFieldEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWeightTheory.aevalIdentityEqZero (p := p) (FinsuppWeightTheory.numberFieldEqOne h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem hNeIsHomogeneous_3 (h1 : ∀ l, dep l = 1) {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWeightTheory.supportIdentity_3 (depIdentity_4 (p := p) h0) (R := Q) fun b _ =>
    FinsuppWeightTheory.neZeroLeLog (fun l l' hl => congrArg (fun w : elimInr dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeInProof : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegImpl : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWeightTheory.depFinsupp (p := p) h0]
    exact depIffSupport_2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeInProof
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeInProof, fun b hb => ?_, hdegImpl a ha, hh⟩
  exact_mod_cast (hdegImpl b (mem_support_iff.2 hb)).trans (hdegImpl a ha).symm

private theorem submoduleDepDistinct_2 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : idealMvPowerSeries K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : idealMvPowerSeries K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDep_2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depInProof_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : elimInr dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBound_73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submoduleDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWeightTheory.valueNonneg_67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBound_73 hD'

private theorem nLeFactorial_2 (S N : ℕ) : N ≤ factorialInProof_5 S N :=
  (Nat.le_succ N).trans (Nat.le_self_pow (by positivity) _)

private theorem factorialBound_51 (S N : ℕ) : factorialInProof_5 S ((N + 1) * N) ≤ factorialInProof_5 (S + 1) N := by
  unfold factorialInProof_5
  rw [pow_succ', pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [sq, mul_add_one]
  exact Nat.add_le_add_left (Nat.le_add_left 1 N) _

theorem depSingleLeSum : PrimeFactorialCondition := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_3 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (hLe_74.trans_le hN)).trans (nLeFactorial_2 _ _),
      FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_3 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (hLe_74.trans_le hN)).trans (nLeFactorial_2 _ _),
        FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Impl : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      submoduleDepDistinct_2 hl2Impl hQ hγ hN ((nLeFactorial_2 _ _).trans_lt hp)
    obtain ⟨hle, h0Impl, hS'⟩ := FinsuppWeightTheory.updateLeS h0 hl2Impl hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ :=
      ih ((N₁ + 1) * N₁) p ((factorialBound_51 S N₁).trans_lt hp) K ι _ Q' γ' h0Impl hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, hMulBound_30.trans (factorialBound_51 S N₁), ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Impl h, h2]
    exact idealDepBound_2 hD (depMemIdealDep hle hb)

end Arithmetic.Roth
