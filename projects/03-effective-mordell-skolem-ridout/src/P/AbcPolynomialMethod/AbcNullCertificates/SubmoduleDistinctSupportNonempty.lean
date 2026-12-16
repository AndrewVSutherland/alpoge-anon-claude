import P.AbcPolynomialMethod.AbcNullCertificates.MonicConditionCondition
import P.AbcPolynomialMethod.AbcNullCertificates.AddEqMax

noncomputable section
namespace Arithmetic.E.MonicCondition.filterInProof
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.E.MonicCondition

section existsMatrixDiagonal
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem grpOverEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWeightTheory.numberFieldEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWeightTheory.aevalIdentityEqZero (p := p) (FinsuppWeightTheory.numberFieldEqOne h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem hNeIsHomogeneous_2 (h1 : ∀ l, dep l = 1) {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWeightTheory.supportIdentity_3 (grpOverEqDep (p := p) h0) (R := Q) fun b _ =>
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

private theorem elimIdentity_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : idealMvPowerSeries K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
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

end existsMatrixDiagonal

theorem algebraicClosureCharP : FactorialConditionMonicCondition_2 := by
  unfold FactorialConditionMonicCondition_2
  intro S
  induction S with
  | zero =>
    intro N₁
    show PrimeCharPCondition_46 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [addEqMax_3]
    have hκ := ih (inlInProof_2 N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Impl : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimIdentity_18 hl2Impl hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Impl, hS'⟩ := FinsuppWeightTheory.updateLeS h0 hl2Impl hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Impl hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Impl h, h2]
    exact idealDepBound_2 hD (depMemIdealDep hle hb)

theorem submoduleDistinctSupportNonempty_2 : MonicConditionCondition_2 := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submoduleDistinct hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupport.1 (submoduleLeAdd h1) a ha
    rw [depIffSupport_2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (depInProof 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSubmodule hγ (grpOverMemSubmoduleDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submoduleMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Arithmetic.E.MonicCondition.filterInProof
