module
public import P.SzpiroConjecture.FixedLocusForms.MulDivisibility
public import P.SzpiroConjecture.FixedLocusForms.DetCoeMatrixEq
public import P.SzpiroConjecture.FixedLocusForms.RangeEqZero
public import P.SzpiroConjecture.FixedLocusForms.ValueEqZero2

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem neZeroNeZero_2 : CorollariesCondition_247 := by
  intro hTr ihxInProof M p f a hp hf ha1Impl hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := ihxInProof M p f a 0 hp hf ha1Impl (by simpa using hap)
  by_cases coprimeCard : p ∣ N
  · obtain ⟨K, rfl⟩ := coprimeCard
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr coprimeCard)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have filterInProof_54 : β 0 0 = 1 := rfl
  have hAddBound_15 : β 1 0 = -N := rfl
  have integerInProof_18 : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have hNBound_10 : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [hAddBound_15]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] matrixGeneralLinearGroup_4 p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have hFinitePlace_2 : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hPlaceIdentity_4 : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := mulDivisibility_5 β hNBound_10 integerInProof_18 hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, detCoeMatrixEq _ hFinitePlace_2 h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact rangeEqZero_9 hp f a hf hap
  have hFactorial := hTr N p g β hp filterInProof_54 hAddBound_15 integerInProof_18 hPlaceIdentity_4
  simp only [hsum, add_zero] at hFactorial
  have hHIdentity : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have hByIdentity_28 : β ∈ Gamma0 N := by
    rw [Gamma0_mem, hAddBound_15]
    simp
  have hIsDedekindDomainIff : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← hHIdentity, SlashAction.slash_mul]
      _ = g := hFactorial _ (Subgroup.mul_mem _ hByIdentity_28 hIsDedekindDomainIff)
      _ = h := by rw [← hHIdentity, hFactorial _ hByIdentity_28]
  exact ha1Impl (valueEqZero_650 hp f a hf hT)

end Corollaries
