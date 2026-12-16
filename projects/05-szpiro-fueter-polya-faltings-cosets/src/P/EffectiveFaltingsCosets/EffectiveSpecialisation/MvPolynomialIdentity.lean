module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Max
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

theorem mvPolynomialIdentity_192 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m m' : ℕ} (hx : AevalPderivCondition T ρ x)
    (hρ : ∀ i ∉ T, Bounded m (ρ i)) (hex : Exceptional m' fun t : T => x t) :
    ∃ s ∈ T, ∃ ρ' : ι → MvPolynomial ι ℤ, AevalPderivCondition (T.erase s) ρ' x ∧
      (∀ i ∉ T.erase s, Bounded (maxInProof_54 m m') (ρ' i)) ∧ ∀ i ∉ T, ρ' i = ρ i := by
  obtain ⟨H, hH, boundedDegree_138, hAevalIdentity_5⟩ := hex
  have hsize : m' * (m' + 1) ≤ (m' + 1) ^ (m' + 1) := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp
    · calc m' * (m' + 1) ≤ (m' + 1) ^ 2 := by nlinarith
        _ ≤ (m' + 1) ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨H', s, hBoundedDegreeIdentity_7, h0, h1⟩ := boundedDegree_138.totalDegreeEqAeval_5 hH hAevalIdentity_5 hsize
  set P : MvPolynomial ι ℤ := rename Subtype.val H' with hP
  have hPx : aeval x P = 0 := by rw [hP, aeval_rename]; exact h0
  have hPs : aeval x (pderiv (s : ι) P) ≠ 0 := by
    rw [hP, pderiv_rename Subtype.val_injective, aeval_rename]; exact h1
  have hPl : ∀ l ∉ T, pderiv l P = 0 := by
    intro l hl
    refine pderiv_eq_zero_of_notMem_vars fun hvImpl => hl ?_
    obtain ⟨t, -, rfl⟩ := mem_vars_rename Subtype.val H' hvImpl
    exact t.2
  have hPb : Bounded ((m' + 1) ^ (m' + 1)) P := hBoundedDegreeIdentity_7.rename Subtype.val
  have hsTImpl : (s : ι) ∉ T.erase s := Finset.notMem_erase _ _
  have hUpdateIdentity_9 : ∀ i ∉ T, Function.update ρ s P i = ρ i := fun i hi =>
    Function.update_of_ne (fun (h : i = s) => hi (h ▸ s.2)) _ _
  have hnotMem : ∀ i ∉ T.erase s, i ≠ (s : ι) → i ∉ T := fun i hi his hT =>
    hi (Finset.mem_erase.mpr ⟨his, hT⟩)
  refine ⟨s, s.2, Function.update ρ s P, ⟨fun i hi => ?_, fun v hvImpl hkerImpl => ?_⟩, fun i hi => ?_,
    hUpdateIdentity_9⟩
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact hPx
    · rw [hUpdateIdentity_9 i (hnotMem i hi his)]; exact hx.1 i (hnotMem i hi his)
  · have hs0 : v s = 0 := by
      have h := hkerImpl s hsTImpl
      rw [Function.update_self, Finset.sum_eq_single (s : ι)] at h
      · exact (mul_eq_zero.mp h).resolve_right hPs
      · intro l _ hl
        by_cases hLogBound_42 : l ∈ T
        · rw [hvImpl l (Finset.mem_erase.mpr ⟨hl, hLogBound_42⟩), zero_mul]
        · rw [hPl l hLogBound_42, map_zero, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    refine hx.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hls : l = s
      · rw [hls]; exact hs0
      · exact hvImpl l (Finset.mem_erase.mpr ⟨hls, hl⟩)
    · have h := hkerImpl i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [hUpdateIdentity_9 i hi] at h
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact Bounded.mono (le_max_right _ _) hPb
    · rw [hUpdateIdentity_9 i (hnotMem i hi his)]
      exact Bounded.mono (le_max_left _ _) (hρ i (hnotMem i hi his))

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
