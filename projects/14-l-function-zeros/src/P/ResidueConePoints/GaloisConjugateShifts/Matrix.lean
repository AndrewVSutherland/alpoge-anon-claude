module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.NatCastEqNatCastHvvTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixInProof_13 (v : Fin 3) : Matrix (Fin 2) (Fin 2) (𝓞 L) :=
  !![((1 : ℤ) : 𝓞 L), ((-((v.val + 1 : ℕ) : ℤ) : ℤ) : 𝓞 L); ((0 : ℤ) : 𝓞 L), ((1 : ℤ) : 𝓞 L)]

theorem onePointNeZero (v : Fin 3) : (matrixInProof_13 (L := L) v).det = 1 := by
  simp [matrixInProof_13, Matrix.det_fin_two_of]

theorem mIdentity_33 {m m' : ℤ} (hmm : ((m : 𝓞 L)) = ((m' : 𝓞 L))) : m = m' := by
  have h2 := congrArg (fun x : 𝓞 L => (x : L)) hmm
  simp only [map_intCast] at h2
  exact_mod_cast h2

theorem pairwiseGtMatrix : Pairwise fun v v' : Fin 3 =>
    matrixInProof_13 (L := L) v 0 0 * matrixInProof_13 v' 0 1 - matrixInProof_13 v 0 1 * matrixInProof_13 v' 0 0 ≠ 0 := by
  intro v v' hvv' heq
  apply hvv'
  have h1 : (((v.val : ℤ) - v'.val : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by
    simp only [matrixInProof_13] at heq
    simp at heq
    push_cast
    linear_combination heq
  have h2 := mIdentity_33 h1
  exact Fin.ext (by omega)

theorem matrixBound_255 (v : Fin 3) (i j : Fin 2) : ∃ m : ℤ, |m| ≤ 3 ∧ matrixInProof_13 (L := L) v i j = (m : 𝓞 L) := by
  have hvImpl := v.isLt
  fin_cases i <;> fin_cases j
  · exact ⟨1, by norm_num, by simp [matrixInProof_13]⟩
  · exact ⟨-((v.val + 1 : ℕ) : ℤ), abs_le.2 ⟨by omega, by omega⟩, by simp [matrixInProof_13]⟩
  · exact ⟨0, by norm_num, by simp [matrixInProof_13]⟩
  · exact ⟨1, by norm_num, by simp [matrixInProof_13]⟩

theorem numberFieldHouse (v : Fin 3) (i j : Fin 2) :
    NumberField.house (((matrixInProof_13 (L := L) v i j : 𝓞 L)) : L) ≤ ((3 : ℕ) : ℝ) := by
  obtain ⟨m, hm, he⟩ := matrixBound_255 (L := L) v i j
  have e1 : (((m : 𝓞 L)) : L) = (m : L) := by simp
  rw [he, e1, NumberField.house_intCast]
  have h3 : ((|m| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hm
  push_cast at h3 ⊢
  linarith

theorem matrixNeZero_42 {x : 𝓞 L} (hx : ∀ v : ℤ, 1 ≤ v → v ≤ 3 → x ≠ (v : 𝓞 L)) (v : Fin 3) :
    matrixInProof_13 v 0 0 * x + matrixInProof_13 v 0 1 ≠ 0 := by
  intro heq
  have hvImpl := v.isLt
  apply hx ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega)
  simp only [matrixInProof_13] at heq
  simp at heq
  push_cast at heq ⊢
  linear_combination heq

theorem numberFieldBound_4 (ϖ : 𝓞 L) :
    ∃ HsImpl : ℕ, ∀ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L) ≤ HsImpl := by
  refine ⟨⌈∑ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L)⌉₊, fun τ => ?_⟩
  refine le_trans ?_ (Nat.le_ceil _)
  exact Finset.single_le_sum (f := fun τ : L ≃ₐ[ℚ] L => NumberField.house (((τ • ϖ : 𝓞 L)) : L))
    (fun τ _ => NumberField.house_nonneg _) (Finset.mem_univ τ)

theorem injectiveGtOnePoint {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 3 < p) :
    Function.Injective fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : K) : OnePoint K) := by
  intro v v' hvv
  have h1 : (((v.val + 1 : ℕ) : ℤ) : K) = (((v'.val + 1 : ℕ) : ℤ) : K) :=
    OnePoint.coe_injective hvv
  simp only [Int.cast_natCast] at h1
  have h2 := (CharP.natCast_eq_natCast K p).1 h1
  have hvImpl := v.isLt
  have hv' := v'.isLt
  have h3 : v.val + 1 = v'.val + 1 := by
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext (by omega)

end ArtinLSeries.GaloisConjugateShifts.NatCastEqNatCastHvvTheory
