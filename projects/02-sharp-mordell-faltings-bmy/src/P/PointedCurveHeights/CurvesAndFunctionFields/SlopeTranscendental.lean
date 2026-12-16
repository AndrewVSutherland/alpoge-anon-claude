import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace slopeInProof_2

open Module IntermediateField

theorem aBound_8 (a b c : ℤ) (h : ∀ l : ℕ, (l : ℤ) * a ≤ l * b + c) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hl := h (c.toNat + 1)
  have hc : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  push_cast at hl
  nlinarith

section
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]

theorem maxIdentity_23 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) :
    max 1 (a ^ m) = (max 1 a) ^ m := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ zero_le h)]

theorem mono (hstdImpl : TranscendentalElimConditionCondition) (valuationAlgebraMap_6 : TranscendentalFiniteDimensional k K) {ψ : K} (hψ : Transcendental k ψ)
    {m M : ℕ} (h : m ≤ M) : submoduleInProof_58 k ψ m ≤ submoduleInProof_58 k ψ M := by
  have hs := (hstdImpl k K valuationAlgebraMap_6 ψ hψ).2.2.2.1
  intro f hf
  rw [hs] at hf ⊢
  intro W hW
  exact (hf W hW).trans (pow_le_pow_right₀ (le_max_left _ _) h)

theorem comp (hstdImpl : TranscendentalElimConditionCondition) (valuationAlgebraMap_6 : TranscendentalFiniteDimensional k K) {ψ φ : K} (hψ : Transcendental k ψ)
    (hφ : Transcendental k φ) {m : ℕ} (hm : φ ∈ submoduleInProof_58 k ψ m) (l : ℕ) :
    submoduleInProof_58 k φ l ≤ submoduleInProof_58 k ψ (m * l) := by
  have hs := (hstdImpl k K valuationAlgebraMap_6 ψ hψ).2.2.2.1
  have ht := (hstdImpl k K valuationAlgebraMap_6 φ hφ).2.2.2.1
  rw [hs] at hm
  intro f hf
  rw [ht] at hf
  rw [hs]
  intro W hW
  refine (hf W hW).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le (max_le (one_le_pow₀ (le_max_left _ _)) (hm W hW)) l

theorem submoduleIdentity_201 (hstdImpl : TranscendentalElimConditionCondition) (valuationAlgebraMap_6 : TranscendentalFiniteDimensional k K) {ψ : K} (hψ : Transcendental k ψ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) : submoduleInProof_58 k (ψ ^ m) l = submoduleInProof_58 k ψ (m * l) := by
  have hs := (hstdImpl k K valuationAlgebraMap_6 ψ hψ).2.2.2.1
  have ht := (hstdImpl k K valuationAlgebraMap_6 (ψ ^ m) (hψ.pow hm)).2.2.2.1
  ext f
  rw [hs, ht]
  refine forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [map_pow, maxIdentity_23, pow_mul]

theorem fin (e : DegreeMvPolynomialCondition) (hsep : EvenLatticeCondition) (hstdImpl : TranscendentalElimConditionCondition) (valuationAlgebraMap_6 : TranscendentalFiniteDimensional k K) {ψ : K}
    (hψ : Transcendental k ψ) (m : ℕ) : FiniteDimensional k (submoduleInProof_58 k ψ m) := by
  have : FiniteDimensional k⟮ψ⟯ K := (hsep k K valuationAlgebraMap_6).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ this
  have hd : 0 < finrank k⟮ψ⟯ K := Module.finrank_pos
  set M := c.toNat + m + 1 with hM
  have h1 := hc M
  rw [abs_le] at h1
  have hc' : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hpos : 0 < finrank k (submoduleInProof_58 k ψ M) := by
    have hd' : (1 : ℤ) ≤ finrank k⟮ψ⟯ K := by exact_mod_cast hd
    have : (0 : ℤ) < finrank k (submoduleInProof_58 k ψ M) := by
      push_cast [hM] at h1
      nlinarith
    exact_mod_cast this
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (mono hstdImpl valuationAlgebraMap_6 hψ (by omega : m ≤ M))

end

theorem rangeEqIdeal : DegreeLeBoundedDegreeCondition_3 := by
  intro e hsep hstdImpl k K _ _ _ _ valuationAlgebraMap_6 ψ m hψ
  have hMapZeroIdentity : FiniteDimensional k⟮ψ⟯ K := (hsep k K valuationAlgebraMap_6).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ hMapZeroIdentity
  refine ⟨fin e hsep hstdImpl valuationAlgebraMap_6 hψ m, fun hm => ?_, fun φ measurableInProof_43 hφ => ?_⟩
  · have measurableInProof_45 := hψ.pow hm
    have : FiniteDimensional k⟮ψ ^ m⟯ K := (hsep k K valuationAlgebraMap_6).1 _ measurableInProof_45
    obtain ⟨c', hc'⟩ := e.slope k K _ measurableInProof_45 this
    have key : ∀ l : ℕ, |((finrank k⟮ψ ^ m⟯ K : ℤ) - m * finrank k⟮ψ⟯ K) * l| ≤ c + c' := by
      intro l
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [submoduleIdentity_201 hstdImpl valuationAlgebraMap_6 hψ hm l] at h2
      rw [abs_le] at h1 h2 ⊢
      push_cast at h1 h2
      constructor <;> nlinarith
    have a1 := aBound_8 (finrank k⟮ψ ^ m⟯ K) (m * finrank k⟮ψ⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    have a2 := aBound_8 (m * finrank k⟮ψ⟯ K) (finrank k⟮ψ ^ m⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    exact_mod_cast le_antisymm a1 a2
  · have : FiniteDimensional k⟮φ⟯ K := (hsep k K valuationAlgebraMap_6).1 φ hφ
    obtain ⟨c', hc'⟩ := e.slope k K φ hφ this
    have a := aBound_8 (finrank k⟮φ⟯ K) (m * finrank k⟮ψ⟯ K) (c + c') (by
      intro l
      have := fin e hsep hstdImpl valuationAlgebraMap_6 hψ (m * l)
      have h0 : finrank k (submoduleInProof_58 k φ l) ≤ finrank k (submoduleInProof_58 k ψ (m * l)) :=
        Submodule.finrank_mono (comp hstdImpl valuationAlgebraMap_6 hψ hφ measurableInProof_43 l)
      have h0Impl : (finrank k (submoduleInProof_58 k φ l) : ℤ) ≤ finrank k (submoduleInProof_58 k ψ (m * l)) := by
        exact_mod_cast h0
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [abs_le] at h1 h2
      push_cast at h1 h2
      nlinarith)
    exact_mod_cast a

end slopeInProof_2

theorem slopeInProof_2 : DegreeLeBoundedDegreeCondition_3 := slopeInProof_2.rangeEqIdeal

end Arithmetic.SmoothCurve
