module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.HasSumGtHasAntidiagonal

@[expose] public section

namespace Corollaries

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
def HasSumQParamCondition_2 (A : Subring ℂ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (K : ℕ) (β : ℕ → ℂ), (∀ k, β k ∈ A) ∧
    ∀ τ : ℍ, HasSum (fun k => β k * qParam n τ ^ k) (qParam n τ ^ K * f τ)

private theorem hasSumGtPow_3 {β : ℕ → ℂ} {x S : ℂ} (M : ℕ)
    (h : HasSum (fun k => β k * x ^ k) S) :
    HasSum (fun k => (if M ≤ k then β (k - M) else 0) * x ^ k) (x ^ M * S) := by
  have hinj : Function.Injective (fun k : ℕ => k + M) := add_left_injective M
  rw [← hinj.hasSum_iff]
  · convert h.mul_left (x ^ M) using 1
    ext k
    simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
      Nat.add_sub_cancel, pow_add]
    ring
  · intro k hk
    have hMk : ¬ M ≤ k := fun hle => hk ⟨k - M, Nat.sub_add_cancel hle⟩
    simp [hMk]

private theorem lamMemIcc {A : Subring ℂ} {β : ℕ → ℂ} (hβ : ∀ k, β k ∈ A) (M k : ℕ) :
    (if M ≤ k then β (k - M) else 0) ∈ A := by
  split_ifs
  · exact hβ _
  · exact A.zero_mem

theorem corollariesInProof_178 {A : Subring ℂ} {n N : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ}
    (hβ : ∀ k, β k ∈ A) (h : SummableExpCondition n N f β) : HasSumQParamCondition_2 A n f := by
  exact ⟨N, β, hβ, h.2⟩

theorem aGt_3 {A : Subring ℂ} (n : ℕ) {a : ℂ} (ha : a ∈ A) :
    HasSumQParamCondition_2 A n fun _ => a := by
  refine ⟨0, fun k => if k = 0 then a else 0, fun k => ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs
    · exact ha
    · exact A.zero_mem
  · convert hasSum_single (f := fun k => (if k = 0 then a else 0) * qParam n τ ^ k) 0
      (fun k hk => by simp [hk]) using 1
    simp

theorem HasSumQParamCondition_2.add {A : Subring ℂ} {n : ℕ} {f g : ℍ → ℂ} (hf : HasSumQParamCondition_2 A n f)
    (hg : HasSumQParamCondition_2 A n g) : HasSumQParamCondition_2 A n (f + g) := by
  obtain ⟨K₁, β, hβ, hf⟩ := hf
  obtain ⟨K₂, γ, hγ, hg⟩ := hg
  refine ⟨K₁ + K₂, fun k => (if K₂ ≤ k then β (k - K₂) else 0) + (if K₁ ≤ k then γ (k - K₁) else 0),
    fun k => A.add_mem (lamMemIcc hβ K₂ k) (lamMemIcc hγ K₁ k), fun τ => ?_⟩
  convert (hasSumGtPow_3 K₂ (hf τ)).add (hasSumGtPow_3 K₁ (hg τ)) using 1
  · ext k
    ring
  · simp only [Pi.add_apply, pow_add]
    ring

theorem HasSumQParamCondition_2.existsCharZeroIsAlgClosed {A : Subring ℂ} {n : ℕ} {f : ℍ → ℂ} (hf : HasSumQParamCondition_2 A n f) :
    HasSumQParamCondition_2 A n (-f) := by
  obtain ⟨K, β, hβ, hf⟩ := hf
  refine ⟨K, fun k => -β k, fun k => A.neg_mem (hβ k), fun τ => ?_⟩
  convert (hf τ).neg using 1
  · ext k
    ring
  · simp only [Pi.neg_apply]
    ring

theorem HasSumQParamCondition_2.mul {A : Subring ℂ} {n : ℕ} (hn : 0 < n) {f g : ℍ → ℂ}
    (hf : HasSumQParamCondition_2 A n f) (hg : HasSumQParamCondition_2 A n g) : HasSumQParamCondition_2 A n (f * g) := by
  obtain ⟨K₁, β, hβ, hf⟩ := hf
  obtain ⟨K₂, γ, hγ, hg⟩ := hg
  refine ⟨K₁ + K₂, fun k => ∑ ijImpl ∈ Finset.HasAntidiagonal.antidiagonal k, β ijImpl.1 * γ ijImpl.2,
    fun k => A.sum_mem fun ijImpl _ => A.mul_mem (hβ _) (hγ _), fun τ => ?_⟩
  convert hasSumGtHasAntidiagonal_2 hn hf hg τ using 1
  simp only [Pi.mul_apply, pow_add]
  ring

def subringInProof_183 (A : Subring ℂ) {n : ℕ} (hn : 0 < n) : Subring (ℍ → ℂ) where
  carrier := {f | HasSumQParamCondition_2 A n f}
  zero_mem' := aGt_3 n A.zero_mem
  one_mem' := aGt_3 n A.one_mem
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.existsCharZeroIsAlgClosed
  mul_mem' hf hg := hf.mul hn hg

end Corollaries
