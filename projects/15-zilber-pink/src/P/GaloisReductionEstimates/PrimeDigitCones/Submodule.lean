module
public import P.GaloisReductionEstimates.PrimeDigitCones.DivLeDivIffLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

def submoduleInProof_212 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : MixedSampleSpace → ZMod r) (F : MixedSampleSpace → Γ) : MixedSampleSpace → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem submoduleIdentity_41 {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : MixedSampleSpace → ZMod r} {F : MixedSampleSpace → Γ} {ω : MixedSampleSpace}
    (h : (X ω).val < s * u) : submoduleInProof_212 s u ψ X F ω = ψ ((X ω).val % s) := by
  simp [submoduleInProof_212, h]

theorem dependsOnSubmodule_4 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) {X : MixedSampleSpace → ZMod r} {F : MixedSampleSpace → Γ}
    {I J : Finset MixedAlphabetIndex} (hX : DependsOn X (I : Set MixedAlphabetIndex)) (hF : DependsOn F (J : Set MixedAlphabetIndex)) :
    DependsOn (submoduleInProof_212 s u ψ X F) ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  intro x y h
  have hx : X x = X y := hX fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
  have hf : F x = F y := hF fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
  simp only [submoduleInProof_212, hx, hf]

theorem submoduleInProof_203 {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (hsuImpl : s * u ≤ r) {ψ : ℕ → Γ} (hψ : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : MixedSampleSpace → ZMod r} {F : MixedSampleSpace → Γ} (hX : IsUniformLocal X) (hF : IsUniformLocal F) (indepInProof_44 : Indep X F) :
    IsUniformLocal (submoduleInProof_212 s u ψ X F) := by
  have hloc : Loc (pairVariables X F) := hX.1.evalEqZero hF.1
  have hs0 : 0 < s := by
    obtain ⟨v, hvImpl, _⟩ := hψ (F (fun _ => 0))
    omega
  refine ⟨hloc.rootSharpMordellConjecture fun ω ω' h => ?_, fun c => ?_⟩
  · simp only [pairVariables, Prod.mk.injEq] at h
    simp only [submoduleInProof_212, h.1, h.2]
  obtain ⟨v₀, hv₀, hHuniq, huniq⟩ := hψ c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.rootSharpMordellConjecture fun ω ω' h => by simp only [pairVariables, Prod.mk.injEq] at h; simp only [h.1, h.2]
  have hsplit : eventProbability (fun ω => submoduleInProof_212 s u ψ X F ω = c) =
      eventProbability (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) +
        eventProbability (fun ω => s * u ≤ (X ω).val ∧ F ω = c) := by
    rw [← addIdentity_252 hB fun ω h h' => by omega]
    apply propextSubmoduleEq
    intro ω
    simp only [submoduleInProof_212]
    split_ifs with h
    · constructor
      · intro e
        exact Or.inl ⟨h, huniq _ (Nat.mod_lt _ hs0) e⟩
      · rintro (⟨_, e⟩ | ⟨h', _⟩)
        · rw [e, hHuniq]
        · omega
    · constructor
      · intro e
        exact Or.inr ⟨by omega, e⟩
      · rintro (⟨h', _⟩ | ⟨_, e⟩)
        · exact absurd h' h
        · exact e
  have h1 : eventProbability (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) = u / r := by
    rw [rangeIdentity_24 hX (fun v => v < s * u ∧ v % s = v₀)]
    congr 2
    rw [show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v₀) =
        (Finset.range (s * u)).filter (fun v => v % s = v₀) by ext v; simp; omega]
    exact rangeEqU hv₀
  have h2 : eventProbability (fun ω => s * u ≤ (X ω).val ∧ F ω = c) = ((r - s * u : ℕ) : ℝ) / r * (1 / s) := by
    rw [mulIdentity_56 indepInProof_44 (fun x => s * u ≤ x.val) (· = c), subIdentity_28 hX hsuImpl, hF.2 c, hs]
  rw [hsplit, h1, h2, hs, Nat.cast_sub hsuImpl]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp
  push_cast
  ring

end ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory
