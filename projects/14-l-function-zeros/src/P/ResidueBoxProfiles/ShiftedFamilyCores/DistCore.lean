module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.DivLeDivIffNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem coreInProof_87 (g : mixedRenamingGroup) (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (hA : Loc A) :
    g • coreInProof_27 (w := w) P ρ₀ A = coreInProof_27 (w := w) P ρ₀ (moveVar g A) := by
  unfold coreInProof_27
  rw [isometrySmulLipschitzWithEq, spanIdentity_2, smul_comm, locIdentity g hA]
  congr 2
  funext i
  rw [locIdentity g (Z := fun o => zMod_37 i (A o)) (hA.comp (zMod_37 i))]
  rfl

theorem distSmulEq {X : Type} [MetricSpace X] [RadialMetricAction X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] (g : mixedRenamingGroup)
    (x : X) (h0 : g • (0 : X) = 0) : radius (g • x) = radius x := by
  have h := dist_smul g x 0
  rw [h0] at h
  simpa [radius] using h

theorem distCore (P : Nat.Primes) (ρ₀ : ℝ≥0) (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A₁ A₂ : MixedSampleSpace → ∀ α, ZMod (Q α))
    (h₁ : IsUniformLocal (pairVariables X A₁)) (h₂ : IsUniformLocal (pairVariables X A₂)) {I I₁ : Finset MixedAlphabetIndex} (hd : Disjoint I I₁)
    (hI : DependsOn (pairVariables X A₁) (I : Set MixedAlphabetIndex)) (hI₁ : DependsOn A₂ (I₁ : Set MixedAlphabetIndex)) :
    dist (coreInProof_27 (w := w) P ρ₀ A₁) (coreInProof_27 (w := w) P ρ₀ A₂) ≤
      Real.sqrt 2 * radius (coreInProof_27 (w := w) P ρ₀ A₁) := by
  have hA₁ : IsUniformLocal A₁ := IsUniformLocal.snd h₁
  have hA₂ : IsUniformLocal A₂ := IsUniformLocal.snd h₂
  have hL₁ : Loc A₁ := hA₁.1
  obtain ⟨g, hg⟩ := IsUniformLocal.conj hA₁ hA₂
  set y₁ := coreInProof_27 (w := w) P ρ₀ A₁ with hy₁
  set y₂ := coreInProof_27 (w := w) P ρ₀ A₂ with hy₂
  have hgy : g • y₁ = y₂ := by rw [hy₁, coreInProof_87 g P ρ₀ A₁ hL₁, hg]
  have hn : radius y₂ = radius y₁ := by rw [← hgy]; exact distSmulEq g y₁ (valueEqZero_4 g)
  have hfix : IsFixedByStabilizer A₁ y₁ := fun g' hg' => by rw [hy₁, coreInProof_87 g' P ρ₀ A₁ hL₁, hg']
  have hind : Indep (pairVariables X A₁) A₂ := indepInProof hI hI₁ hd
  have hsnd : IsDeterminedBy A₁ (pairVariables X A₁) := fun _ _ h => congrArg Prod.snd h
  have mulLeAdd : ∀ i, conePairing y₁ (entropyFiltration (w.core P).W' fun o => zMod_37 i (A₂ o)) = 0 := fun i =>
    (matrixIdentity_19 (hind.mono hsnd (fun _ _ h => congrArg (zMod_37 i) h)) hfix).2
  have hlast : conePairing y₁ (entropyFiltration (w.core P).W' A₂) = 0 := (matrixIdentity_19 (hind.mono hsnd (fun _ _ h => h)) hfix).2
  have hip : 0 ≤ conePairing y₁ y₂ := by
    have e1 := matrixBound y₁ (boxSum (Finset.range r) fun i => entropyFiltration (w.core P).W' fun o => zMod_37 i (A₂ o))
      (ρ₀ • entropyFiltration (w.core P).W' A₂)
    have e2 := ArithmeticProofFramework.ResidueGeometry.matrixBound_2 y₁ (Finset.range r) fun i => entropyFiltration (w.core P).W' fun o => zMod_37 i (A₂ o)
    have e3Impl : conePairing y₁ (ρ₀ • entropyFiltration (w.core P).W' A₂) = 0 := by
      have := matrixIdentity_9 1 ρ₀ y₁ (entropyFiltration (w.core P).W' A₂)
      rw [one_smul, hlast] at this
      simpa using this
    have e4 : ∑ i ∈ Finset.range r, conePairing y₁ (entropyFiltration (w.core P).W' fun o => zMod_37 i (A₂ o)) = 0 :=
      Finset.sum_eq_zero fun i _ => mulLeAdd i
    have e5 : y₂ = (boxSum (Finset.range r) fun i => entropyFiltration (w.core P).W' fun o => zMod_37 i (A₂ o)) ⊞₂
      ρ₀ • entropyFiltration (w.core P).W' A₂ := rfl
    rw [e5]
    linarith
  have hd2Impl := integrableOnEqIoi y₁ y₂
  have hsq : dist y₁ y₂ ^ 2 ≤ (Real.sqrt 2 * radius y₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), hd2Impl, hn]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (valueNonneg _))).2

end ArtinLSeries.ShiftedCoefficientFamilies.DivLeDivIffNeZeroTheory
