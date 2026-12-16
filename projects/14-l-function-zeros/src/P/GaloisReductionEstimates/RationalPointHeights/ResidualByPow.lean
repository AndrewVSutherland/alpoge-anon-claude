module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinLSeries.FamilyOperations.RenamingPermTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

abbrev SizeCarrier_4 (I : Finset MixedAlphabetIndex) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))

theorem iffElimCondition {S : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} : (outsidePartition S) ω ω' ↔ ∀ n ∉ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m
    funext m
    exact h m.1 m.2

theorem valuationBoundIff {S : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} : (coordinatePartition S) ω ω' ↔ ∀ n ∈ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : S => ω m) = fun m : S => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : S => ω m) = fun m : S => ω' m
    funext m
    exact h m.1 m.2

theorem renamingInProof_6 {g : Equiv.Perm MixedSampleSpace} {S : Finset MixedAlphabetIndex} (h₁ : ∀ ω, ∀ n ∉ S, g ω n = ω n)
    (h₂ : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → ∀ n ∈ S, g ω n = g ω' n) : Renaming g S :=
  ⟨fun ω => iffElimCondition.2 (h₁ ω), fun ω ω' h => valuationBoundIff.2 (h₂ ω ω' (valuationBoundIff.1 h))⟩

def linearIndependentIdentity (I : Finset MixedAlphabetIndex) (ω : MixedSampleSpace) (x : SizeCarrier_4 I) : MixedSampleSpace := fun n => if h : n ∈ I then x ⟨n, h⟩ else ω n

theorem submoduleSizeIdentity_12 (I : Finset MixedAlphabetIndex) (ω : MixedSampleSpace) : linearIndependentIdentity I ω (submoduleSize I ω) = ω := by
  funext n
  unfold linearIndependentIdentity submoduleSize
  split_ifs <;> rfl

theorem submoduleSizeEqX_2 (I : Finset MixedAlphabetIndex) (ω : MixedSampleSpace) (x : SizeCarrier_4 I) : submoduleSize I (linearIndependentIdentity I ω x) = x := by
  funext n
  simp [linearIndependentIdentity, submoduleSize, n.2]

theorem artinLSeriesEq_3 {I : Finset MixedAlphabetIndex} (ω : MixedSampleSpace) (x : SizeCarrier_4 I) {n : MixedAlphabetIndex} (h : n ∉ I) : linearIndependentIdentity I ω x n = ω n := by
  simp [linearIndependentIdentity, h]

theorem artinLSeriesEq_2 {I : Finset MixedAlphabetIndex} (ω : MixedSampleSpace) (x : SizeCarrier_4 I) {n : MixedAlphabetIndex} (h : n ∈ I) : linearIndependentIdentity I ω x n = x ⟨n, h⟩ := by
  simp [linearIndependentIdentity, h]

theorem unfoldEqInProof_17 (I : Finset MixedAlphabetIndex) (ω : MixedSampleSpace) (x y : SizeCarrier_4 I) : linearIndependentIdentity I (linearIndependentIdentity I ω x) y = linearIndependentIdentity I ω y := by
  funext n
  unfold linearIndependentIdentity
  split_ifs <;> rfl

def residualByPow (I : Finset MixedAlphabetIndex) (Φ : MixedSampleSpace → Equiv.Perm (SizeCarrier_4 I))
    (hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω') : Equiv.Perm MixedSampleSpace where
  toFun ω := linearIndependentIdentity I ω (Φ ω (submoduleSize I ω))
  invFun ω := linearIndependentIdentity I ω ((Φ ω).symm (submoduleSize I ω))
  left_inv ω := by
    have h : Φ (linearIndependentIdentity I ω (Φ ω (submoduleSize I ω))) = Φ ω := hΦ _ _ fun n hn => artinLSeriesEq_3 _ _ hn
    simp only [h, submoduleSizeEqX_2, Equiv.symm_apply_apply, unfoldEqInProof_17, submoduleSizeIdentity_12]
  right_inv ω := by
    have h : Φ (linearIndependentIdentity I ω ((Φ ω).symm (submoduleSize I ω))) = Φ ω := hΦ _ _ fun n hn => artinLSeriesEq_3 _ _ hn
    simp only [h, submoduleSizeEqX_2, Equiv.apply_symm_apply, unfoldEqInProof_17, submoduleSizeIdentity_12]

section Twist

variable {I : Finset MixedAlphabetIndex} {Φ : MixedSampleSpace → Equiv.Perm (SizeCarrier_4 I)} {hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω'}

theorem residualByPowEqSubmoduleSize (ω : MixedSampleSpace) : residualByPow I Φ hΦ ω = linearIndependentIdentity I ω (Φ ω (submoduleSize I ω)) := rfl

theorem residualByPowEqSubmoduleSize_2 (ω : MixedSampleSpace) : (residualByPow I Φ hΦ).symm ω = linearIndependentIdentity I ω ((Φ ω).symm (submoduleSize I ω)) := rfl

theorem renamingResidualByPow {S : Finset MixedAlphabetIndex} (hIS : I ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → Φ ω = Φ ω') :
    Renaming (residualByPow I Φ hΦ) S := by
  refine renamingInProof_6 (fun ω n hn => artinLSeriesEq_3 _ _ fun h => hn (hIS h)) fun ω ω' h n hn => ?_
  rw [residualByPowEqSubmoduleSize, residualByPowEqSubmoduleSize, hS ω ω' h]
  have hx : submoduleSize I ω = submoduleSize I ω' := funext fun m => h m.1 (hIS m.2)
  rw [hx]
  by_cases hn' : n ∈ I
  · rw [artinLSeriesEq_2 _ _ hn', artinLSeriesEq_2 _ _ hn']
  · rw [artinLSeriesEq_3 _ _ hn', artinLSeriesEq_3 _ _ hn', h n hn]

end Twist

def padicIntDistinct (D : Finset MixedAlphabetIndex) (σ : MixedSampleSpace → (n : MixedAlphabetIndex) → Equiv.Perm (Fin (CoordinateAlphabet.size n)))
    (hD : ∀ ω n, n ∉ D → σ ω n = 1) (hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω') : Equiv.Perm MixedSampleSpace where
  toFun ω n := σ ω n (ω n)
  invFun ω n := (σ ω n).symm (ω n)
  left_inv ω := by
    have h : σ (fun n => σ ω n (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have h : σ (fun n => (σ ω n).symm (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.apply_symm_apply]

section CastCharZeroIntegerData

variable {D : Finset MixedAlphabetIndex} {σ : MixedSampleSpace → (n : MixedAlphabetIndex) → Equiv.Perm (Fin (CoordinateAlphabet.size n))}
  {hD : ∀ ω n, n ∉ D → σ ω n = 1} {hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω'}

theorem artinLSeriesEq_17 (ω : MixedSampleSpace) (n : MixedAlphabetIndex) : padicIntDistinct D σ hD hσ ω n = σ ω n (ω n) := rfl

theorem artinLSeriesEq_9 (ω : MixedSampleSpace) (n : MixedAlphabetIndex) : (padicIntDistinct D σ hD hσ).symm ω n = (σ ω n).symm (ω n) := rfl

theorem artinLSeriesEq_5 (ω : MixedSampleSpace) {n : MixedAlphabetIndex} (hn : n ∉ D) : padicIntDistinct D σ hD hσ ω n = ω n := by
  rw [artinLSeriesEq_17, hD ω n hn]
  rfl

theorem artinLSeriesEq_7 (ω : MixedSampleSpace) {n : MixedAlphabetIndex} (hn : n ∉ D) : (padicIntDistinct D σ hD hσ).symm ω n = ω n := by
  rw [artinLSeriesEq_9, hD ω n hn]
  rfl

theorem renamingInProof_7 {S : Finset MixedAlphabetIndex} (hDS : D ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → σ ω = σ ω') :
    Renaming (padicIntDistinct D σ hD hσ) S := by
  refine renamingInProof_6 (fun ω n hn => artinLSeriesEq_5 ω fun h => hn (hDS h)) fun ω ω' h n hn => ?_
  rw [artinLSeriesEq_17, artinLSeriesEq_17, hS ω ω' h, h n hn]

end CastCharZeroIntegerData

end ArtinLSeries.FamilyOperations.RenamingPermTheory
