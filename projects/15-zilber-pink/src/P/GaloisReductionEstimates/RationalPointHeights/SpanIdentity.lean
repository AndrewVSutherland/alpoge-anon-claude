module
public import P.GaloisReductionEstimates.RationalPointHeights.ToNNRealIdeal
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.IdealQuotient
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ToAlgEquivApplyToLinearEquivApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

theorem setoidExtIffGt {K : Type} [Field K] (W : GaussianGeometry K) {A Γ Γ' Δ : Type} (f : A → Γ) (g : A → Δ)
    (hfg : Setoid.ker f = Setoid.ker g) (φ : Γ → Γ') (hφ : Function.Injective φ) (Y : MixedSampleSpace → A) :
    entropyFiltration W (fun o => φ (f (Y o))) = entropyFiltration W (fun o => g (Y o)) := by
  have hk : ∀ x y : A, f x = f y ↔ g x = g y := fun x y => Setoid.ext_iff.mp hfg x y
  apply leAntisymmSetoidBoundEq
  · intro o o' h
    exact congrArg φ ((hk (Y o) (Y o')).mpr h)
  · intro o o' h
    exact (hk (Y o) (Y o')).mp (hφ h)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) {X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership}

open Classical in
theorem spanIdentity_81 (hX : IsUniformLocal fun o i => X i o) {p : valuationSubringInProof L} (hp : p ∈ D.Ps ∪ D.P₂) :
    boxSum Finset.univ (fun i : κ × Fin D.N => (D.toNNRealInProof i.1 p).toNNReal • entropyFiltration w.W (fun o =>
      (Ideal.Quotient.mk (D.idealInProof_5 p) (w.submoduleInProof_5 D.σ (X i) o), elimInProof_10 (D.Ω i.1) (X i o), ()))) = D.submoduleToNNReal X p := by
  classical
  have hm0 : w.m0 ≠ 0 := w.algebraMapInProof_5.hM0Pos.ne'
  haveI : NeZero w.m0 := ⟨hm0⟩
  have hqA : ∀ α, adjoinMembership α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.hAdjoinMembershipEqProd α]; simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀, mul_assoc]
  have hMulNeNeZero : ∀ α, w.m0 * D.M α * D.v₁ ≠ 0 := fun α => by rw [← hqA α]; exact NeZero.ne _
  have hNeZeroIdentity : ∀ i : κ × Fin D.N, NeZero (D.M i.1) ∧ NeZero D.v₁ ∧ NeZero (D.v' i.1) := fun i => by
    have h := hMulNeNeZero i.1
    refine ⟨⟨fun h' => h (by rw [h', mul_zero, zero_mul])⟩, ⟨fun h' => h (by rw [h', mul_zero])⟩,
      ⟨fun h' => NeZero.ne powIdentityMembership (by rw [D.hAdjoinMembershipIdentity i.1, h', mul_zero])⟩⟩
  have hσ' : ∀ j, w.linearIndependentMemSubmodule D.σ j = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv (w.linearIndependentMemSubmodule 1 j) := fun j => by
    simp only [Ext.linearIndependentMemSubmodule, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, MulSemiringAction.toAlgEquiv_apply,
      one_smul]
    rfl
  by_cases hPs : p ∈ D.Ps
  · have hspImpl := D.hAlgebraMapStrictBound p hPs
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h
      rw [CharP.cast_eq_zero_iff (AlgebraicClosureZMod p.1.P) (p.1.P : ℕ)] at h
      have hle : ((p.1.P : ℕ) : ℝ) ≤ (w.m0 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
      linarith [w.algebraMapInProof_5.hAlgebraMapBound_2, hspImpl.2.1]
    have e1 : ∀ i : κ × Fin D.N, entropyFiltration w.W (fun o =>
        (Ideal.Quotient.mk (D.idealInProof_5 p) (w.submoduleInProof_5 D.σ (X i) o), elimInProof_10 (D.Ω i.1) (X i o), ())) =
          entropyFiltration w.W (D.submoduleInProof_162 X p i) := by
      intro i
      haveI := (hNeZeroIdentity i).1; haveI := (hNeZeroIdentity i).2.1; haveI := (hNeZeroIdentity i).2.2
      exact setoidExtIffGt w.W (idealQuotient_5 (w.linearIndependentMemSubmodule D.σ) (D.idealInProof_5 p) w.m0 (D.M i.1) (q := powIdentityMembership))
        (fun x : expIdentity w.D powIdentityMembership => (p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_13 w.m0 (D.M i.1) x)),
          zModExpIdentity w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (setoidIdentity_20 (adjoinMembership := adjoinMembership i.1) (hqA i.1) (D.hAdjoinMembershipIdentity i.1) (w.linearIndependentMemSubmodule 1) (w.linearIndependentMemSubmodule D.σ) _ hσ' p.1.ι hι
          (fun a => hspImpl.1 a) (by simp only [AdjoinMembershipNeZeroScData.idealInProof_5, if_pos hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    unfold AdjoinMembershipNeZeroScData.submoduleToNNReal
    rw [if_pos hPs]
    simp only [normLeBoundedContinuousFunction]
    congr 1
    funext i
    rw [e1 i]
    simp only [AdjoinMembershipNeZeroScData.toNNRealInProof, if_pos hPs]
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.mp hp).resolve_left hPs
    have e2 : ∀ i : κ × Fin D.N, entropyFiltration w.W (fun o =>
        (Ideal.Quotient.mk (D.idealInProof_5 p) (w.submoduleInProof_5 D.σ (X i) o), elimInProof_10 (D.Ω i.1) (X i o), ())) =
          entropyFiltration w.W (D.expIdentity_18 X i) := by
      intro i
      haveI := (hNeZeroIdentity i).1; haveI := (hNeZeroIdentity i).2.1; haveI := (hNeZeroIdentity i).2.2
      exact setoidExtIffGt w.W (idealQuotient_5 (w.linearIndependentMemSubmodule D.σ) (D.idealInProof_5 p) w.m0 (D.M i.1) (q := powIdentityMembership))
        (fun x : expIdentity w.D powIdentityMembership => (expIdentity_2 (w.linearIndependentMemSubmodule 1) D.N₀ (lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_13 w.m0 (D.M i.1) x)),
          zModExpIdentity w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (setoidIdentity_19 (adjoinMembership := adjoinMembership i.1) (hqA i.1) (D.hAdjoinMembershipIdentity i.1) (w.linearIndependentMemSubmodule 1) (w.linearIndependentMemSubmodule D.σ) _ hσ'
          (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [AdjoinMembershipNeZeroScData.idealInProof_5, if_neg hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    have hU := iffCardSubmoduleIndep.mp hX
    have overIndep_2 : MutuallyIndependent (D.expIdentity_18 X) := locLocGt hU.2 (fun i (x : expIdentity w.D powIdentityMembership) =>
      (expIdentity_2 (w.linearIndependentMemSubmodule 1) D.N₀ (lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_13 w.m0 (D.M i.1) x)), zModExpIdentity w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
    have hLoc : ∀ i, Loc (D.expIdentity_18 X i) := overIndep_2.1
    unfold AdjoinMembershipNeZeroScData.submoduleToNNReal
    rw [if_neg hPs, AdjoinMembershipNeZeroScData.IsAlgebraicCoeffCondition, ← yIdentity w.W overIndep_2 hLoc, ← spanIdentitySmulApplyEq]
    simp only [normLeBoundedContinuousFunction]
    congr 1
    funext i
    rw [e2 i]
    simp only [AdjoinMembershipNeZeroScData.toNNRealInProof, if_neg hPs, if_pos hP2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ToAlgEquivApplyToLinearEquivApplyTheory
