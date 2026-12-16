module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentityEqW
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerDefPartTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topInProof_43 (w : PairMemDomUpperData L) (B : FamElimInrDepNilData) : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) 0 := by
  rw [(topInProof_6 w.toSubmoduleMaskElimMaskData B).sEqStep]; simp

theorem topFoldr (w : PairMemDomUpperData L) (B : FamElimInrDepNilData) (l : List w.W.M.F)
    (h : ∀ x ∈ l, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) x) :
    L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using topInProof_43 w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact topInProof_10 w.toSubmoduleMaskElimMaskData B (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem topSpan (w : PairMemDomUpperData L) (B : FamElimInrDepNilData) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (u i)) : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (boxSum s u) := by
  unfold boxSum
  exact topFoldr w B _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

theorem matrixEqZero_99 (w : PairMemDomUpperData L) (B : FamElimInrDepNilData) (l : List w.W.M.F)
    (h : ∀ x ∈ l, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) x) (h0 : ∀ x ∈ l, conePairing (B.existsCharZeroIsAlgClosed w.W) x = 0) :
    conePairing (B.existsCharZeroIsAlgClosed w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have ihInProof_2 := (topInProof_6 w.toSubmoduleMaskElimMaskData B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := topFoldr w B l fun x hx => h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [ihInProof_2.matrixIdentity_15 (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx => h x (by simp [hx])) (fun x hx => h0 x (by simp [hx])), add_zero]

theorem matrixEqZero_110 (w : PairMemDomUpperData L) (B : FamElimInrDepNilData) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (u i)) (h0 : ∀ i, conePairing (B.existsCharZeroIsAlgClosed w.W) (u i) = 0) :
    conePairing (B.existsCharZeroIsAlgClosed w.W) (boxSum s u) = 0 := by
  unfold boxSum
  refine matrixEqZero_99 w B _ (fun x hx => ?_) fun x hx => ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

theorem topInProof_26 {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.IntegralIdentityLogCondition N) (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (hL : IsUniformLocal (fun o α => Ls α o)) (α : κ) (B : FamElimInrDepNilData)
    (hB : B.Is (Ls α)) (hoff : B.LocSetoidCondition (fun o (β : {β // β ≠ α}) => Ls β o)) :
    L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (K.U.rationalPointEqOne N hN Ls) := by
  haveI := w.toSubmoduleMaskElimMaskData.toExt.isDense
  obtain ⟨hu, -⟩ := iffCardSubmoduleIndep.1 hL
  obtain ⟨Λ, hptImpl, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.rationalPointEqOne N hN Ls = boxSum Finset.univ fun γ => Λ.part γ (Ls γ) := (hptImpl Ls hL).symm
  rw [e]
  refine topSpan w B _ _ fun γ => ?_
  by_cases hγ : γ = α
  · subst hγ
    exact topInProof_7 w.toSubmoduleMaskElimMaskData B (LevelLift.subringInProof_29 hB (Λ.fix γ _ (hu γ)))
  · have hvImpl : B.LocSetoidCondition (Ls γ) := by
      refine ⟨hoff.1.comp (fun t => t ⟨γ, hγ⟩), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (topEqMatrix w.toSubmoduleMaskElimMaskData B (Λ.topInProof_2 γ _ (hu γ)) (IsFixedByStabilizer.existsMvPolynomialAeval (Λ.fix γ _ (hu γ)) hvImpl)).1

theorem topEqZero_4 {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.IntegralIdentityLogCondition N) (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (hL : IsUniformLocal (fun o α => Ls α o)) (B : FamElimInrDepNilData)
    (hoff : B.LocSetoidCondition (fun o α => Ls α o)) :
    L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (K.U.rationalPointEqOne N hN Ls) ∧ conePairing (B.existsCharZeroIsAlgClosed w.W) (K.U.rationalPointEqOne N hN Ls) = 0 := by
  haveI := w.toSubmoduleMaskElimMaskData.toExt.isDense
  obtain ⟨hu, -⟩ := iffCardSubmoduleIndep.1 hL
  obtain ⟨Λ, hptImpl, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.rationalPointEqOne N hN Ls = boxSum Finset.univ fun γ => Λ.part γ (Ls γ) := (hptImpl Ls hL).symm
  have hk : ∀ γ, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.part γ (Ls γ)) ∧ conePairing (B.existsCharZeroIsAlgClosed w.W) (Λ.part γ (Ls γ)) = 0 := by
    intro γ
    have hvImpl : B.LocSetoidCondition (Ls γ) := by
      refine ⟨hoff.1.comp (fun t => t γ), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := topEqMatrix w.toSubmoduleMaskElimMaskData B (Λ.topInProof_2 γ _ (hu γ)) (IsFixedByStabilizer.existsMvPolynomialAeval (Λ.fix γ _ (hu γ)) hvImpl)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨topSpan w B _ _ fun γ => (hk γ).1,
    matrixEqZero_110 w B _ _ (fun γ => (hk γ).1) fun γ => (hk γ).2⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerDefPartTheory
