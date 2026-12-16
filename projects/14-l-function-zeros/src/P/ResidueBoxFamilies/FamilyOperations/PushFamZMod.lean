module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def zMod_158 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem zMod_172 (n m : ℕ) [NeZero n] [NeZero m] : SubmoduleCondition_3 (zMod_158 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // zMod_158 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [zMod_158]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [zMod_158] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def famZMod_24 (lam c : ℝ≥0) (F : ∀ α, FamImpl w (ZMod (q α))) (G : ∀ α, FamImpl w (ZMod (q' α))) (α : σ) :
    FamImpl w (ZMod (q α) × ZMod (q' α)) :=
  distDistBound lam Prod.snd
    (add (comapSubmodule (zMod_158 (q α) (q' α)) (zMod_172 (q α) (q' α)) (F α))
      (comapSubmodule Prod.snd toFunInvFunMap (FamImpl.smul c (G α))))

private theorem famZModEqComapSubmodule (lam c : ℝ≥0) (F : ∀ α, FamImpl w (ZMod (q α))) (G : ∀ α, FamImpl w (ZMod (q' α)))
    (V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : IsUniformLocal V) :
    (famZMod_18 lam c (FamImpl.productSubmodules F) (FamImpl.productSubmodules G)).Y V =
      (comapSubmodule (equivArrowProdEquivProdArrow (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (FamilyOperations.uniqueApplySymmApply _)
        (FamImpl.productSubmodules (famZMod_24 lam c F G))).Y V := by
  have hW : IsUniformLocal fun o α => ((V o).1 α, (V o).2 α) := ExportDependsOnTheory.submoduleIndep hV equivArrowProdEquivProdArrow
  obtain ⟨hIsUnitEqBy, coeffReverse⟩ := iffCardSubmoduleIndep.1 hW
  have hU : IsUniformLocal fun o α => (V o).2 α := ExportDependsOnTheory.submoduleHASubmodule (E := fun o => (V o).1) hV
  obtain ⟨hUuImpl, hIndepEqAlgebraicIndependent⟩ := iffCardSubmoduleIndep.1 hU
  have hS : ∀ α, IsUniformLocal fun o => zMod_158 (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    comapGt (zMod_172 (q α) (q' α)) _ (hIsUnitEqBy α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α))) ∈
      submoduleMatrix_14 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨IsFixedByStabilizer.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (zMod_158 (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hg : ∀ α, (G α).Y (fun o => (V o).2 α) ∈ submoduleMatrix_14 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨IsFixedByStabilizer.mono ((G α).fix _ (hUuImpl α)) (fun ω ω' h => congrArg Prod.snd h), (G α).mean _ (hUuImpl α)⟩
  have hu : ∀ α, entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2 α) ∈
      submoduleMatrix_14 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨IsFixedByStabilizer.mono (submoduleMatrix_3 (hUuImpl α).1) (fun ω ω' h => congrArg Prod.snd h), valueEqZero_63 _ (hUuImpl α).1⟩
  have hC := fun α => submoduleMatrix_19 w.A (fun o => ((V o).1 α, (V o).2 α))
  have hFUImpl : entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) =
      boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2 α) :=
    (spanIdentity_11 w.A hIndepEqAlgebraicIndependent fun α => (hUuImpl α).1).symm
  show ((boxSum Finset.univ (fun α => (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α)))) ⊞₂
      c • boxSum Finset.univ (fun α => (G α).Y (fun o => (V o).2 α))) ⊞₂
      lam • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)) = _
  rw [hFUImpl, ResidueGeometry.spanIdentity_3, ResidueGeometry.spanIdentity_3,
    (distIdentity_18 w.A coeffReverse ha fun α => (hC α).smul c _ (hg α)).2,
    (distIdentity_18 w.A coeffReverse (fun α => (hC α).box _ (ha α) _ ((hC α).smul c _ (hg α)))
      fun α => (hC α).smul lam _ (hu α)).2]
  rfl

theorem pushFamZMod (lam c : ℝ≥0) {F H : ∀ α, FamImpl w (ZMod (q α))} {G : ∀ α, FamImpl w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : MixedSampleSpace → ZMod (q α)) (X' : MixedSampleSpace → ZMod (q' α)), IsUniformLocal (fun o => (Z o, X' o)) →
      dist (projFixedByStabilizer Z (((F α).Y (fun o => Z o - ((X' o).val : ZMod (q α))) ⊞₂ c • (G α).Y X') ⊞₂
        lam • entropyFiltration w.A.toGaussianGeometry X')) ((H α).Y Z) ≤ e α) :
    CondSuccCondition (push (famZMod_18 lam c (FamImpl.productSubmodules F) (FamImpl.productSubmodules G))) (FamImpl.productSubmodules H) (√(∑ α, e α ^ 2)) := by
  have hpushImpl : ∀ X : MixedSampleSpace → (∀ α, ZMod (q α)), IsUniformLocal X →
      (push (famZMod_18 lam c (FamImpl.productSubmodules F) (FamImpl.productSubmodules G))).Y X =
        (FamImpl.productSubmodules fun α => push (famZMod_24 lam c F G α)).Y X := by
    intro X hX
    rw [← pushEqFam (famZMod_24 lam c F G) X hX]
    show submoduleInProof_145 _ X = submoduleInProof_145 _ X
    unfold submoduleInProof_145
    split_ifs with hU
    · rw [famZModEqComapSubmodule lam c F G _ hU.choose_spec]
    · rfl
  have valuationAlgebraMap_5 : ∀ α, CondSuccCondition (push (famZMod_24 lam c F G α)) (H α) (e α) := by
    intro α Z hZImpl
    obtain ⟨X', hX', overIndep_2⟩ := isRatLeSqrt (ZMod (q' α)) hZImpl.1
    have setoidInProof_19 : IsUniformLocal (pairVariables Z X') := indepIff.2 ⟨hZImpl, hX', overIndep_2.symm⟩
    rw [pushIdentity _ Z X' setoidInProof_19]
    exact h α Z X' setoidInProof_19
  intro X hX
  rw [hpushImpl X hX]
  exact CondSuccCondition.productSubmodules valuationAlgebraMap_5 X hX

end ArtinLSeries.CoefficientNets.TilesHXTheory
