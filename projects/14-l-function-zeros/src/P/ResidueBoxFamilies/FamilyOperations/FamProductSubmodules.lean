module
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

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def zMod_198 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 + ((p.2.val : ℕ) : ZMod n)

private theorem zMod_224 (n m : ℕ) [NeZero n] [NeZero m] : SubmoduleCondition_3 (zMod_198 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // zMod_198 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp [zMod_198]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [zMod_198] at h
        apply Subtype.ext
        apply Prod.ext
        · show c - ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def famZMod_24 (θ : ℝ≥0) (F : ∀ α, FamImpl w (ZMod (q α))) (α : σ) : FamImpl w (ZMod (q α) × ZMod (q' α)) :=
  toExtLeMatrix 2 Prod.fst Prod.snd
    (distDistBound θ Prod.snd (comapSubmodule (zMod_198 (q α) (q' α)) (zMod_224 (q α) (q' α)) (F α)))

private theorem famEqComapSubmodule (θ : ℝ≥0) (F : ∀ α, FamImpl w (ZMod (q α)))
    (V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : IsUniformLocal V) :
    (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' (FamImpl.productSubmodules F))).Y V =
      (comapSubmodule (equivArrowProdEquivProdArrow (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (FamilyOperations.uniqueApplySymmApply _)
        (FamImpl.productSubmodules (famZMod_24 θ F))).Y V := by
  have hW : IsUniformLocal fun o α => ((V o).1 α, (V o).2 α) := ExportDependsOnTheory.submoduleIndep hV equivArrowProdEquivProdArrow
  obtain ⟨hIsUnitEqBy, coeffReverse⟩ := iffCardSubmoduleIndep.1 hW
  have hX : IsUniformLocal fun o α => (V o).1 α := ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o => (V o).2) hV
  have hU : IsUniformLocal fun o α => (V o).2 α := ExportDependsOnTheory.submoduleHASubmodule (E := fun o => (V o).1) hV
  obtain ⟨hXLeExp, singleInProof_50⟩ := iffCardSubmoduleIndep.1 hX
  obtain ⟨hUuImpl, hIndepEqAlgebraicIndependent⟩ := iffCardSubmoduleIndep.1 hU
  have hS : ∀ α, IsUniformLocal fun o => zMod_198 (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    comapGt (zMod_224 (q α) (q' α)) _ (hIsUnitEqBy α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α))) ∈
      submoduleMatrix_14 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨IsFixedByStabilizer.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (zMod_198 (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hu : ∀ α, entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2 α) ∈
      submoduleMatrix_14 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨IsFixedByStabilizer.mono (submoduleMatrix_3 (hUuImpl α).1) (fun ω ω' h => congrArg Prod.snd h), valueEqZero_63 _ (hUuImpl α).1⟩
  have hx : ∀ α, entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1 α) ∈
      submoduleMatrix_14 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨IsFixedByStabilizer.mono (submoduleMatrix_3 (hXLeExp α).1) (fun ω ω' h => congrArg Prod.fst h), valueEqZero_63 _ (hXLeExp α).1⟩
  have hC := fun α => submoduleMatrix_19 w.A (fun o => ((V o).1 α, (V o).2 α))
  have hFUImpl : entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) =
      boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2 α) :=
    (spanIdentity_11 w.A hIndepEqAlgebraicIndependent fun α => (hUuImpl α).1).symm
  have hDerivIdentity : entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) =
      boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1 α) :=
    (spanIdentity_11 w.A singleInProof_50 fun α => (hXLeExp α).1).symm
  have hP : IsUniformLocal fun o => equivArrowProdEquivProdArrow (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)) (V o) := hW
  show aevalEqRange w.A.toGaussianGeometry 2 _ = (FamImpl.productSubmodules fun α => univCard 2 _).Y _
  rw [← univCardEqFam 2 _ _ hP]
  show aevalEqRange w.A.toGaussianGeometry 2 _ = aevalEqRange w.A.toGaussianGeometry 2 _
  congr 1
  show ((boxSum Finset.univ (fun α => (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α)))) ⊞₂
      θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)) ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) ⊞₂
      (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) = _
  rw [hFUImpl, hDerivIdentity, ResidueGeometry.spanIdentity_3, ResidueGeometry.spanIdentity_3, ResidueGeometry.spanIdentity_3,
    (distIdentity_18 w.A coeffReverse ha fun α => (hC α).smul θ _ (hu α)).2,
    (distIdentity_18 w.A coeffReverse (fun α => (hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α)))
      fun α => (hC α).smul 2 _ (hx α)).2,
    (distIdentity_18 w.A coeffReverse (fun α => (hC α).box _ ((hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α))) _
      ((hC α).smul 2 _ (hx α))) fun α => (hC α).smul 2 _ (hu α)).2]
  rfl

theorem famProductSubmodules_3 (θ : ℝ≥0) {F G : ∀ α, FamImpl w (ZMod (q α))} {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : MixedSampleSpace → ZMod (q α)) (X' : MixedSampleSpace → ZMod (q' α)), IsUniformLocal (fun o => (Z o, X' o)) →
      dist (projFixedByStabilizer Z (aevalEqRange w.A.toGaussianGeometry 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X' ⊞₂
          (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X'))) ((G α).Y Z) ≤ e α) :
    CondSuccCondition (famZMod_2 θ q' (FamImpl.productSubmodules F)) (FamImpl.productSubmodules G) (√(∑ α, e α ^ 2)) := by
  have hpushImpl : ∀ X : MixedSampleSpace → (∀ α, ZMod (q α)), IsUniformLocal X →
      (famZMod_2 θ q' (FamImpl.productSubmodules F)).Y X = (FamImpl.productSubmodules fun α => push (famZMod_24 (q' := q') θ F α)).Y X := by
    intro X hX
    rw [← pushEqFam (famZMod_24 (q' := q') θ F) X hX]
    show submoduleInProof_145 _ X = submoduleInProof_145 _ X
    unfold submoduleInProof_145
    split_ifs with hU
    · rw [famEqComapSubmodule θ F _ hU.choose_spec]
    · rfl
  have valuationAlgebraMap_5 : ∀ α, CondSuccCondition (push (famZMod_24 (q' := q') θ F α)) (G α) (e α) := by
    intro α Z hZImpl
    obtain ⟨X', hX', overIndep_2⟩ := isRatLeSqrt (ZMod (q' α)) hZImpl.1
    have setoidInProof_19 : IsUniformLocal (pairVariables Z X') := indepIff.2 ⟨hZImpl, hX', overIndep_2.symm⟩
    rw [pushIdentity _ Z X' setoidInProof_19]
    exact h α Z X' setoidInProof_19
  intro X hX
  rw [hpushImpl X hX]
  exact CondSuccCondition.productSubmodules valuationAlgebraMap_5 X hX

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
