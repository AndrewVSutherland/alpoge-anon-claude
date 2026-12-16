module
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.ProductApproximation.ZModNeZero
public import P.ResidueBoxFamilies.OrderReduction.LogPos
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem bijectiveGt_3 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => zMod_2 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [zMod_2] using this
  · funext i
    simp [zMod_2]

theorem cutOutInWeightGtSqrt {sc : UltrafilterTendstoAtTopRepData} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {N : ℕ}
    {q : σ₁ ⊕ σ₀ → ℕ} [∀ α, NeZero (q α)] {p : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}
    (y : FamImpl w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)))
    (h : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun k : (σ₁ ⊕ σ₀) × Fin N => p k.1) y lo U δ)
    {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)] (inrInProof_38 : ∀ j, (q (Sum.inr j) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (hLoLeLog_2 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U) (J₀ : ∀ j, w.AtTopMeasureCondition sc (Q₀ j) (p (Sum.inr j)))
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (hQ : ∀ k, (q (Sum.inl k.1) : ℝ) * sc.T ^ 10 ≤ Q k)
    (hQl : ∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) (J : ∀ k, w.AtTopMeasureCondition sc (Q k) (p (Sum.inl k.1))) :
    Le CutOutInWeightImpl.IsAlgebraicCondition.zMod_65 (FamImpl.productSubmodules fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) y
      (δ * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N))) := by
  let matrixInProof_56 : (σ₁ ⊕ σ₀) × Fin N → ℕ := fun k => Sum.elim (fun s => Q (s, k.2)) Q₀ k.1
  have hQf : ∀ k, NeZero (matrixInProof_56 k) := fun k => by
    rcases k with ⟨s | j, i⟩
    · exact (inferInstance : NeZero (Q (s, i)))
    · exact (inferInstance : NeZero (Q₀ j))
  let matrixMorGt : ∀ k, w.AtTopMeasureCondition sc (matrixInProof_56 k) (p k.1) := fun k =>
    Prod.rec (motive := fun k => w.AtTopMeasureCondition sc (matrixInProof_56 k) (p k.1))
      (fun s i => Sum.rec (motive := fun s => w.AtTopMeasureCondition sc (matrixInProof_56 (s, i)) (p s)) (fun s => J (s, i)) (fun j => J₀ j) s) k
  have hMatrixEqBy_52 : ∀ k, (q k.1 : ℝ) * sc.T ^ 10 ≤ matrixInProof_56 k := by
    rintro ⟨s | j, i⟩
    · exact hQ (s, i)
    · exact inrInProof_38 j
  have hLogEqBy_208 : ∀ k, lo ≤ Real.log (matrixInProof_56 k) ∧ Real.log (matrixInProof_56 k) ≤ U := by
    rintro ⟨s | j, i⟩
    · exact hQl (s, i)
    · exact hLoLeLog_2 j
  have hLe := h matrixInProof_56 hMatrixEqBy_52 hLogEqBy_208 matrixMorGt
  let d : (σ₁ × Fin N) ⊕ (σ₀ × Fin N) ≃ (σ₁ ⊕ σ₀) × Fin N := (Equiv.sumProdDistrib σ₁ σ₀ (Fin N)).symm
  let e := (ResidueFamilyEstimates.zModInl d.symm matrixInProof_56).symm
  have h3 := actGt_3 hLe e
  have hfst : ∀ (pr : (∀ a, ZMod (matrixInProof_56 (d (Sum.inl a)))) × (∀ b, ZMod (matrixInProof_56 (d (Sum.inr b)))))
      (ddImpl : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)),
      (e.symm (zMod_2 (e pr) ddImpl)).1 = CutOutInWeightImpl.IsAlgebraicCondition.zMod_65 (Q := Q) pr.1 ddImpl := by
    intro pr ddImpl
    funext a
    have h1 : e pr (d (Sum.inl a)) = pr.1 a :=
      congrArg (fun z => z.1 a) ((ResidueFamilyEstimates.zModInl d.symm matrixInProof_56).apply_symm_apply pr)
    show e pr (d (Sum.inl a)) + ((ddImpl (d (Sum.inl a))).val : ZMod (matrixInProof_56 (d (Sum.inl a)))) = _
    rw [h1]
    rfl
  have h4 := pushInProof (hMap_290 := fun (B : ∀ a, ZMod (Q a)) (ddImpl : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)) =>
      CutOutInWeightImpl.IsAlgebraicCondition.zMod_65 (Q := Q) B ddImpl)
    (fun ddImpl => bijectiveGt_3 (fun a : σ₁ × Fin N => ddImpl (Sum.inl a.1, a.2))) hfst h3
  have hn : FamilyOperations.CondSuccCondition (push (comapSubmodule e (FamilyOperations.uniqueApplySymmApply e) (FamImpl.productSubmodules fun k => (matrixMorGt k).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (FamImpl.productSubmodules fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) 0 := by
    intro X hX
    have hpushImpl : push (comapSubmodule e (FamilyOperations.uniqueApplySymmApply e) (FamImpl.productSubmodules fun k => (matrixMorGt k).toNeZeroSubmoduleZModDigitsData.toFamImpl)) =
        BoxShearEstimates.famZMod_12 d (FamImpl.productSubmodules fun k => (matrixMorGt k).toNeZeroSubmoduleZModDigitsData.toFamImpl) := by
      unfold BoxShearEstimates.famZMod_12
      congr 1
      exact BoxShearEstimates.comapSubmoduleIdentity_79 (BoxShearEstimates.surjectiveInlIdentity d).symm _ _ _
    rw [hpushImpl, BoxShearEstimates.famIdentity_2 d (fun k => (matrixMorGt k).toNeZeroSubmoduleZModDigitsData.toFamImpl) X hX]
    exact le_of_eq (dist_self _)
  have h6Impl := actInProof_3 h4 hn
  exact actInProof h6Impl (le_of_eq (by ring))

end ArtinLSeries.RampProfiles.NEqSqrtTheory
