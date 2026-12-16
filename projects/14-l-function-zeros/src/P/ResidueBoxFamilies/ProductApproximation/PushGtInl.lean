module

public import P.ResidueBoxFamilies.ProductApproximation.ZModNeZero
public import P.ResidueBoxFamilies.ProductApproximation.EquivOfBijective

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.CutOutInWeightImpl.IsAlgebraicCondition

variable {w : PairMemDomUpperData} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem pushGtInl (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (F₀ : ∀ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ univFilter_16 σ₁ σ₀}, FamImpl w (ZMod (elimInl_5 q q' k.1.1)))
    (F₁ : ∀ α, FamImpl w (ZMod (q α))) :
    CondSuccCondition (push (comapSubmodule (zModUnivFilter N q q') (submoduleCondition_20 N q q')
        ((FamImpl.box (FamImpl.productSubmodules F₀) (FamImpl.productSubmodules fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ univFilter_16 σ₁ σ₀} => F₁ k.1.1)).comapSubmodule
          (zModCarrier_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q')) (bijectiveGt_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q')))))
      (FamImpl.productSubmodules fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)) 0 := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := isRatLeSqrt (∀ k : σ₀ × Fin N, ZMod (q' k.1)) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hUX.symm⟩
  rw [pushIdentity _ X U evalInProof_31]
  set b : MixedSampleSpace → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (ArtinLSeries.isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') k) :=
    fun o => zModUnivFilter N q q' (pairVariables X U o)
  have hbUImpl : IsUniformLocal b := comapGt (submoduleCondition_20 N q q') _ evalInProof_31
  set Z₂ := fun o => (ArtinLSeries.zModCarrier_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (b o)).1
  set Z₃ := fun o => (ArtinLSeries.zModCarrier_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (b o)).2
  have hZImpl : IsUniformLocal (pairVariables Z₂ Z₃) := bijectiveGt_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') b hbUImpl
  obtain ⟨hIndepIff_53, hIndepIff_80, hI⟩ := indepIff.1 hZImpl
  have weierstrassCurve_31 : ∀ o (k : σ₁ × Fin N), Z₃ o (equivOfBijective_6 N k) = X o k := by
    intro o k
    exact zModEqA_3 (artinLSeriesEqInl N q q' k.1 k.2) (X o k)
  have hfunImpl : IsDeterminedBy X Z₃ := by
    intro ω ω' h
    funext k
    rw [← weierstrassCurve_31 ω k, ← weierstrassCurve_31 ω' k, h]
  have hY : ((FamImpl.box (FamImpl.productSubmodules F₀) (FamImpl.productSubmodules fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ univFilter_16 σ₁ σ₀} =>
      F₁ k.1.1))).Y (pairVariables Z₂ Z₃) = (FamImpl.productSubmodules F₀).Y Z₂ ⊞₂
        (FamImpl.productSubmodules fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ univFilter_16 σ₁ σ₀} => F₁ k.1.1).Y Z₃ := rfl
  change dist (projFixedByStabilizer X ((FamImpl.box (FamImpl.productSubmodules F₀) (FamImpl.productSubmodules fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ univFilter_16 σ₁ σ₀} =>
      F₁ k.1.1)).Y (pairVariables Z₂ Z₃))) _ ≤ 0
  rw [hY, projectionToBaseCongrMatrixEq hI hfunImpl (matrixCondition_4 w.A.prod ((FamImpl.productSubmodules F₀).mean Z₂ hIndepIff_53))
    ((FamImpl.productSubmodules F₀).fix Z₂ hIndepIff_53) ((FamImpl.productSubmodules _).fix Z₃ hIndepIff_80)]
  obtain ⟨hcoord, hindep⟩ := iffCardSubmoduleIndep.1 hIndepIff_80
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hindep (x := fun k => (F₁ k.1.1).Y fun o => Z₃ o k)
    fun k => ⟨matrixCondition_4 w.A.prod ((F₁ k.1.1).mean _ (hcoord k)), (F₁ k.1.1).fix _ (hcoord k)⟩
  have hreImpl : (FamImpl.productSubmodules fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ univFilter_16 σ₁ σ₀} => F₁ k.1.1).Y Z₃ =
      (FamImpl.productSubmodules fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X := by
    change boxSum Finset.univ _ = boxSum Finset.univ _
    rw [← Finset.map_univ_equiv (equivOfBijective_6 (σ₀ := σ₀) N),
      IndepIsDenseTheory.spanIdentity_7 spanInProof_19 (equivOfBijective_6 N).toEmbedding fun k _ => hmem _]
    refine spanIdentity fun k _ => ?_
    change (F₁ (Sum.inl k.1)).Y (fun o => Z₃ o (equivOfBijective_6 N k)) = _
    simp only [weierstrassCurve_31]
  have hfix : projFixedByStabilizer X ((FamImpl.productSubmodules fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X) =
      (FamImpl.productSubmodules fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X :=
    IsCompleteCAT0.projEqX ((submoduleMatrixIsClosed X).1.projIdentitySmul (submoduleMatrixIsClosed X).2) ((FamImpl.productSubmodules _).fix X hX)
  rw [hreImpl, hfix, dist_self]

end ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory
