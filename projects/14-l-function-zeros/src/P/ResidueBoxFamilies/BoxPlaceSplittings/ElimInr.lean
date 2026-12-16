module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.ResidueBoxFamilies.BoxPlaceSplittings.BoxCastId
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.ResidueConePoints.CoordinateUpdates.UpdateHconv
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory.FIdHframeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory ArtinLSeries.BlocksBoxTheory

theorem distBound_304 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {ι : Type} (s : Finset ι) (u u' : ι → w.A.M.F) :
    dist (boxSum s u) (boxSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem spanIdentity_149 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 : Type} [Fintype Pl] [Fintype rInProof_4] {K : Set w.A.M.F}
    (hK : SmulBoxMatrixInfixlData K) (x : Pl → w.A.M.F) (y : rInProof_4 → w.A.M.F) (hx : ∀ π, x π ∈ K) (hy : ∀ i, y i ∈ K) :
    boxSum Finset.univ (Sum.elim x y) = boxSum Finset.univ x ⊞₂ boxSum Finset.univ y := by
  have hxK : boxSum Finset.univ x ∈ K := ZeroFreeHalfPlane.spanMemK hK _ fun π _ => hx π
  have hIsIntegralIdentity : boxSum Finset.univ y ∈ K := ZeroFreeHalfPlane.spanMemK hK _ fun i _ => hy i
  have h2 := spanIdentity_23 ![boxSum Finset.univ x, boxSum Finset.univ y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2
  rw [← h2]
  refine hK.spanIdentity_28 (fun β _ => ?_) (fun k _ => ?_) fun z hz => ?_
  · rcases β with π | i
    · exact hx π
    · exact hy i
  · fin_cases k
    · exact hxK
    · exact hIsIntegralIdentity
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [IndepIsDenseTheory.matrixIdentity_40 hK hz fun π _ => hx π, IndepIsDenseTheory.matrixIdentity_40 hK hz fun i _ => hy i]

def elimInr_71 {σ Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) : Pl ⊕ rInProof_4 → σ :=
  Sum.elim (fun π => e.up π) (fun i => e (Sum.inr i))

theorem boxFamBox {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)]
    (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (J' : ∀ α, FamImpl w (ZMod (e.matrixInProof_10 a Q α))) (famZMod_32 : ∀ π, FamImpl w (ZMod (Q (e.lo π))))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (h : ∀ X : MixedSampleSpace → Box (e.matrixInProof_10 a Q), IsUniformLocal X → ∀ π,
      dist (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (famZMod_32 π).Y (fun o => zMod_48 e a π (X o))) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π)))
        (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (J' (e.lo π)).Y (fun o => X o (e.lo π))) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (fun o => X o (e.up π))) ≤ e₁) :
    CondSuccCondition (distDistBound 1 e.boxInProof_4 (famBox_6 e fixInProof_2 J' famZMod_32)) (distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules J')) (Fintype.card Pl * e₁) := by
  classical
  intro X hX
  have hU := (iffCardSubmoduleIndep (E := fun α o => X o α)).mp hX
  have hXc : ∀ α, IsUniformLocal fun o => X o α := hU.1
  have hG : IsUniformLocal fun o => mulMembership e (e.matrixInProof_10 a Q) (X o) := ExportDependsOnTheory.submoduleIndep hX (boxInProof_13 e (e.matrixInProof_10 a Q))
  have hB := (iffCardSubmoduleIndep (E := fun β o => mulMembership e (e.matrixInProof_10 a Q) (X o) β)).mp hG
  set Z : ∀ β, MixedSampleSpace → FamElimInrDepNilData e (e.matrixInProof_10 a Q) β := fun β o => mulMembership e (e.matrixInProof_10 a Q) (X o) β with spaceInProof_38
  have submoduleSize_26 : MutuallyIndependent Z := hB.2
  have hSubmoduleMatrixEqFix_5 : ∀ π, IsDeterminedBy (fun o => X o (e.up π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 0))
  have hInlIdentity_51 : ∀ π, IsDeterminedBy (fun o => X o (e.lo π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 1))
  have hZModIdentity_65 : ∀ π, IsDeterminedBy (fun o => zMod_48 e a π (X o)) (Z (.inl π)) := fun π ω ω' hω => by
    have h1 : X ω (e.up π) = X ω' (e.up π) := hSubmoduleMatrixEqFix_5 π ω ω' hω
    have h2 : X ω (e.lo π) = X ω' (e.lo π) := hInlIdentity_51 π ω ω' hω
    simp only [zMod_48, InjectiveElimCondition.boxInProof_2, h1, h2]
  have fId : ∀ i, IsDeterminedBy (fun o => X o (e (Sum.inr i))) (Z (.inr i)) := fun i ω ω' hω => hω
  set u : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α with hudef
  set fromBlocksIdentity : Pl → w.A.M.F := fun π => (famZMod_32 π).Y fun o => zMod_48 e a π (X o) with zMod_294
  have hSubmoduleMatrixEqFix_2 : ∀ α, IsFixedByStabilizer (fun o => X o α) (u α) := fun α => (J' α).fix _ (hXc α)
  have hum : ∀ α, (u α).firstMoment = 0 := fun α => (J' α).mean _ (hXc α)
  have hZModIdentity_27 : ∀ π, IsUniformLocal fun o => zMod_48 e a π (X o) := fun π =>
    comapGt (zMod_44 e fixInProof_2 π) X hX
  have hSubmoduleMatrixEqFix_3 : ∀ π, IsFixedByStabilizer (fun o => zMod_48 e a π (X o)) (fromBlocksIdentity π) := fun π => (famZMod_32 π).fix _ (hZModIdentity_27 π)
  set fr : Pl ⊕ rInProof_4 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ fromBlocksIdentity π) (fun i => u (e (Sum.inr i)))
    with fIdInProof_2
  set pr : Pl ⊕ rInProof_4 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ u (e.lo π)) (fun i => u (e (Sum.inr i)))
    with fIdInProof
  have hfr : ∀ β, (fr β).firstMoment = 0 ∧ IsFixedByStabilizer (Z β) (fr β) := by
    rintro (π | i)
    · exact ⟨(add (comapSubmodule (proj (e.up π)) (projInProof_2 _) (J' (e.up π)))
          (comapSubmodule (zMod_48 e a π) (zMod_44 e fixInProof_2 π) (famZMod_32 π))).mean X hX,
        (submoduleMatrixIsClosed _).1.box _ ((hSubmoduleMatrixEqFix_2 _).mono (hSubmoduleMatrixEqFix_5 π)) _ ((hSubmoduleMatrixEqFix_3 π).mono (hZModIdentity_65 π))⟩
    · exact ⟨hum _, (hSubmoduleMatrixEqFix_2 _).mono (fId i)⟩
  have hpr : ∀ β, (pr β).firstMoment = 0 ∧ IsFixedByStabilizer (Z β) (pr β) := by
    rintro (π | i)
    · exact ⟨(add (comapSubmodule (proj (e.up π)) (projInProof_2 _) (J' (e.up π)))
          (comapSubmodule (proj (e.lo π)) (projInProof_2 _) (J' (e.lo π)))).mean X hX,
        (submoduleMatrixIsClosed _).1.box _ ((hSubmoduleMatrixEqFix_2 _).mono (hSubmoduleMatrixEqFix_5 π)) _ ((hSubmoduleMatrixEqFix_2 _).mono (hInlIdentity_51 π))⟩
    · exact ⟨hum _, (hSubmoduleMatrixEqFix_2 _).mono (fId i)⟩
  have hBoxConditionEqBy : ∀ π, ¬ e.BoxCondition_3 (e.up π) := by
    rintro π ⟨π', hπ'⟩
    simp [InjectiveElimCondition.lo, InjectiveElimCondition.up] at hπ'
  have hInrEqBy_8 : ∀ i, ¬ e.BoxCondition_3 (e (Sum.inr i)) := by
    rintro i ⟨π', hπ'⟩
    simp [InjectiveElimCondition.lo] at hπ'
  have hIcoMembership_2 : ∀ π, e.BoxCondition_3 (e.lo π) := fun π => ⟨π, rfl⟩
  set V : ∀ β, MixedSampleSpace → ZMod (e.matrixInProof_10 a Q (elimInr_71 e β)) := fun β o => X o (elimInr_71 e β) with hVdef
  have locInProof_65 : ∀ β, Loc (V β) := fun β => hU.2.1 (elimInr_71 e β)
  have hVfImpl : ∀ β, IsDeterminedBy (V β) (Z β) := by
    rintro (π | i)
    · exact hSubmoduleMatrixEqFix_5 π
    · exact fId i
  have ratFunc_84 : MutuallyIndependent V := LocSubmoduleCondition.locLoc submoduleSize_26 hVfImpl
  set TopIsAlgebraicCondition : Pl ⊕ rInProof_4 → w.A.M.F := fun β => entropyFiltration w.A.toGaussianGeometry (V β) with fIdInProof_3
  have hFMemDep : ∀ β, (TopIsAlgebraicCondition β).firstMoment = 0 ∧ IsFixedByStabilizer (Z β) (TopIsAlgebraicCondition β) := fun β =>
    ⟨valueEqZero_44 w.A.toGaussianGeometry (locInProof_65 β), (submoduleMatrix_3 (locInProof_65 β)).mono (hVfImpl β)⟩
  have hF1Impl : entropyFiltration w.A.toGaussianGeometry (fun o => e.boxInProof_4 (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o β => V β o) := by
    refine MeasurableIndicatorConstIffMemMapTheory.updateEq (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
    · funext α
      obtain ⟨x, rfl⟩ := e.surjective α
      rcases x with ⟨π, k⟩ | i
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        · show e.boxInProof_4 (X ω) (e.up π) = e.boxInProof_4 (X ω') (e.up π)
          simp only [InjectiveElimCondition.boxInProof_4, if_neg (hBoxConditionEqBy π)]
          exact congrFun hω (Sum.inl π)
        · show e.boxInProof_4 (X ω) (e.lo π) = e.boxInProof_4 (X ω') (e.lo π)
          simp only [InjectiveElimCondition.boxInProof_4, if_pos (hIcoMembership_2 π)]
      · show e.boxInProof_4 (X ω) (e (Sum.inr i)) = e.boxInProof_4 (X ω') (e (Sum.inr i))
        simp only [InjectiveElimCondition.boxInProof_4, if_neg (hInrEqBy_8 i)]
        exact congrFun hω (Sum.inr i)
    · funext β
      rcases β with π | i
      · show X ω (e.up π) = X ω' (e.up π)
        have h1 := congrFun hω (e.up π)
        simp only [InjectiveElimCondition.boxInProof_4, if_neg (hBoxConditionEqBy π)] at h1
        exact h1
      · show X ω (e (Sum.inr i)) = X ω' (e (Sum.inr i))
        have h1 := congrFun hω (e (Sum.inr i))
        simp only [InjectiveElimCondition.boxInProof_4, if_neg (hInrEqBy_8 i)] at h1
        exact h1
  have hMap_2 : entropyFiltration w.A.toGaussianGeometry (fun o β => V β o) = boxSum Finset.univ TopIsAlgebraicCondition := (spanIdentity_11 w.A ratFunc_84 locInProof_65).symm
  have hframe : (famBox_6 e fixInProof_2 J' famZMod_32).Y X = boxSum Finset.univ fr := by
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership submoduleSize_26 (x := fr) fun β => ⟨matrixCondition_2 (hfr β).1, (hfr β).2⟩
    rw [fIdInProof_2, spanIdentity_149 hK (fun π => u (e.up π) ⊞₂ fromBlocksIdentity π) (fun i => u (e (Sum.inr i)))
      (fun π => hmem (.inl π)) (fun i => hmem (.inr i))]
    show (sumLeMul_3 _).Y X ⊞₂ (sumLeMul_3 _).Y X = _
    rw [spanIdentity_88, spanIdentity_88]
    rfl
  have hprodImpl : (FamImpl.productSubmodules J').Y X = boxSum Finset.univ pr := by
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hU.2 (x := u) fun α => ⟨matrixCondition_2 (hum α), hSubmoduleMatrixEqFix_2 α⟩
    show boxSum Finset.univ u = _
    refine hK.spanIdentity_28 (fun α _ => hmem α) ?_ fun z hz => ?_
    · rintro (π | i) _
      · show u (e.up π) ⊞₂ u (e.lo π) ∈ K
        exact hK.box _ (hmem _) _ (hmem _)
      · exact hmem _
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => ?_) (Finset.sum_congr rfl fun i _ => rfl)
      rw [Fin.sum_univ_two]
      exact (hK.add _ (hmem _) _ (hmem _) _ hz).symm
  have r1 := (zMod_8 submoduleSize_26 hfr hFMemDep).1
  have r2 := (zMod_8 submoduleSize_26 hpr hFMemDep).1
  show dist ((famBox_6 e fixInProof_2 J' famZMod_32).Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => e.boxInProof_4 (X o)))
      ((FamImpl.productSubmodules J').Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => e.boxInProof_4 (X o))) ≤ _
  rw [one_smul, hF1Impl, hMap_2, hframe, hprodImpl, r1, r2]
  refine (distBound_304 _ _ _).trans ?_
  rw [Fintype.sum_sum_type]
  calc _ ≤ ∑ hMap_292 : Pl, e₁ + ∑ _i : rInProof_4, (0 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun π _ => h X hX π)
          (Finset.sum_le_sum fun i _ => (dist_self _).le)
    _ = Fintype.card Pl * e₁ := by simp [Finset.sum_const, Finset.card_univ]

end ArtinLSeries.BoxShearEstimates.BoxStTheory.FIdHframeTheory
