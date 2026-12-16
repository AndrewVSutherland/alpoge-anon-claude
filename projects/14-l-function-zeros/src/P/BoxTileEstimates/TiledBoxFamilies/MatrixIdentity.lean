module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZModFinrankIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DisjointBiUnionLeftHkkTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

private theorem univFilter_67 {σ κ : Type} [Fintype σ] [Fintype κ] {Γ : σ → Type} {Y : ∀ α, MixedSampleSpace → Γ α}
    (hY : MutuallyIndependent Y) (b : σ → κ) {Δ : κ → Type} (X : ∀ k, MixedSampleSpace → Δ k) (hL : ∀ k, Loc (X k))
    (hX : ∀ k ω ω', (∀ α, b α = k → Y α ω = Y α ω') → X k ω = X k ω') : MutuallyIndependent X := by
  classical
  obtain ⟨g, I, hd, hI⟩ := hY.pairwiseGtDisjoint
  let I' : κ → Finset MixedAlphabetIndex := fun k => (Finset.univ.filter fun α => b α = k).biUnion I
  have h1 : MutuallyIndependent fun k => moveVar g (X k) := by
    refine keyInductionOn (I := I') (fun k => ?_) ?_
    · intro ω ω' hω
      apply hX k
      intro α hα
      apply hI α
      intro n hn
      apply hω
      simp only [I', Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      exact ⟨α, hα, hn⟩
    · intro k k' hkk'
      simp only [I']
      rw [Finset.disjoint_biUnion_left]
      intro α hα
      rw [Finset.disjoint_biUnion_right]
      intro α' hα'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα hα'
      exact hd (fun h => hkk' (by rw [← hα, ← hα', h]))
  refine ⟨hL, fun c => ?_⟩
  have key := h1.2 c
  have logHeightLeFinrank : Loc fun ω => ∀ k, X k ω = c k := (Loc.productSubmodules hL).comp (fun y : ∀ k, Δ k => ∀ k, y k = c k)
  rw [show (fun ω => ∀ k, moveVar g (X k) ω = c k) = moveVar g (fun ω => ∀ k, X k ω = c k) from rfl,
    locIdentity_2 g logHeightLeFinrank] at key
  rw [key]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (fun ω => moveVar g (X k) ω = c k) = moveVar g (fun ω => X k ω = c k) from rfl]
  exact locIdentity_2 g (show Loc fun ω => X k ω = c k from (hL k).comp (fun y => y = c k))

theorem matrixIdentity_591 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ]
    [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ) (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (hBZ : IsUniformLocal (pairVariables B' Z)) :
    conePairing ((famBox e J u).Y (fun o => zMod_2 (B' o) (Z o))) (entropyFiltration w.A.toGaussianGeometry B') =
      ∑ π, conePairing ((famBox BoxDepthTheory.emptyInProof (fun i => J (BoxDepthTheory.inlInProof_15 e π i)) u).Y
          (fun o => zMod_2 (fun i => B' o (BoxDepthTheory.inlInProof_15 e π i)) (fun i => Z o (BoxDepthTheory.inlInProof_15 e π i))))
          (entropyFiltration w.A.toGaussianGeometry fun o i => B' o (BoxDepthTheory.inlInProof_15 e π i)) +
        ∑ i : rInProof_4, conePairing ((J (e (Sum.inr i))).Y (fun o => zMod_2 (B' o) (Z o) (e (Sum.inr i))))
          (entropyFiltration w.A.toGaussianGeometry fun o => B' o (e (Sum.inr i))) := by
  classical
  set V : MixedSampleSpace → Box Q := fun o => zMod_2 (B' o) (Z o) with hVdef
  have hV : IsUniformLocal V := FamilyOperations.comapGt (boxGtZMod (Q := Q) (N := N)) _ hBZ
  have hS : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (V o) := FamilyOperations.comapGt (e.submoduleCondition_3 u) _ hV
  set elimInProof_4 : ∀ α, MixedSampleSpace → ZMod (Q α) := fun α o => e.mvPolynomialDvdAeval u (V o) α with hXs
  have hValuationIdentityEqInr_3 := iffCardSubmoduleIndep.1 (show IsUniformLocal fun ω α => elimInProof_4 α ω from hS)
  set x : σ → w.A.M.F := fun α => (J α).Y (elimInProof_4 α) with hxdef
  have hxNImpl : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (elimInProof_4 α) (x α) := fun α =>
    ⟨matrixCondition_2 ((J α).mean _ (hValuationIdentityEqInr_3.1 α)), (J α).fix _ (hValuationIdentityEqInr_3.1 α)⟩
  obtain ⟨𝒦, spanInProof_19, hBox_38, -⟩ := matrixConditionMembership hValuationIdentityEqInr_3.2 hxNImpl
  have submoduleZMod_124 : (famBox e J u).Y V = boxSum Finset.univ x := rfl
  let detEqFromCols : Pl ⊕ rInProof_4 → w.A.M.F := fun k =>
    Sum.elim (fun π => boxSum Finset.univ fun i : Fin 2 => x (BoxDepthTheory.inlInProof_15 e π i)) (fun i => x (e (Sum.inr i))) k
  have hByIdentity_476 : ∀ k, detEqFromCols k ∈ 𝒦 := by
    intro k
    cases k with
    | inl π => exact spanInProof_19.spanMembership fun i _ => hBox_38 _
    | inr i => exact hBox_38 _
  have hreg : boxSum Finset.univ x = boxSum Finset.univ detEqFromCols := by
    refine spanInProof_19.spanIdentity_28 (fun α _ => hBox_38 α) (fun k _ => hByIdentity_476 k) fun z hz => ?_
    rw [Fintype.sum_sum_type]
    simp only [detEqFromCols, Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [spanInProof_19.matrixBound_2 hz fun i _ => hBox_38 _]
    rfl
  let elimZMod_3 : Pl ⊕ rInProof_4 → Type := Sum.elim (fun π => (∀ i : Fin 2, ZMod (Q (BoxDepthTheory.inlInProof_15 e π i))) ×
      (∀ i : Fin 2, ZMod (N (BoxDepthTheory.inlInProof_15 e π i)))) (fun i => ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))))
  let submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → elimZMod_3 k := fun k => match k with
    | .inl π => fun o => ((fun i => B' o (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z o (BoxDepthTheory.inlInProof_15 e π i)))
    | .inr i => fun o => (B' o (e (Sum.inr i)), Z o (e (Sum.inr i)))
  let finiteSet_4 : Pl ⊕ rInProof_4 → Type := Sum.elim (fun π => ∀ i : Fin 2, ZMod (Q (BoxDepthTheory.inlInProof_15 e π i)))
      (fun i => ZMod (Q (e (Sum.inr i))))
  let evalFinrankIdentity : ∀ k, MixedSampleSpace → finiteSet_4 k := fun k => match k with
    | .inl π => fun o i => B' o (BoxDepthTheory.inlInProof_15 e π i)
    | .inr i => fun o => B' o (e (Sum.inr i))
  have hByIdentity_851 : IsUniformLocal fun ω α => (B' ω α, Z ω α) := by
    let f : Box Q × Box N ≃ ∀ α, ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p α => (p.1 α, p.2 α), invFun := fun t => (fun α => (t α).1, fun α => (t α).2),
        left_inv := fun p => rfl, right_inv := fun t => rfl }
    exact submoduleIndep hBZ f
  have hY := (iffCardSubmoduleIndep.1 hByIdentity_851).2
  have hLoc : Loc (pairVariables B' Z) := hBZ.1
  have hByIdentity_777 : ∀ k, IsDeterminedBy (submoduleExpIdentity_31 k) (pairVariables B' Z) := by
    intro k ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    cases k with
    | inl π =>
      show ((fun i => B' ω (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω (BoxDepthTheory.inlInProof_15 e π i))) =
        ((fun i => B' ω' (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω' (BoxDepthTheory.inlInProof_15 e π i)))
      rw [h.1, h.2]
    | inr i =>
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [h.1, h.2]
  have hLocIdentity_75 : ∀ k, Loc (submoduleExpIdentity_31 k) := fun k => hLoc.rootSharpMordellConjecture (hByIdentity_777 k)
  have hBoundedDegreeIdentity : MutuallyIndependent submoduleExpIdentity_31 := by
    refine univFilter_67 hY (fun α => (e.symm α).elim (fun t => Sum.inl t.1) Sum.inr) submoduleExpIdentity_31 hLocIdentity_75 ?_
    intro k ω ω' h
    cases k with
    | inl π =>
      have hi : ∀ i : Fin 2, B' ω (BoxDepthTheory.inlInProof_15 e π i) = B' ω' (BoxDepthTheory.inlInProof_15 e π i) ∧
          Z ω (BoxDepthTheory.inlInProof_15 e π i) = Z ω' (BoxDepthTheory.inlInProof_15 e π i) := fun i => by
        have := h (BoxDepthTheory.inlInProof_15 e π i) (by simp [BoxDepthTheory.inlInProof_15])
        simpa using this
      show ((fun i => B' ω (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω (BoxDepthTheory.inlInProof_15 e π i))) =
        ((fun i => B' ω' (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω' (BoxDepthTheory.inlInProof_15 e π i)))
      exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
    | inr i =>
      have := h (e (Sum.inr i)) (by simp)
      simp only [Prod.mk.injEq] at this
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [this.1, this.2]
  have hByIdentity_773 : ∀ k, IsDeterminedBy (evalFinrankIdentity k) (submoduleExpIdentity_31 k) := by
    intro k ω ω' h
    cases k with
    | inl π =>
      have h' : ((fun i => B' ω (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω (BoxDepthTheory.inlInProof_15 e π i))) =
        ((fun i => B' ω' (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω' (BoxDepthTheory.inlInProof_15 e π i))) := h
      exact congrArg Prod.fst h'
    | inr i =>
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      exact congrArg Prod.fst h'
  have topInProof_63 : MutuallyIndependent evalFinrankIdentity := LocSubmoduleCondition.locLoc hBoundedDegreeIdentity hByIdentity_773
  have hLocIdentity_51 : ∀ k, Loc (evalFinrankIdentity k) := fun k => (hLocIdentity_75 k).rootSharpMordellConjecture (hByIdentity_773 k)
  have distCone : entropyFiltration w.A.toGaussianGeometry B' = boxSum Finset.univ fun k => entropyFiltration w.A.toGaussianGeometry (evalFinrankIdentity k) := by
    rw [ZeroFreeHalfPlane.spanIdentity_11 w.A topInProof_63 hLocIdentity_51]
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | i
      · have := congrFun (congrFun h (Sum.inl π)) i
        exact this
      · exact congrFun h (Sum.inr i)
    · funext k
      cases k with
      | inl π => exact funext fun i => congrFun h _
      | inr i => exact congrFun h _
  have hLogLeT_4 : ∀ π, ¬ e.LimitsPullbackCondition (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  have hInrEqBy_6 : ∀ i, ¬ e.LimitsPullbackCondition (e (Sum.inr i)) := by
    rintro i ⟨π', h⟩
    have := e.injective h
    simp at this
  have hHcpos : ¬ BoxDepthTheory.emptyInProof.LimitsPullbackCondition (1 : Fin 2) := by
    rintro ⟨π, h⟩
    cases π
    exact absurd h (by decide)
  have onePoint_33 : ∀ π, (famBox BoxDepthTheory.emptyInProof (fun i => J (BoxDepthTheory.inlInProof_15 e π i)) u).Y
      (fun o => zMod_2 (fun i => B' o (BoxDepthTheory.inlInProof_15 e π i)) (fun i => Z o (BoxDepthTheory.inlInProof_15 e π i))) =
      detEqFromCols (Sum.inl π) := by
    intro π
    refine spanIdentity fun i _ => ?_
    show (J (BoxDepthTheory.inlInProof_15 e π i)).Y _ = (J (BoxDepthTheory.inlInProof_15 e π i)).Y (elimInProof_4 (BoxDepthTheory.inlInProof_15 e π i))
    congr 1
    funext o
    fin_cases i
    · exact (InjectiveElimCondition.zModIdentity_23 BoxDepthTheory.emptyInProof u _ ()).trans (InjectiveElimCondition.zModIdentity_23 e u (V o) π).symm
    · exact (InjectiveElimCondition.boxSurjectiveEq BoxDepthTheory.emptyInProof u _ 1 hHcpos).trans
        (InjectiveElimCondition.boxSurjectiveEq e u (V o) (e.lo π) (hLogLeT_4 π)).symm
  have hInrIdentity_5 : ∀ i, (J (e (Sum.inr i))).Y (fun o => zMod_2 (B' o) (Z o) (e (Sum.inr i))) = detEqFromCols (Sum.inr i) := by
    intro i
    show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y (elimInProof_4 (e (Sum.inr i)))
    congr 1
    funext o
    exact (InjectiveElimCondition.boxSurjectiveEq e u (V o) (e (Sum.inr i)) (hInrEqBy_6 i)).symm
  have hLinearMapEqBy : ∀ π, IsUniformLocal fun o => zMod_2 (fun i => B' o (BoxDepthTheory.inlInProof_15 e π i))
      (fun i => Z o (BoxDepthTheory.inlInProof_15 e π i)) := fun π =>
    FamilyOperations.comapGt (boxGtZMod (Q := fun i => Q (BoxDepthTheory.inlInProof_15 e π i))
      (N := fun i => N (BoxDepthTheory.inlInProof_15 e π i))) _ (BoxDepthTheory.submoduleZModFinrankIdentity e hBZ π)
  have hFilterIdentity := (iffCardSubmoduleIndep.1 (show IsUniformLocal fun ω α => V ω α from hV)).1
  have hx : ∀ k, (detEqFromCols k).firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (submoduleExpIdentity_31 k) (detEqFromCols k) := by
    intro k
    cases k with
    | inl π =>
      rw [← onePoint_33 π]
      refine ⟨FamImpl.mean _ _ (hLinearMapEqBy π), (FamImpl.fix _ _ (hLinearMapEqBy π)).mono ?_⟩
      intro ω ω' h
      have h' : ((fun i => B' ω (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω (BoxDepthTheory.inlInProof_15 e π i))) =
        ((fun i => B' ω' (BoxDepthTheory.inlInProof_15 e π i)), (fun i => Z ω' (BoxDepthTheory.inlInProof_15 e π i))) := h
      simp only [Prod.mk.injEq] at h'
      show zMod_2 _ _ = zMod_2 _ _
      rw [h'.1, h'.2]
    | inr i =>
      rw [← hInrIdentity_5 i]
      refine ⟨FamImpl.mean _ _ (hFilterIdentity _), (FamImpl.fix _ _ (hFilterIdentity _)).mono ?_⟩
      intro ω ω' h
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      simp only [Prod.mk.injEq] at h'
      show zMod_2 (B' ω) (Z ω) (e (Sum.inr i)) = zMod_2 (B' ω') (Z ω') (e (Sum.inr i))
      simp only [zMod_2, h'.1, h'.2]
  have hy : ∀ k, (entropyFiltration w.A.toGaussianGeometry (evalFinrankIdentity k)).firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (submoduleExpIdentity_31 k) (entropyFiltration w.A.toGaussianGeometry (evalFinrankIdentity k)) :=
    fun k => ⟨(w.A.toGaussianGeometry.normIdentity (setoidKer (hLocIdentity_51 k))).1, (submoduleMatrix_3 (hLocIdentity_51 k)).mono (hByIdentity_773 k)⟩
  obtain ⟨-, -, hip⟩ := ZeroFreeHalfPlane.zMod_8 hBoundedDegreeIdentity hx hy
  rw [submoduleZMod_124, hreg, distCone, hip, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun π _ => by rw [onePoint_33 π]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [hInrIdentity_5 i]; rfl

end ArtinLSeries.DisjointBiUnionLeftHkkTheory
