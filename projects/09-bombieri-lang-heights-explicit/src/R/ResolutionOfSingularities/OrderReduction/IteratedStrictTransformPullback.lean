import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.ComplComapSupport
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformFlatBaseChange
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.MonomialPrincipalization.MapToEarlierScheme
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.LastObjIsoPullback
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

private theorem comap_eqToHom_of_eq {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem smooth_of_isPullback {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem algebraicGeometryFlat {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem isPullback_of_unique {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ hm2Impl
    rw [← hm2Impl]
    simp

private theorem exists_lift_of_centers_comap_eq_top {A B : Scheme.{u}} (φ : A ⟶ B) (c : SequenceOfBlowups B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.schemeAt i,
      ψ ≫ c.objSpec i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.schemeAt i, ψ ≫ c.objSpec i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.schemeAt i), u ≫ c.objSpec i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.objSpec 0) := by
      rw [SequenceOfBlowups.projectionToBase_zero]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.objSpec 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have hmlt : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m hmlt ψ hψ
    have hbl : IsBlowupAlongIdealSheaf (c.transitionMapSucc m) (c.center m) := c.isBlowupAlongIdealSheaf_blowupMorphism m hmlt
    have hcart : IsLocallyGeneratedByNonZeroDivisor ((c.center m).comap ψ) := by
      rw [htop]
      exact isLocallyGeneratedByNonZeroDivisor_top _
    have h2 : c.transitionMapSucc m ≫ c.objSpec m = c.objSpec (m + 1) := by
      rw [SequenceOfBlowups.blowupMorphism_eq_transitionMap]
      exact c.transitionMap_comp_projectionToBase _
    refine ⟨hbl.lift ψ hcart, ?_, ?_⟩
    · have h1 : hbl.lift ψ hcart ≫ c.transitionMapSucc m = ψ := hbl.lift_compImpl ψ hcart
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have hdownImpl : u ≫ c.transitionMapSucc m = v ≫ ψ := by
        refine hu T v (u ≫ c.transitionMapSucc m) ?_
        rw [Category.assoc, h2]
        exact h
      have hcart2 : IsLocallyGeneratedByNonZeroDivisor ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact isLocallyGeneratedByNonZeroDivisor_comap_top v
      refine hbl.hom_ext_of_comp_eq hcart2 hdownImpl ?_
      rw [Category.assoc, hbl.lift_compImpl ψ hcart]

private theorem eq_comap_mapToEarlierScheme_succ_of_index_ne {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t)
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (hmiss : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.schemeAt j).IdealSheafData)
    (h : L = (K i).comap (c.mapToEarlierScheme j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.mapToEarlierScheme j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.index_le_length j hj)
  have : AlgebraicGeometry.IsNoetherian (t.schemeAt (i + 1)) := hN (i + 1) hilt
  have hcenterImpl : ((t.center i).comap (t.transitionMapSucc i)).comap (c.mapToEarlierScheme j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.mapToEarlierScheme_eq_comp_blowupMorphism j hj i hi]
    exact c.comap_center_mapToEarlierScheme_eq_top_of_unmatched j hj i hi hmiss
  rw [h, hrec i hilt,
    FunctorialResolution.strictTransform_comap_of_comap_center_eq_top (t.transitionMapSucc i) (t.center i) (K i)
      (c.mapToEarlierScheme j hj (i + 1) hi) hcenterImpl,
    ← Scheme.IdealSheafData.comap_comp, ← c.mapToEarlierScheme_eq_comp_blowupMorphism j hj i hi]

private theorem eq_comap_mapToEarlierScheme_of_le_of_index_ne {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t)
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.schemeAt j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (hmiss : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.mapToEarlierScheme j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.mapToEarlierScheme j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have hplt : p < c.idx j := hi
    exact eq_comap_mapToEarlierScheme_succ_of_index_ne c K hN hrec j hj p hplt (hmiss p hp hplt) L (ih (le_of_lt hplt))

private theorem iteratedStrictTransform_succ_eq_comap_map {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData) (K' : ∀ j : ℕ, (t'.schemeAt j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.schemeAt j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (hrec' : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = strictTransform (t'.transitionMapSucc j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have hidxlt : c.idx j < t.length := c.idx_lt j hj
  have : AlgebraicGeometry.IsNoetherian (t.schemeAt (c.idx j + 1)) := hN (c.idx j + 1) hidxlt
  have : AlgebraicGeometry.IsNoetherian (t'.schemeAt (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map j (le_of_lt hj)
  have hsq := c.isPullbackMapToEarlierScheme j hj
  have key := FunctorialResolution.comap_strictTransform_of_flat_of_isLocallyNoetherian
    (t.transitionMapSucc (c.idx j)) (c.map j (le_of_lt hj)) (t'.transitionMapSucc j)
    (c.mapToEarlierScheme (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.isBlowupAlongIdealSheaf_blowupMorphism (c.idx j) hidxlt)
  have e1 : K (c.idx j + 1)
      = strictTransform (t.transitionMapSucc (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) hidxlt
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.mapToEarlierScheme (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj)) := by
    rw [hrec' j hj, e1, key, h, c.center_comap j hj]
  have hmiss : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.index_ne_of_index_lt_of_lt_index_succ j hj i h1 h2
  have hfin := eq_comap_mapToEarlierScheme_of_le_of_index_ne c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.idx_strictMono j hj) hmiss e2 (c.idx (j + 1)) (c.idx_strictMono j hj) le_rfl
  rw [c.mapToEarlierScheme_index (j + 1) hj] at hfin
  exact hfin

private theorem iteratedStrictTransform_eq_comap_lastMap_of_sequence {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData) (K' : ∀ j : ℕ, (t'.schemeAt j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.schemeAt j))
    (hzeroImpl : K' 0 = (K 0).comap (c.mapToEarlierScheme 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (hrec' : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = strictTransform (t'.transitionMapSucc j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.lastMap := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hmiss : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.index_ne_of_lt_index_zero i h2
      have hfin := eq_comap_mapToEarlierScheme_of_le_of_index_ne c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) hmiss hzeroImpl
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.mapToEarlierScheme_index 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact iteratedStrictTransform_succ_eq_comap_map c K K' hN hN' hrec hrec' m hj (ih (Nat.le_of_lt hj))
  have hend := main t'.length le_rfl
  have hLastMap : c.lastMap = c.map t'.length le_rfl ≫ eqToHom (congrArg t.schemeAt c.idx_length) := rfl
  rw [hend, hLastMap, Scheme.IdealSheafData.comap_comp, comap_eqToHom_of_eq]
  exact c.idx_length

namespace SequenceOfBlowupsPullback

section idxInProof_4

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem algebraicGeometrySmooth_22 {s' : SequenceOfBlowups X'} {s : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  smooth_of_isPullback (c.isPullback j hj)

theorem smooth_lastMap {s' : SequenceOfBlowups X'} {s : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.lastMap :=
  smooth_of_isPullback c.isPullback_lastMap

theorem algebraicGeometryFlat_2 {s' : SequenceOfBlowups X'} {s : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.lastMap :=
  algebraicGeometryFlat c.isPullback_lastMap

end idxInProof_4

section MarkedCurves

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev ComapMapToEarlierSchemeCondition {S : MarkedSequenceOfBlowups p I m E} {S' : MarkedSequenceOfBlowups q I' m E'}
    (c : SequenceOfBlowupsPullback g S'.toSequenceOfBlowups S.toSequenceOfBlowups)
    (K : ∀ i : ℕ, (S.schemeAt i).IdealSheafData) (K' : ∀ j : ℕ, (S'.schemeAt j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.mapToEarlierScheme j hj i hi)

theorem iteratedStrictTransform_eq_comap_lastMap {s : MarkedBlowupSequenceData p I m E} {s' : MarkedBlowupSequenceData q I' m E'}
    (d : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (hzeroImpl : K' 0 = (K 0).comap (d.mapToEarlierScheme 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = strictTransform (s.map i) (s.center i) (K i))
    (hrec' : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = strictTransform (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.lastMap := by
  refine iteratedStrictTransform_eq_comap_lastMap_of_sequence d K K' ?_ ?_ hzeroImpl ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
    exact hrec i hi
  · intro j hj
    rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
    exact hrec' j hj

end MarkedCurves

end SequenceOfBlowupsPullback

theorem isPullback_of_length_zero_of_comap_center_eq_top {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : SequenceOfBlowups A) (c : SequenceOfBlowups B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.schemeAt i,
      ψ ≫ c.objSpec i = φ → (c.center i).comap ψ = ⊤) :
    IsPullbackBlowupSequence φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := exists_lift_of_centers_comap_eq_top φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine SequenceOfBlowupsPullback.isPullbackSequenceOfBlowups
    { idx := fun _ => c.length
      map := fun j _ => n.objSpec j ≫ ψ
      idx_length := rfl
      idx_lt := fun j hj => absurd hj (hlt j)
      idx_strictMono := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      center_comap := fun j hj => absurd hj (hlt j)
      center_ne_top := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.objSpec 0) := by
      rw [SequenceOfBlowups.projectionToBase_zero]
      infer_instance
    exact isPullback_of_unique (n.objSpec 0) ψ (c.objSpec c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨hHuniqiExistsLiftOfCentersComapEq, injectiveInProof_268, huniqi⟩ := exists_lift_of_centers_comap_eq_top φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap hHuniqiExistsLiftOfCentersComapEq = ⊤ := hinv i hi hHuniqiExistsLiftOfCentersComapEq injectiveInProof_268
    obtain ⟨w, hw1, hw2Impl⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.objSpec i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.objSpec i) φ
        = Limits.pullback.snd (c.objSpec i) φ ≫ hHuniqiExistsLiftOfCentersComapEq :=
      huniqi _ (Limits.pullback.snd (c.objSpec i) φ) (Limits.pullback.fst (c.objSpec i) φ)
        Limits.pullback.condition
    have hza : hHuniqiExistsLiftOfCentersComapEq.base ((Limits.pullback.snd (c.objSpec i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.objSpec i) φ ≫ hHuniqiExistsLiftOfCentersComapEq).base w
        = (Limits.pullback.fst (c.objSpec i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ orderAt ((c.center i).comap hHuniqiExistsLiftOfCentersComapEq)
        ((Limits.pullback.snd (c.objSpec i) φ).base w) := by
      refine le_trans ?_ (orderAt_le_orderAt_comap hHuniqiExistsLiftOfCentersComapEq (c.center i) _)
      show (1 : ℕ∞) ≤ orderAt (c.center i) (hHuniqiExistsLiftOfCentersComapEq.base _)
      rw [hza]
      exact (one_le_orderAt_iff_mem_support _ _).2 hz
    rw [htop, orderAt_top] at key
    simp at key

namespace MaxContactReduction

theorem strictTransformAtLength_comap_lastMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (d : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (hzeroImpl : iteratedStrictTransform s' (H.comap g) 0 =
      (iteratedStrictTransform s H 0).comap (d.mapToEarlierScheme 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      iteratedStrictTransform s H (i + 1) =
        strictTransform (s.map i) (s.center i) (iteratedStrictTransform s H i))
    (hrec' : ∀ j : ℕ, j < s'.length →
      iteratedStrictTransform s' (H.comap g) (j + 1) =
        strictTransform (s'.map j) (s'.center j) (iteratedStrictTransform s' (H.comap g) j))
    (htop : strictTransformAtLength s H = iteratedStrictTransform s H s.length)
    (htop' : strictTransformAtLength s' (H.comap g) = iteratedStrictTransform s' (H.comap g) s'.length) :
    strictTransformAtLength s' (H.comap g) = (strictTransformAtLength s H).comap d.lastMap := by
  rw [htop, htop']
  exact SequenceOfBlowupsPullback.iteratedStrictTransform_eq_comap_lastMap d (iteratedStrictTransform s H)
    (iteratedStrictTransform s' (H.comap g)) hN hN' hzeroImpl hrec hrec'

end MaxContactReduction

end FunctorialResolution
