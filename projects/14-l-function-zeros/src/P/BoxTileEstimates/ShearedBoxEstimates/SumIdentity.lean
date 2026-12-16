module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.RationalPointApproximation.FamilyOperations.FoldrIdentity
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.DistIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxNeZeroTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxDepthTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def sumIdentity_5 {ι : Type} (l : List ι) (p : ι → w.A.M.F) : w.A.M.F := (l.map p).foldr (· ⊞₂ ·) 0

theorem sumIdentityEqZero_2 {ι : Type} (p : ι → w.A.M.F) : sumIdentity_5 [] p = 0 := rfl

theorem sumIdentityIdentity_7 {ι : Type} (a : ι) (l : List ι) (p : ι → w.A.M.F) : sumIdentity_5 (a :: l) p = p a ⊞₂ sumIdentity_5 l p := rfl

theorem sumIdentityEqZero {ι : Type} (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, (p i).firstMoment = 0) :
    (sumIdentity_5 l p).firstMoment = 0 := by
  induction l with
  | nil => exact L2Filtration.valueEqZero_6
  | cons a l ih =>
    rw [sumIdentityIdentity_7, L2Filtration.addIdentity, hp a List.mem_cons_self, ih fun i hi => hp i (List.mem_cons_of_mem a hi), add_zero]

theorem submoduleMatrixSumIdentity {ι Γ : Type} (Z : MixedSampleSpace → Γ) (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, IsFixedByStabilizer Z (p i)) :
    IsFixedByStabilizer Z (sumIdentity_5 l p) :=
  ArtinLSeries.CeilSubIntCastAntiTheory.submoduleMatrixFoldr Z p l hp

theorem valuationBoundEq {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x x' y y' : w.A.M.F}
    (hx : x.firstMoment = 0) (hx' : x'.firstMoment = 0) (fx : IsFixedByStabilizer Z x) (fx' : IsFixedByStabilizer Z x') (xEqZero : IsFixedByStabilizer Z' y) (closeInProof : IsFixedByStabilizer Z' y') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  (distIdentity_2 (W := w.A.toGaussianGeometry) h (matrixCondition_2 hx) (matrixCondition_2 hx')
    (matrixCondition_2 (by rw [L2Filtration.addIdentity, hx, hx', add_zero])) fx fx' xEqZero closeInProof).2.2

theorem powIdentity_573 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y : w.A.M.F}
    (hx : x.firstMoment = 0) (fx : IsFixedByStabilizer Z x) (xEqZero : IsFixedByStabilizer Z' y) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 := by
  have h0 : (0 : w.A.M.F).firstMoment = 0 := L2Filtration.valueEqZero_6
  have h1 := (distIdentity_2 (W := w.A.toGaussianGeometry) h (matrixCondition_2 hx) (matrixCondition_2 h0)
    (matrixCondition_2 (by rw [L2Filtration.addIdentity, hx, h0, add_zero])) fx (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z) xEqZero (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z')).1
  rw [boxEqTop] at h1
  simpa [radius] using h1

theorem sumIdentityIdentity_6 {ι Γ Δ : Type} (l : List ι) (p : ι → w.A.M.F) (c : ι → Prop) [DecidablePred c]
    {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (hm : ∀ i ∈ l, (p i).firstMoment = 0)
    (hinImpl : ∀ i ∈ l, c i → IsFixedByStabilizer Z (p i)) (hout : ∀ i ∈ l, ¬ c i → IsFixedByStabilizer Z' (p i)) :
    sumIdentity_5 l p = sumIdentity_5 (l.filter fun i => decide (c i)) p ⊞₂ sumIdentity_5 (l.filter fun i => !decide (c i)) p := by
  induction l with
  | nil => simp [sumIdentityEqZero_2, boxEqTop]
  | cons a l ih =>
    have hm' : ∀ i ∈ l, (p i).firstMoment = 0 := fun i hi => hm i (List.mem_cons_of_mem a hi)
    have hin' : ∀ i ∈ l, c i → IsFixedByStabilizer Z (p i) := fun i hi => hinImpl i (List.mem_cons_of_mem a hi)
    have hSigmaIdentity_2 : ∀ i ∈ l, ¬ c i → IsFixedByStabilizer Z' (p i) := fun i hi => hout i (List.mem_cons_of_mem a hi)
    have hmcImpl : (sumIdentity_5 (l.filter fun i => decide (c i)) p).firstMoment = 0 :=
      sumIdentityEqZero _ p fun i hi => hm' i (List.mem_of_mem_filter hi)
    have hfc : IsFixedByStabilizer Z (sumIdentity_5 (l.filter fun i => decide (c i)) p) :=
      submoduleMatrixSumIdentity Z _ p fun i hi => hin' i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    have hfnImpl : IsFixedByStabilizer Z' (sumIdentity_5 (l.filter fun i => !decide (c i)) p) :=
      submoduleMatrixSumIdentity Z' _ p fun i hi => hSigmaIdentity_2 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    rw [sumIdentityIdentity_7, ih hm' hin' hSigmaIdentity_2]
    by_cases hc : c a
    · simp only [List.filter_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, sumIdentityIdentity_7]
      have e := valuationBoundEq h (hm a List.mem_cons_self) hmcImpl (hinImpl a List.mem_cons_self hc) hfc
        (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z') hfnImpl
      simpa only [boxEqTop, xIdentity] using e
    · simp only [List.filter_cons, hc, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, sumIdentityIdentity_7]
      have e := valuationBoundEq h L2Filtration.valueEqZero_6 hmcImpl (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z) hfc
        (hout a List.mem_cons_self hc) hfnImpl
      simpa only [boxEqTop, xIdentity] using e

theorem sumIdentityIdentity_2 {ι κ : Type} [DecidableEq κ] {A B : κ → Type} (p : ι → w.A.M.F) (b : ι → κ)
    (submoduleInProof_690 : ∀ k, MixedSampleSpace → A k) (submoduleInProof_691 : ∀ k, MixedSampleSpace → B k) (hind : ∀ k, Indep (submoduleInProof_690 k) (submoduleInProof_691 k))
    (hm : ∀ i, (p i).firstMoment = 0) (hinImpl : ∀ k i, b i = k → IsFixedByStabilizer (submoduleInProof_690 k) (p i))
    (hout : ∀ k i, b i ≠ k → IsFixedByStabilizer (submoduleInProof_691 k) (p i)) :
    ∀ (K : List κ), K.Nodup → ∀ l : List ι, (∀ i ∈ l, b i ∈ K) →
      sumIdentity_5 l p = sumIdentity_5 K fun k => sumIdentity_5 (l.filter fun i => decide (b i = k)) p := by
  intro K
  induction K with
  | nil =>
    intro _ l hl
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using hl i hi
    subst this
    rfl
  | cons k K ih =>
    intro hK l hl
    have hKBound : k ∉ K := (List.nodup_cons.mp hK).1
    rw [sumIdentityIdentity_6 l p (fun i => b i = k) (hind k) (fun i _ => hm i) (fun i _ hi => hinImpl k i hi)
      (fun i _ hi => hout k i hi), sumIdentityIdentity_7]
    congr 1
    rw [ih (List.nodup_cons.mp hK).2 _ (fun i hi => by
      have h1 := List.mem_filter.mp hi
      have h2 := hl i h1.1
      have h3 : b i ≠ k := by simpa using h1.2
      simpa [h3] using h2)]
    unfold sumIdentity_5
    congr 1
    apply List.map_congr_left
    intro k' hk'
    have hNeInProof : k' ≠ k := fun h => hKBound (h ▸ hk')
    have hq : (List.filter (fun a => decide (b a = k') && !decide (b a = k)) l) =
        List.filter (fun i => decide (b i = k')) l := by
      apply List.filter_congr
      intro i _
      by_cases h : b i = k'
      · simp [h, hNeInProof]
      · simp [h]
    rw [List.filter_filter, hq]

theorem sumIdentityIdentity_4 {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a c : ι} (hac : a ≠ c)
    (hmem : ∀ i, i ∈ l ↔ i = a ∨ i = c) (p : ι → w.A.M.F) : sumIdentity_5 l p = p a ⊞₂ p c := by
  have hf : l.toFinset = {a, c} := by
    ext i
    simp [hmem]
  have hlen : l.length = 2 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_pair hac]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hxy : x ≠ y := by simpa using hl
  have hx := (hmem x).mp (by simp)
  have hy := (hmem y).mp (by simp)
  rw [sumIdentityIdentity_7, sumIdentityIdentity_7, sumIdentityEqZero_2, boxEqTop]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact boxMidIdentityEq _ _
  · exact absurd rfl hxy

theorem sumIdentityIdentity {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a : ι} (hmem : ∀ i, i ∈ l ↔ i = a)
    (p : ι → w.A.M.F) : sumIdentity_5 l p = p a := by
  have hf : l.toFinset = {a} := by
    ext i
    simp [hmem]
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_singleton]
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := (hmem x).mp (by simp)
  subst hx
  rw [sumIdentityIdentity_7, sumIdentityEqZero_2, boxEqTop]

theorem sumIdentityIdentity_3 {ι : Type} (l : List ι) {p q : ι → w.A.M.F} (h : ∀ i ∈ l, p i = q i) : sumIdentity_5 l p = sumIdentity_5 l q := by
  unfold sumIdentity_5
  rw [List.map_congr_left h]

theorem sumIdentityEqSum {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} [∀ k, Fintype (Γ k)]
    {X : MixedSampleSpace → ∀ k, Γ k} (hX : IsUniformLocal X) (q : κ → w.A.M.F) (hm : ∀ k, (q k).firstMoment = 0)
    (hf : ∀ k, IsFixedByStabilizer (fun o => X o k) (q k)) :
    ∀ l : List κ, l.Nodup → radius (sumIdentity_5 l q) ^ 2 = (l.map fun k => radius (q k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp [sumIdentityEqZero_2, radius]
  | cons a l ih =>
    intro hl
    have halImpl : a ∉ l := (List.nodup_cons.mp hl).1
    have hsplit : IsUniformLocal (pairVariables (fun o => X o a) fun o (β : {β // β ≠ a}) => X o β) :=
      FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.piSplitAt a Γ)) X hX
    have hind := IsUniformLocal.pEqZero hsplit
    have hfl : IsFixedByStabilizer (fun o (β : {β // β ≠ a}) => X o β) (sumIdentity_5 l q) := by
      apply submoduleMatrixSumIdentity
      intro k hk
      have hka : k ≠ a := fun h => halImpl (h ▸ hk)
      refine IsFixedByStabilizer.mono (hf k) ?_
      intro ω ω' h
      exact congrFun h ⟨k, hka⟩
    rw [sumIdentityIdentity_7, powIdentity_573 hind (hm a) (hf a) hfl, ih (List.nodup_cons.mp hl).2, List.map_cons,
      List.sum_cons]

end ArtinLSeries.BoxNeZeroTheory_2
