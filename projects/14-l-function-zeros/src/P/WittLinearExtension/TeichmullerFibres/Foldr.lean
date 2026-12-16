module
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.WittLinearExtension.TeichmullerFibres.MatrixNonneg
public import P.WittLinearExtension.TeichmullerFibres.ExistsIco
public import P.LogMeasureWeights.ConePointAverages.SumEqCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

def foldrInProof_5 {α : Type} (l : List α) (u : α → MonotoneCharZeroCondition p W.M) : MonotoneCharZeroCondition p W.M := (l.map u).foldr (· ⊞₂ ·) 0

private theorem foldrIdentity_21 {α : Type} (a : α) (l : List α) (u : α → MonotoneCharZeroCondition p W.M) :
    foldrInProof_5 (a :: l) u = u a ⊞₂ foldrInProof_5 l u := rfl

private theorem valueEqZero_1096 (s : OnePoint (PrimeFieldClosure p)) : (0 : MonotoneCharZeroCondition p W.M).ringHomBound s = 0 := by
  simpa using submonoidEnd.matrixMatrixIdentityEq (0 : MonotoneCharZeroCondition p W.M) s 0

private theorem valueEqZero_1037 : (0 : MonotoneCharZeroCondition p W.M).MatrixSubmonoidEndCondition ∧ (0 : MonotoneCharZeroCondition p W.M).ringHomEqSupport = 0 := by
  have h := submonoidEnd.matrixIdentity_64 (ξ := (0 : MonotoneCharZeroCondition p W.M)) (a := 0)
  simp only [RadialMetricAction.valueEqZero_3, ENNReal.coe_zero, zero_mul] at h
  exact ⟨by simp [submonoidEnd.MatrixSubmonoidEndCondition, h], by simp [submonoidEnd.ringHomEqSupport, h]⟩

private theorem submonoidEndEqFoldr (hZImpl : IsUniformLocal Z) {ι : Type} {U : ι → Set ℝ} {c : ι → Fin (r + 1) → ℕ → ℝ≥0}
    {T : ι → MonotoneCharZeroCondition p W.M} (l : List ι) (hl : l.Nodup) (hU : ∀ k ∈ l, IsOpen (U k))
    (hUI : ∀ k ∈ l, U k ⊆ windowRange p) (hUdImpl : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hCIdentity_3 : ∀ k ∈ l, CastSuccSuccCondition p (gam_2 (c k) (U k)))
    (hT : ∀ k ∈ l, SubmoduleZModFixOnePointData S n (U k) Z 0 (c k) (T k)) :
    (foldrInProof_5 l T).MatrixSubmonoidEndCondition ∧ (foldrInProof_5 l T).ringHomEqSupport ≤ (l.map fun k => (T k).ringHomEqSupport).sum ∧
      (∀ g : mixedRenamingGroup, moveVar g Z = Z → submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) (foldrInProof_5 l T) = foldrInProof_5 l T) ∧
      (∀ v : SpecAlgebraicClosureCarrier, (foldrInProof_5 l T).ringHomBound (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) = coneRev S n (gamSum_2 l c U) Z v) ∧
      ∀ ξ : MonotoneCharZeroCondition p W.M, (l.map fun k => conePairing ξ (T k)).sum ≤ conePairing ξ (foldrInProof_5 l T) := by
  induction l with
  | nil =>
    obtain ⟨hHpdvd, h0d⟩ := valueEqZero_1037 (p := p) (W := W)
    refine ⟨hHpdvd, by simp [foldrInProof_5, h0d], fun g _ => L2Filtration.valueEqZero_47 _ _ _, fun v => ?_, fun ξ => ?_⟩
    · simp only [coneRevIdentity_2 S hZImpl [] (by simp) (by simp) (by simp) v, List.map_nil, List.foldr_nil]
      exact valueEqZero_1096 _
    · simp [foldrInProof_5]
  | cons a l ih =>
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    have hMeasurableSetIdentity : ∀ k ∈ a :: l, MeasurableSet (U k) := fun k hk => (hU k hk).measurableSet
    obtain ⟨hfInProof_12, succInProof_14, hIteEqRightOfEqFalse_2, ihn, ihp⟩ := ih (List.nodup_cons.1 hl).2
      (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => hUdImpl k (hsub k hk) k' (hsub k' hk')) (fun k hk => hc k (hsub k hk))
      (fun k hk => hCIdentity_3 k (hsub k hk)) (fun k hk => hT k (hsub k hk))
    have hEqInProof_37 := hT a ha
    rw [foldrIdentity_21]
    refine ⟨hEqInProof_37.transNeENNReal.box hfInProof_12, ?_, ?_, ?_, ?_⟩
    · have hb : (T a ⊞₂ foldrInProof_5 l T).matrixInProof_16 ≤ (T a).matrixInProof_16 + (foldrInProof_5 l T).matrixInProof_16 := submonoidEnd.matrixBound_57 _ _
      have h1 : (T a ⊞₂ foldrInProof_5 l T).ringHomEqSupport ≤ (T a).ringHomEqSupport + (foldrInProof_5 l T).ringHomEqSupport := by
        unfold submonoidEnd.ringHomEqSupport
        rw [← ENNReal.toReal_add hEqInProof_37.transNeENNReal hfInProof_12]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hEqInProof_37.transNeENNReal, hfInProof_12⟩) hb
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro g hg
      have algebraMapInProof_147 : ∀ y : W.M.F, FiniteMassSubmoduleSystem.mapFiltration (W.act.hom g) (W.rank_act g Unit) y = g • y := fun y => rfl
      rw [ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory.coneIdentityDistEqEq, hIteEqRightOfEqFalse_2 g hg]
      congr 1
      exact submonoidEnd.submonoidEndStepEq _ _ fun t => by rw [submonoidEnd.appIdentity_5, algebraMapInProof_147]; exact hEqInProof_37.fix t g hg
    · intro v
      have hRangeEqSumNonneg : coneInProof_3 p n (gam_2 (c a) (U a)) (gamSum_2 l c U) = 0 := by
        rw [coneIdentity_34 l (fun k hk => hc k (hsub k hk)) (fun k hk => hMeasurableSetIdentity k (hsub k hk))
          (fun k hk => hUI k (hsub k hk)) (gam_7 (hc a ha) (hMeasurableSetIdentity a ha) (hUI a ha))]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact coneEqZero_3 (hUdImpl a ha k (hsub k hk) fun e => hna (by subst e; exact hk)) _ _
      have houseNonneg : 0 ≤ conePairing (T a) (foldrInProof_5 l T) := by
        refine le_trans ?_ (ihp (T a))
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact matrixNonneg_27 hZImpl.1 hEqInProof_37.fix (hT k (hsub k hk)).pos
      have hfaImpl := hEqInProof_37.hConeRevIdentity (hCIdentity_3 a ha) v
      have hcondImpl : conePairing ((T a).ringHomBound (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v)) ((foldrInProof_5 l T).ringHomBound (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v)) ≤ conePairing (T a) (foldrInProof_5 l T) := by
        rw [hfaImpl, ihn v, matrixIdentity_32 S (gam_7 (hc a ha) (hMeasurableSetIdentity a ha) (hUI a ha))
          (gamSum l (fun k hk => hc k (hsub k hk)) (fun k hk => hMeasurableSetIdentity k (hsub k hk))
            (fun k hk => hUI k (hsub k hk))) hZImpl v, hRangeEqSumNonneg]
        exact houseNonneg
      have hR : coneRev S n (gamSum_2 (a :: l) c U) Z v =
          coneRev S n (gam_2 (c a) (U a)) Z v ⊞₂ coneRev S n (gamSum_2 l c U) Z v := by
        simp only [coneRevIdentity_2 S hZImpl (a :: l) hc hMeasurableSetIdentity hUI v,
          coneRevIdentity_2 S hZImpl l (fun k hk => hc k (hsub k hk)) (fun k hk => hMeasurableSetIdentity k (hsub k hk))
            (fun k hk => hUI k (hsub k hk)) v, List.map_cons, List.foldr_cons]
      rw [submonoidEnd.antisymmMatrixBoundEq_2 _ _ _ hcondImpl, hfaImpl, ihn v, hR]
    · intro ξ
      simp only [List.map_cons, List.sum_cons]
      have h1 := ihp ξ
      have h2 := RadialMetricAction.matrixBound ξ (T a) (foldrInProof_5 l T)
      linarith

theorem foldrLeSum_2 (hZImpl : IsUniformLocal Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p)
    (hUdImpl : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} (hc : ∀ k ∈ l, AntitoneCondition n (c k))
    (hCIdentity_3 : ∀ k ∈ l, CastSuccSuccCondition p (gam_2 (c k) (U k))) {T : ι → MonotoneCharZeroCondition p W.M}
    (hT : ∀ k ∈ l, SubmoduleZModFixOnePointData S n (U k) Z 0 (c k) (T k)) :
    (foldrInProof_5 l T).MatrixSubmonoidEndCondition ∧ (foldrInProof_5 l T).ringHomEqSupport ≤ (l.map fun k => (T k).ringHomEqSupport).sum ∧
      (∀ s, IsFixedByStabilizer Z ((foldrInProof_5 l T).ringHomBound s)) ∧
      (∀ v : SpecAlgebraicClosureCarrier, (foldrInProof_5 l T).ringHomBound (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) = coneRev S n (gamSum_2 l c U) Z v) ∧
      ∀ ξ : MonotoneCharZeroCondition p W.M, (l.map fun k => conePairing ξ (T k)).sum ≤ conePairing ξ (foldrInProof_5 l T) := by
  obtain ⟨hf, hd, hh, hn, hp⟩ := submonoidEndEqFoldr S hZImpl l hl hU hUI hUdImpl hc hCIdentity_3 hT
  refine ⟨hf, hd, fun s g hg => ?_, hn, hp⟩
  calc g • (foldrInProof_5 l T).ringHomBound s = FiniteMassSubmoduleSystem.mapFiltration (W.act.hom g) (W.rank_act g Unit) ((foldrInProof_5 l T).ringHomBound s) := rfl
    _ = (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) (foldrInProof_5 l T)).ringHomBound s := (submonoidEnd.appIdentity_5 _ _ _ _).symm
    _ = (foldrInProof_5 l T).ringHomBound s := by rw [hh g hg]

end ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
