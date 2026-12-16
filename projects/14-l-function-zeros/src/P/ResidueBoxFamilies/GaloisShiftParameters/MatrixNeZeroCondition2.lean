module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.FamilyOperations.FamZMod
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

def MatrixNeZeroCondition_3 : Prop :=
  ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {P : σ → MatrixInProof} {q : ℕ} [NeZero q]
    {D R o ε : ℝ}, ResidueFamilyEstimates.TendstoNhdsCondition sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ ε →
    (∀ b j k, P (d (Sum.inr b)) j k = 0) →
    (∀ b, ∃ ζ : NeZeroFamZModCellData w sc q ((P (d (Sum.inr b))).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) →
    mvPolynomialInProof_2 w sc h η (fun a => P (d (Sum.inl a))) (fun _ => q) D R o ε →
    Nonempty (mvPolynomialInProof_2 w sc h η P (fun _ => q) D R o (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T))

theorem distBound_308 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem rangeIoiEqZero_4 {P : MatrixInProof} (hP : ∀ j k, P j k = 0) (n : ℕ) (h η : ℝ) :
    rangeIoi n (P.of_applyInProof h η) (P.of_applyInProof h η) = 0 := by
  have hs : P.of_applyInProof h η = fun _ _ => 0 := by
    funext j μ
    simp [MatrixInProof.of_applyInProof, hP]
  simp [hs, rangeIoi]

theorem sqrtBound_60 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {P : MatrixInProof} {h η : ℝ}
    (hP : ∀ j k, P j k = 0) {ζ : NeZeroFamZModCellData w sc q (P.of_applyInProof h η)} (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) (X : MixedSampleSpace → ZMod q)
    (hX : IsUniformLocal X) : radius (ζ.Y X) ≤ 1 / Real.sqrt sc.T := by
  have h1 := hζ.powEqFinrank X hX
  rw [rangeIoiEqZero_4 hP, sub_zero] at h1
  have h2 : radius (ζ.Y X) ^ 2 ≤ 1 / sc.T := (le_abs_self _).trans h1
  calc radius (ζ.Y X) ≤ |radius (ζ.Y X)| := le_abs_self _
    _ ≤ Real.sqrt (1 / sc.T) := Real.abs_le_sqrt h2
    _ = 1 / Real.sqrt sc.T := by rw [one_div, Real.sqrt_inv, one_div]

theorem hcellOfApply : MatrixNeZeroCondition_3 := by
  intro w sc h η σ σ' σ'' _ _ _ _ _ _ d P q _ D R o ε hT hq hε hP0 hcell st
  classical
  choose ζ₂ hζ₂ using hcell
  let C : σ → Type := fun α => NeZeroFamZModCellData w sc q ((P α).of_applyInProof h η)
  let Z : ∀ s, C (d s) := fun s =>
    match s with
    | .inl a => st.ζ a
    | .inr b => ζ₂ b
  let ζ : ∀ α, C α := Equiv.piCongrLeft C d Z
  have hζ : ∀ s, ζ (d s) = Z s := fun s => Equiv.piCongrLeft_apply_apply C d Z s
  have good : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α) := by
    intro α
    obtain ⟨s, rfl⟩ := d.surjective α
    rw [hζ]
    cases s with
    | inl a => exact st.good a
    | inr b => exact hζ₂ b
  refine ⟨{ ζ := ζ, good := good, y := ResidueFamilyEstimates.famZMod_19 d.symm st.y, rat := rationalPointComapSubmodule _ st.rat, isOpenMemTarget := ?_ }⟩
  intro X hX
  obtain ⟨hXLeExp, singleInProof_50⟩ := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
  let x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => X o α)
  have hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (fun o => X o α) (x α) :=
    fun α => ⟨matrixCondition_2 ((ζ α).mean _ (hXLeExp α)), (ζ α).fix _ (hXLeExp α)⟩
  obtain ⟨K, hK, hxK, -⟩ := matrixConditionMembership singleInProof_50 hx
  let x0 : σ → w.A.M.F := fun α => Sum.elim (fun _ => x α) (fun _ => 0) (d.symm α)
  have hToNNRealEqBy_5 : ∀ α ∈ Finset.univ, x0 α ∈ K := by
    intro α _
    simp only [x0]
    cases d.symm α with
    | inl _ => exact hxK α
    | inr _ => exact hK.zero
  have e1 : boxSum Finset.univ x0 = boxSum Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    refine hK.spanIdentity_28 hToNNRealEqBy_5 (fun a _ => hxK _) fun z _ => ?_
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp [x0, matrixEqZero]
  let X' : MixedSampleSpace → Box fun _ : σ' => q := fun o => (ResidueFamilyEstimates.zModInl d.symm (fun _ => q) (X o)).1
  have hX' : IsUniformLocal X' := comapGt (ResidueFamilyEstimates.zModGt_64 d.symm) X hX
  have valuationAlgebraMap_5 := st.isOpenMemTarget X' hX'
  have hptImpl : (FamImpl.productSubmodules fun a => (st.ζ a).toFamImpl).Y X' = boxSum Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    show boxSum _ _ = _
    refine spanIdentity fun a _ => ?_
    simp only [x, hζ]
    rfl
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have finsuppSingle_53 : ∀ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b))) ≤ 1 / Real.sqrt sc.T := by
    intro b
    have hb := sqrtBound_60 (hP0 b) (good (d (Sum.inr b))) _ (hXLeExp (d (Sum.inr b)))
    simp only [x0, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [dist_comm]
    exact hb
  have hsum : ∑ α, dist (x0 α) (x α) ≤ (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    have hl : ∀ a : σ', dist (x0 (d (Sum.inl a))) (x (d (Sum.inl a))) = 0 := by
      intro a
      simp [x0]
    simp only [hl, Finset.sum_const_zero, zero_add]
    calc ∑ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b)))
        ≤ ∑ _b : σ'', 1 / Real.sqrt sc.T := Finset.sum_le_sum fun b _ => finsuppSingle_53 b
      _ = (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) = Fintype.card σ' + Fintype.card σ'' := by
    rw [← Fintype.card_congr d, Fintype.card_sum]
    push_cast
    ring
  have h1 : ε * Real.sqrt (Fintype.card σ') ≤ ε * Real.sqrt (Fintype.card σ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
    rw [hcard]
    linarith [(Nat.cast_nonneg (Fintype.card σ'') : (0 : ℝ) ≤ _)]
  have h2 : (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) ≤
      (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ'') with hb | hb
    · simp [hb]
    · have hn : 1 ≤ Real.sqrt (Fintype.card σ) := by
        rw [Real.one_le_sqrt, hcard]
        have : (1 : ℝ) ≤ Fintype.card σ'' := by exact_mod_cast hb
        linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
      calc (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T)
          = (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * 1 := by ring
        _ ≤ (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
  show dist (st.y.Y X') (boxSum Finset.univ x) ≤ _
  rw [hptImpl] at valuationAlgebraMap_5
  calc dist (st.y.Y X') (boxSum Finset.univ x)
      ≤ dist (st.y.Y X') (boxSum Finset.univ x0) + dist (boxSum Finset.univ x0) (boxSum Finset.univ x) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ') + (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
        refine add_le_add ?_ ((distBound_308 _ _ _).trans hsum)
        rw [e1]
        exact valuationAlgebraMap_5
    _ ≤ (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T) * Real.sqrt (Fintype.card σ) := by
        rw [add_mul]
        exact add_le_add h1 h2

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
