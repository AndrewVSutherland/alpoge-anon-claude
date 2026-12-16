module

public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.UnivLeAdd
import P.CellFunctionalCalculus.CellStabilisers.StabCell
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SummableGtStep
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y]

structure MeasurableSetRangeCountableCellData {β : Type} (f : X → β) : Prop where
  measurableGtENNReal : ∀ k, MeasurableSet (f ⁻¹' {k})
  logLeFinrank : (Set.range f).Countable
namespace MeasurableSetRangeCountableCellData
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurableSetInProof_14 (hf : MeasurableSetRangeCountableCellData f) (T : Set β) : MeasurableSet (f ⁻¹' T) := by
  exact IUnionIicEqIioOfLtOfTendstoSumTheory.measurableSetInProof_9 hf.measurableGtENNReal hf.logLeFinrank T
theorem const (k : β) : MeasurableSetRangeCountableCellData fun _ : X => k := by
  exact ⟨fun k' => by by_cases h : k = k' <;> simp [Set.preimage, h],
    (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : MeasurableSetRangeCountableCellData f) {h : Y → X} (hh : Measurable h) : MeasurableSetRangeCountableCellData (f ∘ h) := by
  exact ⟨fun k => hh (hf.measurableGtENNReal k), hf.logLeFinrank.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : MeasurableSetRangeCountableCellData f) (φ : β → γ) : MeasurableSetRangeCountableCellData fun x => φ (f x) := by
  exact ⟨fun k => hf.measurableSetInProof_14 (φ ⁻¹' {k}), (hf.logLeFinrank.image φ).mono (Set.range_comp φ f).le⟩
private theorem evalEqZero (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : MeasurableSetRangeCountableCellData fun x => (f x, g x) := by
  refine ⟨fun k => ?_, (hf.logLeFinrank.prod hg.logLeFinrank).mono (Set.range_pair_subset f g)⟩
  rw [← Prod.mk.eta (p := k), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  exact (hf.measurableGtENNReal _).inter (hg.measurableGtENNReal _)
private theorem of_eqImpl {g : X → β} (hf : MeasurableSetRangeCountableCellData f) (h : f = g) : MeasurableSetRangeCountableCellData g := h ▸ hf
theorem map₂ (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) (φ : β → γ → δ) : MeasurableSetRangeCountableCellData fun x => φ (f x) (g x) := by
  exact (hf.evalEqZero hg).map fun p => φ p.1 p.2
theorem coeffFinsupp {h : X → ℤ} (hh : Measurable h) : MeasurableSetRangeCountableCellData h := by
  exact ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem indicatorInProof {E : Set X} (hE : MeasurableSet E) : MeasurableSetRangeCountableCellData (E.indicator (1 : X → K)) := by
  exact ((coeffFinsupp (measurable_one.indicator hE)).map (Int.cast : ℤ → K)).of_eqImpl
    (funext fun x => by by_cases hx : x ∈ E <;> simp [hx])
end MeasurableSetRangeCountableCellData

section Cell
variable (C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit))
private theorem existsLimSig {e : Set X → mvPolynomialMatrix M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → integrableGtNorm (e E) = C.cell E) {f : X → K} (hf : MeasurableSetRangeCountableCellData f) :
    ∃ u : mvPolynomialMatrix M, (∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E) ∧
      Tendsto (fun s : Finset K => FiniteMassSubmoduleSystem.finrankLeMinpoly (∑ k ∈ s, k • e (f ⁻¹' {k}) - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := FiniteMassSubmoduleSystem.tendstoGtAtTop_16 (fun k => k • e (f ⁻¹' {k}))
    ((IUnionIicEqIioOfLtOfTendstoSumTheory.summableGtReal C.ν hf.measurableGtENNReal).of_nonneg_of_le (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) fun k =>
      (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (SubmoduleSystem.Sub.smulMemLe k _ ⊤)).trans_eq
        ((congrArg FiniteMassSubmoduleSystem.rank (image _ (hf.measurableGtENNReal k))).trans (C.hCellEqReal _ (hf.measurableGtENNReal k))))
  refine ⟨u, fun k E hE hk => sub_eq_zero.1 (fEqZero_3 hu ((eventually_ge_atTop {k}).mono
      fun s hs => ?_)),
    hu⟩
  have fib : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (hs (Finset.mem_singleton_self k)) fun j _
        hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurableGtENNReal k) hE, (Set.inter_eq_right (s := f ⁻¹' {k})).2 hk]
    rw [smul_mul_assoc, ← inter _ _ (hf.measurableGtENNReal j) hE, Set.eq_empty_of_forall_notMem (s := f ⁻¹' {j}
        ∩ E) fun x hx =>
      hj ((show f x = j from hx.1).symm.trans (hk x hx.2)), botIff.1 ((image ∅ .empty).trans
          C.cellEqBot),
      _root_.smul_zero]
  rw [← fib, ← sub_mul]
  exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1.trans (le_of_eq (by rw [← neg_sub, FiniteMassSubmoduleSystem.subBoundSubmoduleSystemEq]))
theorem valueEqZero_317 : ∃ F : (X → K) → mvPolynomialMatrix M, F 1 = 1 ∧
    (∀ f g, MeasurableSetRangeCountableCellData f → MeasurableSetRangeCountableCellData g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, MeasurableSetRangeCountableCellData f → F (a • f) = a • F f) ∧
    (∀ f, MeasurableSetRangeCountableCellData f → integrableGtNorm (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ MeasurableSetRangeCountableCellData f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := FiniteMassSubmoduleSystem.submoduleSystemLeS C
  let F : (X → K) → mvPolynomialMatrix M := fun f => if hf : MeasurableSetRangeCountableCellData f then (existsLimSig C inter image hf).choose
      else 0
  have sp : ∀ {β : Type} {q : X → β} (hq : MeasurableSetRangeCountableCellData q) (φ : β → K) b,
      F (fun x => φ (q x)) * e (q ⁻¹' {b}) = φ b • e (q ⁻¹' {b}) := @fun _ q hq φ b => by
    simp only [F, dif_pos (hq.map φ)]
    exact (existsLimSig C inter image (hq.map φ)).choose_spec.1 _ _ (hq.measurableGtENNReal b) fun x hx => congrArg
        φ (show q x = b from hx)
  have top : ∀ {β : Type} {q : X → β}, MeasurableSetRangeCountableCellData q → ⨆ k, integrableGtNorm (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurableGtENNReal k)).trans (IUnionIicEqIioOfLtOfTendstoSumTheory.cellEqTop C hq.measurableGtENNReal hq.logLeFinrank)
  refine ⟨F, by simpa [univ, Pi.one_def] using sp (MeasurableSetRangeCountableCellData.const (X := X) ()) (fun _ => (1 : K)) (),
    fun f g hf hg => ⟨IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top (hf.evalEqZero hg)) fun k => ?_,
        IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top (hf.evalEqZero hg)) fun k => ?_⟩,
    fun a f hf => IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top hf) fun k => ?_, fun f hf => ?_, fun f hf =>
        dif_neg hf⟩
  · erw [sp (hf.evalEqZero hg) fun p => p.1 * p.2, mul_assoc, sp (hf.evalEqZero hg) Prod.snd, mul_smul_comm,
      sp (hf.evalEqZero hg) Prod.fst, smul_smul, mul_comm k.2]
  · erw [sp (hf.evalEqZero hg) fun p => p.1 + p.2, add_mul, sp (hf.evalEqZero hg) Prod.fst, sp (hf.evalEqZero hg)
      Prod.snd, add_smul]
  · erw [sp hf (a • ·), smul_mul_assoc, sp hf fun c => c, smul_smul, smul_eq_mul]
  have hN := (hf.measurableGtENNReal 0).compl
  have cut : ∀ k, e (f ⁻¹' {0})ᶜ * e (f ⁻¹' {k}) = if k = 0 then 0 else e (f ⁻¹' {k}) := fun k => by
    rw [← inter _ _ hN (hf.measurableGtENNReal k)]
    split_ifs with h
    · rw [h, Set.compl_inter_self]
      exact botIff.1 ((image _ .empty).trans C.cellEqBot)
    · rw [Set.inter_eq_right.2 ((Set.disjoint_singleton.2 h).preimage f).subset_compl_right]
  have s := sp hf fun c => c
  have h1 : F f = e (f ⁻¹' {0})ᶜ * F f := IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top hf) fun k => by
    rw [s, mul_assoc, s, mul_smul_comm, cut]
    split_ifs with h <;> simp [h]
  have h2 : e (f ⁻¹' {0})ᶜ = F f * F fun x => (f x)⁻¹ := IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 (top hf) fun k
      => by
    rw [cut, mul_assoc, sp hf fun c => c⁻¹, mul_smul_comm, s, smul_smul]
    split_ifs with h <;> simp [h]
  exact le_antisymm (h1 ▸ (mulBoundInProof_24 _ _).trans (image _ hN).le) ((image _ hN).ge.trans (h2 ▸
      mulBoundInProof_24 _ _))
def addIdentity_57 (f : X → K) : mvPolynomialMatrix M := (valueEqZero_317 C).choose f
variable {C} {f g : X → K}
theorem addIdentityEqOne : addIdentity_57 C 1 = 1 := by
  exact (valueEqZero_317 C).choose_spec.1
theorem addIdentityIdentity (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : addIdentity_57 C (f * g) = addIdentity_57 C f * addIdentity_57 C g := by
  exact ((valueEqZero_317 C).choose_spec.2.1 f g hf hg).1
theorem addIdentity_89 (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : addIdentity_57 C (f + g) = addIdentity_57 C f + addIdentity_57 C g := by
  exact ((valueEqZero_317 C).choose_spec.2.1 f g hf hg).2
theorem cellEq (a : K) (hf : MeasurableSetRangeCountableCellData f) : addIdentity_57 C (a • f) = a • addIdentity_57 C f := by
  exact (valueEqZero_317 C).choose_spec.2.2.1 a f hf
theorem cellIdentity_8 (hf : MeasurableSetRangeCountableCellData f) : integrableGtNorm (addIdentity_57 C f) = C.cell {x | f x ≠ 0} := by
  exact (valueEqZero_317 C).choose_spec.2.2.2.1 f hf
private theorem valueEqZero_616 (hf : ¬ MeasurableSetRangeCountableCellData f) : addIdentity_57 C f = 0 := by
  exact (valueEqZero_317 C).choose_spec.2.2.2.2 f hf
private theorem pEqQ_25 {p q : mvPolynomialMatrix M} (hq : q * q = q) (h₁ : integrableGtNorm p = integrableGtNorm q) (h₂ : integrableGtNorm (1 - p) = integrableGtNorm (1
    - q)) :
    p = q := by
  have a := (mulIff hq).1 h₁.le
  have b := (mulIff (IsIdempotentElem.one_sub hq)).1 h₂.le
  rw [sub_mul, one_mul, mul_sub, mul_one, a] at b
  exact (sub_eq_zero.1 (sub_eq_self.1 b)).symm
theorem subEqReal (hf : MeasurableSetRangeCountableCellData f) (hg : MeasurableSetRangeCountableCellData g) : FiniteMassSubmoduleSystem.finrankLeMinpoly (addIdentity_57 C f - addIdentity_57 C g) = C.ν.real {x | f
    x ≠ g x} := by
  have hfg : MeasurableSetRangeCountableCellData (f - g) := (hf.map₂ hg (· - ·)).of_eqImpl rfl
  rw [show addIdentity_57 C f - addIdentity_57 C g = addIdentity_57 C (f - g) by rw [sub_eq_iff_eq_add, ← addIdentity_89 hfg hg,
                                                             sub_add_cancel], ← stabEq,
    cellIdentity_8 hfg, ← FiniteMassSubmoduleSystem.subCardEq, C.hCellEqReal {x | (f - g) x ≠ 0} (hfg.measurableSetInProof_14 {0}ᶜ)]
  simp [sub_eq_zero]
section cellInProof_8
variable {E E' : Set X}
private theorem indicatorIdentity_18 (hE : MeasurableSet E) (hEImpl : MeasurableSet E') :
    addIdentity_57 C (E.indicator (1 : X → K)) * addIdentity_57 C (E'.indicator 1) = addIdentity_57 C ((E ∩ E').indicator 1) := by
  rw [← addIdentityIdentity (.indicatorInProof hE) (.indicatorInProof hEImpl), Set.inter_indicator_one]
private theorem indicatorIdentity_26 (hE : MeasurableSet E) :
    addIdentity_57 C (E.indicator (1 : X → K)) * addIdentity_57 C (E.indicator 1) = addIdentity_57 C (E.indicator 1) := by
  rw [indicatorIdentity_18 hE hE, Set.inter_self]
private theorem indicatorIdentity_21 (hE : MeasurableSet E) :
    1 - addIdentity_57 C (E.indicator (1 : X → K)) = addIdentity_57 C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← addIdentity_89 (.indicatorInProof hE.compl) (.indicatorInProof hE),
      Set.indicator_compl_add_self, addIdentityEqOne]
private theorem cellIdentity_11 (hE : MeasurableSet E) : integrableGtNorm (addIdentity_57 C (E.indicator (1 : X → K))) = C.cell E
    := by
  rw [cellIdentity_8 (.indicatorInProof hE)]
  congr 1; ext x
  by_cases hx : x ∈ E <;> simp [hx]
private theorem indicatorIdentity_23 (hf : MeasurableSetRangeCountableCellData f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    addIdentity_57 C f * addIdentity_57 C (E.indicator 1) = k • addIdentity_57 C (E.indicator 1) := by
  rw [← addIdentityIdentity hf (.indicatorInProof hE), ← cellEq _ (.indicatorInProof hE)]
  congr 1; funext x
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem uEqV_11 {β : Type} {q : X → β} (hq : MeasurableSetRangeCountableCellData q) {u v : mvPolynomialMatrix M}
    (h : ∀ k, u * addIdentity_57 C ((q ⁻¹' {k}).indicator 1) = v * addIdentity_57 C ((q ⁻¹' {k}).indicator 1)) : u = v
        := by
  exact IUnionIicEqIioOfLtOfTendstoSumTheory.uEqV_3 ((iSup_congr fun k => cellIdentity_11 (hq.measurableGtENNReal k)).trans
    (IUnionIicEqIioOfLtOfTendstoSumTheory.cellEqTop C hq.measurableGtENNReal hq.logLeFinrank)) h
end cellInProof_8

private theorem tBound_11 (hf : MeasurableSetRangeCountableCellData f) {S T : M.Sub Unit}
    (h : ∀ k, S.subInProof_3 (addIdentity_57 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.subInProof_3 (addIdentity_57 C f) ≤ T := by
  obtain ⟨u, hu, lim⟩ := existsLimSig C (fun E F hE hF => (indicatorIdentity_18 hE hF).symm) (fun _ h => cellIdentity_11
      h) hf
  obtain rfl : u = addIdentity_57 C f := uEqV_11 hf fun k => by
    rw [hu k _ (hf.measurableGtENNReal k) fun _ => id, indicatorIdentity_23 hf (hf.measurableGtENNReal k) fun _ => id]
  exact IUnionIicEqIioOfLtOfTendstoSumTheory.tBound_5 (lim.congr fun s => by rw [← FiniteMassSubmoduleSystem.subBoundSubmoduleSystemEq, neg_sub]) fun s =>
    SubmoduleSystem.Sub.sumLeB fun k _ => (SubmoduleSystem.Sub.smulMemLe k _ S).trans (h k)
private theorem iffMeasurableSetStab {S : M.Sub Unit} :
    C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → Stab (addIdentity_57 C (E.indicator 1)) S := by
  obtain ⟨e, univ, -, union, image, comapBound⟩ := FiniteMassSubmoduleSystem.submoduleSystemLeS C
  rw [comapBound S]
  refine forall₂_congr fun E hE => iff_of_eq (congrArg (fun φ => SubmoduleSystem.Sub.subInProof_3 φ S ≤ S) (pEqQ_25
      (indicatorIdentity_26 hE) ?_ ?_))
  · rw [cellIdentity_11 hE]
    exact image E hE
  · rw [indicatorIdentity_21 hE, cellIdentity_11 hE.compl, ← univ, ← Set.union_compl_self E, union _ _ hE hE.compl
      disjoint_compl_right,
      add_sub_cancel_left]
    exact image _ hE.compl
theorem stabInProof_11 {S : M.Sub Unit} (hS : C.MeasurableSetCellCondition S) (f : X → K) : Stab (addIdentity_57 C f) S := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · exact tBound_11 hf fun k => iffMeasurableSetStab.1 hS _ (hf.measurableGtENNReal k)
  · exact valueEqZero_616 hf ▸ Stab.aevalIff S
theorem measurableSetStab {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (addIdentity_57 C (E.indicator 1))
    S) : C.MeasurableSetCellCondition S := by
  exact iffMeasurableSetStab.2 h
private theorem commuteInProof_33 {φ : mvPolynomialMatrix M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (addIdentity_57 C f) φ := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · refine uEqV_11 (C := C) hf fun k => ?_
    have hk := hf.measurableGtENNReal k
    have c : Commute (addIdentity_57 C ((f ⁻¹' {k}).indicator 1)) φ := IUnionIicEqIioOfLtOfTendstoSumTheory.commuteInProof_8
        (indicatorIdentity_26 hk)
      (by rw [cellIdentity_11 hk]; exact h _ hk) (by rw [indicatorIdentity_21 hk, cellIdentity_11 hk.compl]; exact h _
                                                      hk.compl)
    rw [mul_assoc, ← c.eq, ← mul_assoc, indicatorIdentity_23 hf hk fun _ => id, mul_assoc φ,
      indicatorIdentity_23 hf hk fun _ => id, smul_mul_assoc, mul_smul_comm, c.eq]
  · exact valueEqZero_616 hf ▸ Commute.zero_left φ
private theorem idemMeasurableSetEq (ψ : mvPolynomialMatrix M →ₐ[K] mvPolynomialMatrix M') {C' : MeasurableSpaceMeasureFinCellData Y (M'.Sub Unit)} {h : Y → X} (hh :
    Measurable h)
    (cell : ∀ E, MeasurableSet E → integrableGtNorm (ψ (addIdentity_57 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf :
        MeasurableSetRangeCountableCellData f) :
    ψ (addIdentity_57 C f) = addIdentity_57 C' (f ∘ h) := by
  have ind : ∀ E, MeasurableSet E → ψ (addIdentity_57 C (E.indicator 1)) = addIdentity_57 C' ((h ⁻¹' E).indicator 1) :=
      fun E hE =>
    pEqQ_25 (indicatorIdentity_26 (hh hE)) (by rw [cell E hE, cellIdentity_11 (hh hE)]) (by
      rw [indicatorIdentity_21 (hh hE), cellIdentity_11 (hh hE).compl, ← Set.preimage_compl, ← cell _ hE.compl, ←
          indicatorIdentity_21 hE,
        map_sub, map_one])
  refine uEqV_11 (C := C') (hf.comp hh) fun k => ?_
  erw [← ind _ (hf.measurableGtENNReal k)]
  rw [← map_mul,
    indicatorIdentity_23 hf (hf.measurableGtENNReal k) fun _ => id, map_smul, ind _ (hf.measurableGtENNReal k),
    indicatorIdentity_23 (hf.comp hh) (hh (hf.measurableGtENNReal k)) fun _ => id]
theorem measurableSpaceGenerateFrom {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurableGtENNReal : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, LocSubmoduleCondition_2 (addIdentity_57 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : LocSubmoduleCondition_2 (addIdentity_57 C f) x y c := by
  have hle := MeasurableSpace.generateFrom_le measurableGtENNReal
  refine fun a => tBound_11 ⟨fun k => hle _ (hf' k), hf⟩ fun k => ?_
  choose A hA lt using fun n : ℕ => exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα :=
      .generateFrom 𝒜)
    (μ := C.ν.trim hle) ring ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
        univ, by simp⟩ rfl
    (hf' k) (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
  refine IUnionIicEqIioOfLtOfTendstoSumTheory.tBound_5 (squeeze_zero
    (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) fun n => h
        _ (hA n) a
  rw [subEqReal (.indicatorInProof (hle _ (hf' k))) (.indicatorInProof (measurableGtENNReal _ (hA n)))]
  refine (measureReal_mono (μ := C.ν) (show _ ⊆ symmDiff (A n) _ from fun z hz => ?_)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((trim_measurableSet_eq hle
      ((MeasurableSpace.measurableSet_generateFrom (hA n)).symmDiff (hf' k))).symm.trans_lt (lt
          n)).le)
  by_cases h1 : z ∈ f ⁻¹' {k} <;> by_cases h2 : z ∈ A n <;> simp [Set.mem_symmDiff, h1, h2] at hz ⊢
end Cell

@[ext] structure MatrixZModCondition (M : FiniteMassSubmoduleSystem.{0} K) where
  up : M.F
  totalDegreeIffEval : M.F
  topInProof : L2Filtration.IsOpposite up totalDegreeIffEval

namespace MatrixZModCondition
variable (n m : MatrixZModCondition M)
def existsCharZeroIsAlgClosed : MatrixZModCondition M := ⟨n.totalDegreeIffEval, n.up, n.topInProof.symm⟩
abbrev MeasurableSetCellCondition (S : M.Sub Unit) : Prop := L2Filtration.PairingsCancelAt n.up n.totalDegreeIffEval S
abbrev DifferentiableOnIccCondition (x : M.F) : Prop := L2Filtration.PairingsCancelOnSteps n.up n.totalDegreeIffEval x
theorem cellIff : ∃ C : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit), C.ν = n.up.rankMeasure ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.totalDegreeIffEval.step a) ∧
    ∀ S, C.MeasurableSetCellCondition S ↔ n.MeasurableSetCellCondition S := by
  have comm : L2Filtration.TopComapBoundConstData (fun _ : Unit => n.up) fun _ => n.totalDegreeIffEval :=
    ⟨fun _ => n.topInProof, fun _ _ => ⟨n.topInProof.constSmul, n.topInProof.constSmulConst⟩⟩
  obtain ⟨C₀, cell, comapBound⟩ := comm.cellIff
  let C := C₀.comapSubmodule (fun p => p ()) (measurable_pi_apply ())
  have law : C.ν = n.up.rankMeasure :=
    (L2Filtration.measureExtOfIciEq n.up fun a => by rw [← (cell () a).1]; exact (C.hCellEqReal _
                                       measurableSet_Ici).symm).symm
  have mem : MemLp (fun a : ℝ => a) 2 C.ν := by rw [law]; exact L2Filtration.memLpInProof n.up
  refine ⟨C, law, fun a => ⟨(cell () a).1, (congrArg C₀.cell (Set.ext fun _ => le_neg.symm)).trans
      (cell () a).2⟩,
    fun S => ⟨fun h => ?_, fun h E hE => comapBound S (fun _ => h) _ (measurable_pi_apply () hE)⟩⟩
  have k := (C.sEqStep_2 S).1 h (mem.toLp _)
  rwa [L2Filtration.ext (funext fun a => (C.subMembershipEqCell _ measurable_id mem.coeFn_toLp a).trans (cell () a).1),
    L2Filtration.ext (funext fun a => (C.subMembershipEqCell _ measurable_id.neg ((Lp.coeFn_neg _).trans
        mem.coeFn_toLp.neg) a).trans
      (cell () a).2)] at k
def framePre : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit) := n.cellIff.choose
private theorem framePreEqStep (a : ℝ) : n.framePre.cell (Set.Ici a) = n.up.step a := by
  exact (n.cellIff.choose_spec.2.1 a).1
private theorem framePreEqStep_2 (a : ℝ) : n.framePre.cell (Set.Iic (-a)) = n.totalDegreeIffEval.step a := by
  exact (n.cellIff.choose_spec.2.1 a).2
private theorem framePreEqStep_3 (a : ℝ) : n.framePre.cell (Set.Iic a) = n.totalDegreeIffEval.step (-a) := by
  simpa using n.framePreEqStep_2 (-a)
private theorem framePreIff_3 {S : M.Sub Unit} : n.framePre.MeasurableSetCellCondition S ↔ n.MeasurableSetCellCondition S := by
  exact n.cellIff.choose_spec.2.2 S
private theorem framePreEqCell {C : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (totalDegreeIffEval : ∀ a, C.cell (Set.Iic a) = n.totalDegreeIffEval.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) :
             n.framePre.cell E = C.cell E := by
  exact IUnionIicEqIioOfLtOfTendstoSumTheory.cellIdentity_6 (fun a => (n.framePreEqStep a).trans (up a).symm)
    (fun a => (n.framePreEqStep_3 a).trans (totalDegreeIffEval a).symm) hE
def instMulIdentityCard (f : ℝ → K) : mvPolynomialMatrix M := addIdentity_57 n.framePre f
def CommuteIsHomogeneousCondition (φ : mvPolynomialMatrix M) : Prop := ∀ f, Commute (n.instMulIdentityCard f) φ
def map {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (n : MatrixZModCondition M) : MatrixZModCondition M' :=
  ⟨isHomogeneousInProof h n.up, isHomogeneousInProof h n.totalDegreeIffEval, FiniteMassSubmoduleSystem.coneInProof_5 _ _ n.topInProof⟩
theorem measurableIdCellIdentityEq {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (f : ℝ → K) :
    appIdentitySub Φ (n.instMulIdentityCard f) = (n.map h).instMulIdentityCard f := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · refine idemMeasurableSetEq (appIdentitySub Φ) measurable_id (fun E hE => ?_) hf
    rw [integrableGtNorm, ← Φ.appEqTop, ← appIdentity_20, ← integrableGtNorm, cellIdentity_11 hE]
    exact ((n.map h).framePreEqCell (C := n.framePre.tagInProof (Φ.app Unit) (h Unit)) (fun a => congrArg _
        (n.framePreEqStep a))
      (fun a => congrArg _ (n.framePreEqStep_3 a)) hE).symm
  · simp only [instMulIdentityCard, valueEqZero_616 hf, map_zero]
theorem measurableNegFramePreGt (f : ℝ → K) : n.existsCharZeroIsAlgClosed.instMulIdentityCard f = n.instMulIdentityCard fun a => f (-a) := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · exact idemMeasurableSetEq (AlgHom.id K (mvPolynomialMatrix M)) measurable_neg (fun E hE => (cellIdentity_11 hE).trans <|
      n.existsCharZeroIsAlgClosed.framePreEqCell (C := n.framePre.comapSubmodule _ measurable_neg)
      (fun a => (congrArg n.framePre.cell (Set.neg_Ici a)).trans (n.framePreEqStep_2 a))
      (fun a => (congrArg n.framePre.cell (Set.neg_Iic a)).trans (n.framePreEqStep _)) hE) hf
  · rw [instMulIdentityCard, instMulIdentityCard, valueEqZero_616 hf, valueEqZero_616 fun h => hf (by simpa [Function.comp_def] using h.comp
                                                                                                       measurable_neg)]
theorem iciEqStep (a : ℝ) : integrableGtNorm (n.instMulIdentityCard ((Set.Ici a).indicator 1)) = n.up.step a := by
  exact (cellIdentity_11 measurableSet_Ici).trans (n.framePreEqStep a)
theorem iicEqStep (a : ℝ) : integrableGtNorm (n.instMulIdentityCard ((Set.Iic (-a)).indicator 1)) = n.totalDegreeIffEval.step a := by
  exact (cellIdentity_11 measurableSet_Iic).trans (n.framePreEqStep_2 a)
variable {n m}
theorem stabInProof {S : M.Sub Unit} (h : n.MeasurableSetCellCondition S) (f : ℝ → K) : Stab (n.instMulIdentityCard f) S := by
  exact stabInProof_11 (n.framePreIff_3.2 h) f
theorem stabIff {φ : mvPolynomialMatrix M} : n.CommuteIsHomogeneousCondition φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.totalDegreeIffEval.step a) :=
    by
  refine ⟨fun h => ⟨fun a => n.iciEqStep a ▸ IUnionIicEqIioOfLtOfTendstoSumTheory.stabInProof_15 (h _),
    fun a => n.iicEqStep a ▸ IUnionIicEqIioOfLtOfTendstoSumTheory.stabInProof_15 (h _)⟩, fun h f =>
    commuteInProof_33 (fun E hE => IUnionIicEqIioOfLtOfTendstoSumTheory.stabCell n.framePre (fun a => ?_) (fun a => ?_) hE) f⟩
  · exact n.framePreEqStep a ▸ h.1 a
  · exact n.framePreEqStep_3 a ▸ h.2 _
theorem topStabIff (h : n.DifferentiableOnIccCondition m.up) (h' : n.DifferentiableOnIccCondition m.totalDegreeIffEval) (f : ℝ → K) : n.CommuteIsHomogeneousCondition (m.instMulIdentityCard f) := by
  have k := m.topInProof.matrixNonposMatrixIdentity_2 n.topInProof h h'
  exact stabIff.2 ⟨fun a => stabInProof (n := m) (k.1 a) f, fun a => stabInProof (n := m) (k.2 a) f⟩
theorem CommuteIsHomogeneousCondition.mul {φ ψ : mvPolynomialMatrix M} (h : n.CommuteIsHomogeneousCondition φ) (h' : n.CommuteIsHomogeneousCondition ψ) : n.CommuteIsHomogeneousCondition (φ * ψ) := by
  exact fun f => (h f).mul_right (h' f)
theorem CommuteIsHomogeneousCondition.fderivIdentity {u : (mvPolynomialMatrix M)ˣ} (h : n.CommuteIsHomogeneousCondition u.1) : n.CommuteIsHomogeneousCondition u⁻¹.1 := by
  exact fun f => (h f).units_inv_right
theorem CommuteIsHomogeneousCondition.appInProof_2 {φ : mvPolynomialMatrix M} (h : n.CommuteIsHomogeneousCondition φ) {S : M.Sub Unit} (hS : n.MeasurableSetCellCondition S) : n.MeasurableSetCellCondition
    (S.subInProof_3 φ) := by
  refine n.framePreIff_3.1 (measurableSetStab fun E hE => ?_)
  rw [Stab, ← SubmoduleSystem.Sub.mulIdentity_15]
  erw [(h (E.indicator 1)).eq]
  rw [SubmoduleSystem.Sub.mulIdentity_15]
  exact SubmoduleSystem.Sub.monotoneLLe φ (iffMeasurableSetStab.1 (n.framePreIff_3.2 hS) E hE)
theorem CommuteIsHomogeneousCondition.comapBound {u : (mvPolynomialMatrix M)ˣ} (h : n.CommuteIsHomogeneousCondition u.1) {x : M.F} (hx : n.DifferentiableOnIccCondition x) : n.DifferentiableOnIccCondition (subgroupSub u •
    x) := by
  exact fun a => h.appInProof_2 (hx a)
theorem _root_.ArithmeticProofFramework.PrimePowerModules.subgroupSubEqX {u : (mvPolynomialMatrix M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) :
    subgroupSub u • x = x := by
  exact L2Filtration.ext (funext fun a => by rw [subgroupSubEqStep, ← stepIdentity_6, xIdentity_29 h])
variable (n)
def _root_.ArithmeticProofFramework.PrimePowerModules.coeffFinsuppMeasurableId (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem coeffFinsuppMeasurableId_2 (p D : ℕ) : MeasurableSetRangeCountableCellData (coeffFinsuppMeasurableId p D) := by
  exact .coeffFinsupp (measurable_id.mul_const _).floor
theorem powIdentity_369 (p D : ℕ) (s t : Kˣ) : (n.instMulIdentityCard fun a => ((s * t : Kˣ) : K) ^ coeffFinsuppMeasurableId p D a) =
    (n.instMulIdentityCard fun a => (s : K) ^ coeffFinsuppMeasurableId p D a) * n.instMulIdentityCard fun a => (t : K) ^ coeffFinsuppMeasurableId p D a := by
  have hs : ∀ u : Kˣ, MeasurableSetRangeCountableCellData fun a => (u : K) ^ coeffFinsuppMeasurableId p D a := fun u => ((coeffFinsuppMeasurableId_2 p D).map fun i =>
      (u : K) ^ i).of_eqImpl rfl
  simp only [instMulIdentityCard, Units.val_mul, mul_zpow]
  exact addIdentityIdentity (hs s) (hs t)
theorem powEqOne_11 (p D : ℕ) : (n.instMulIdentityCard fun a => ((1 : Kˣ) : K) ^ coeffFinsuppMeasurableId p D a) = 1 := by
  simp only [Units.val_one, one_zpow]
  exact addIdentityEqOne
def tor (p D : ℕ) : Kˣ →* (mvPolynomialMatrix M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.instMulIdentityCard fun a => (t : K) ^ coeffFinsuppMeasurableId p D a
    map_one' := n.powEqOne_11 p D
    map_mul' := n.powIdentity_369 p D }
theorem torEqPow (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.instMulIdentityCard fun a => (t : K) ^ coeffFinsuppMeasurableId p D a := rfl
def degreeOfEqMinpoly (p D : ℕ) (i : ℤ) : mvPolynomialMatrix M := n.instMulIdentityCard ({a | coeffFinsuppMeasurableId p D a = i}.indicator 1)
private theorem iciIdentity_8 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    coeffFinsuppMeasurableId p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := by
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)) D
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, coeffFinsuppMeasurableId, Int.le_floor, div_le_iff₀ pos]
private theorem framePreIdentity_3 (p D : ℕ) (i : ℤ) : integrableGtNorm (n.degreeOfEqMinpoly p D i) = n.framePre.cell (coeffFinsuppMeasurableId p D ⁻¹' {i}) := by
  exact cellIdentity_11 ((coeffFinsuppMeasurableId_2 p D).measurableGtENNReal i)
private theorem summableGtPow_10 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteMassSubmoduleSystem.rank (integrableGtNorm (n.degreeOfEqMinpoly p D i)) := by
  have hs := coeffFinsuppMeasurableId_2 p D
  refine (L2Filtration.summableGtStep n.up (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp))
      D))).congr fun i => ?_
  rw [← FiniteMassSubmoduleSystem.subCardEq, framePreIdentity_3, show coeffFinsuppMeasurableId p D ⁻¹' {i} = coeffFinsuppMeasurableId p D ⁻¹' Set.Ici i \ coeffFinsuppMeasurableId p D ⁻¹' Set.Ici
      (i + 1) by
      ext; simp; omega,
    n.framePre.hCellEqReal _ ((hs.measurableSetInProof_14 _).diff (hs.measurableSetInProof_14 _)),
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (hs.measurableSetInProof_14 _),
    ← n.framePre.hCellEqReal _ (hs.measurableSetInProof_14 _), ← n.framePre.hCellEqReal _ (hs.measurableSetInProof_14 _), iciIdentity_8 hp,
    iciIdentity_8 hp, n.framePreEqStep, n.framePreEqStep, div_eq_mul_inv, div_eq_mul_inv]
theorem existsStepStab {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G.π i = n.degreeOfEqMinpoly p D i) ∧
    (∀ φ : ℤ → K, G.instMulIdentityCard φ = n.instMulIdentityCard fun a => φ (coeffFinsuppMeasurableId p D a)) ∧ (∀ i : ℤ, G.oneLeFinrank i = n.up.step (i / (p :
        ℝ) ^ D)) ∧
    ∀ i : ℤ, G.valuationStrictBound_2 i = ⨆ b > -(i / (p : ℝ) ^ D), n.totalDegreeIffEval.step b := by
  have hs := coeffFinsuppMeasurableId_2 p D
  have sup : ∀ T, ⨆ l ∈ T, integrableGtNorm (n.degreeOfEqMinpoly p D l) = n.framePre.cell (coeffFinsuppMeasurableId p D ⁻¹' T) := fun T =>
    (iSup_congr fun l => iSup_congr fun _ => n.framePreIdentity_3 p D l).trans
      (IUnionIicEqIioOfLtOfTendstoSumTheory.cellIdentity_4 n.framePre hs.measurableGtENNReal hs.logLeFinrank T).symm
  let G : SubalgebraEndIdemSupportIdentityData_2 M := ⟨n.degreeOfEqMinpoly p D, fun i => indicatorIdentity_26 (hs.measurableGtENNReal i), fun i j hij =>
    by erw [← botIff, indicatorIdentity_18 (hs.measurableGtENNReal i) (hs.measurableGtENNReal j), cellIdentity_11 ((hs.measurableGtENNReal i).inter (hs.measurableGtENNReal j)),
      ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.framePre.cellEqBot],
    (iSup_congr fun i => n.framePreIdentity_3 p D i).trans (IUnionIicEqIioOfLtOfTendstoSumTheory.cellEqTop n.framePre hs.measurableGtENNReal hs.logLeFinrank),
    n.summableGtPow_10 hp D⟩
  refine ⟨G, fun _ => rfl, fun φ => G.fEqG fun i => (G.mulIdentity_39 φ i).trans
    (indicatorIdentity_23 (hs.map φ) (hs.measurableGtENNReal i) fun a ha => congrArg φ (show coeffFinsuppMeasurableId p D a = i from
        ha)).symm, fun i => (sup (Set.Ici i)).trans ?_,
    fun i => (sup (Set.Iio i)).trans ?_⟩
  · rw [iciIdentity_8 hp, n.framePreEqStep]
  · rw [← Set.compl_Ici, Set.preimage_compl, iciIdentity_8 hp, Set.compl_Ici]
    exact (IUnionIicEqIioOfLtOfTendstoSumTheory.cellIdentity_5 n.framePre _).trans (iSup_congr fun b => iSup_congr fun _ =>
        n.framePreEqStep_2 b)
theorem unitsEqTor {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (appIdentitySub Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := by
  exact Units.ext (n.measurableIdCellIdentityEq h _)
end MatrixZModCondition

structure SubMeasurableMemCellData (C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurableGtENNReal : Measurable h
  mem : MemLp h 2 C.ν
def subMembershipMem {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {h : X → ℝ} (hh : SubMeasurableMemCellData C h) : MatrixZModCondition M :=
  ⟨C.subMembership (hh.mem.toLp h), C.subMembership (-hh.mem.toLp h), C.subMembership_10 _⟩
section
variable {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {h : X → ℝ} (hh : SubMeasurableMemCellData C h)
private theorem stepEqCell_2 (a : ℝ) : (subMembershipMem hh).up.step a = C.cell {x | a ≤ h x} := by
  exact C.subMembershipEqCell _ hh.measurableGtENNReal hh.mem.coeFn_toLp a
private theorem stepEqCell_3 (a : ℝ) : (subMembershipMem hh).totalDegreeIffEval.step a = C.cell {x | a ≤ -h x} := by
  exact C.subMembershipEqCell _ hh.measurableGtENNReal.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem comapSubmoduleCellEq {f : ℝ → K} (hf : MeasurableSetRangeCountableCellData f) : (subMembershipMem hh).instMulIdentityCard f = addIdentity_57 C (f ∘ h) := by
  refine idemMeasurableSetEq (AlgHom.id K (mvPolynomialMatrix M)) hh.measurableGtENNReal (fun E hE => (cellIdentity_11 hE).trans <| (subMembershipMem hh).framePreEqCell
    (C := C.comapSubmodule h hh.measurableGtENNReal) (fun a => (stepEqCell_2 hh a).symm) (fun a => ?_) hE) hf
  exact (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (stepEqCell_3 hh (-a)).symm
theorem nIdentity_8 {n : MatrixZModCondition M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.totalDegreeIffEval.step a) : subMembershipMem hh = n := by
  exact MatrixZModCondition.ext (L2Filtration.ext (funext fun a => (stepEqCell_2 hh a).trans (h₁ a)))
    (L2Filtration.ext (funext fun a => (stepEqCell_3 hh a).trans (h₂ a)))
end

end ArithmeticProofFramework.PrimePowerModules
