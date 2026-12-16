module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.UnivLeAdd

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IUnionIicEqIioOfLtOfTendstoSumTheory
open ArithmeticProofFramework.ResidueGeometry

section PlaceSumIdentityCondition
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem rangeIdentity_100 (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp

theorem measurableSetInProof_9 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [rangeIdentity_100 f T]
  exact .iUnion fun k => hm k.1

theorem summableGtReal (ν : Measure X) [IsFiniteMeasure ν]
    (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) := by
  refine summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
  rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
  exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData X L)

theorem cellBound_3 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F :=
  C.cellBound hE hF h.eventuallyLE

theorem cellIdentity_12 {J : Type} [Countable J] {E : J → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  cases isEmpty_or_nonempty J
  · simp [C.cellEqBot]
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  rw [← hg.iUnion_comp E, ← hg.iSup_comp fun j => C.cell (E j)]
  exact C.cellIdentity_2 fun n => hE (g n)

theorem cellIdentity_4 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  refine le_antisymm ?_ (iSup₂_le fun k hk => cellBound_3 C (hm k) (measurableSetInProof_9 hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [rangeIdentity_100 f T, cellIdentity_12 C fun k : ↥(T ∩ Set.range f) => hm k.1]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem cellEqTop (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.hCellEqTop] using (cellIdentity_4 C hm hc Set.univ).symm

theorem tendstoGtCell (hm : ∀ k, MeasurableSet (f ⁻¹' {k}))
    (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have hs := fun s : Finset β => measurableSetInProof_9 hm hc (s : Set β)
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t hst =>
    cellBound_3 C (hs s) (hs t) (Set.preimage_mono (Finset.coe_subset.2 hst))
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = ⊤ :=
    top_unique ((cellEqTop C hm hc).ge.trans (iSup_le fun k => le_iSup_of_le {k} (by simp)))
  have lim := (CompleteRankLattice.tendstoGtAtTop_7 mono).const_sub (val (⊤ : L))
  rw [top, sub_self] at lim
  refine lim.congr fun s => ?_
  rw [C.hCellEqReal _ (hs s).compl, measureReal_compl (hs s), ← C.hCellEqReal _ (hs s),
    ← C.hCellEqReal _ .univ, C.hCellEqTop]
end PlaceSumIdentityCondition

theorem genMeasurableSpace {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have g := borel_eq_generateFrom_Ici ℝ
  refine (MeasurableSpace.generateFrom_induction _ (fun s _ => P s ∧ P sᶜ) ?_ ?_ ?_ ?_ E
    (g.le E hE)).1
  · rintro _ ⟨a, rfl⟩ -
    obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
    refine ⟨Ici a, ?_⟩
    rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht]
    exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic (u n)
  · exact ⟨empty, by simpa using univ⟩
  · exact fun t _ h => ⟨h.2, by simpa using h.1⟩
  · refine fun s hs h => ⟨iUnion s (fun n => g.ge _ (hs n)) fun n => (h n).1, ?_⟩
    rw [Set.compl_iUnion]
    exact iInter _ (fun n => (g.ge _ (hs n)).compl) fun n => (h n).2

section Line
variable {L : Type*} [CompleteRankLattice L]

theorem cellIdentity_6 {C C' : MeasurableSpaceMeasureFinCellData ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E := by
  refine genMeasurableSpace (P := fun E => C.cell E = C'.cell E) Ici Iic
    (by rw [C.cellEqBot, C'.cellEqBot]) (by rw [C.hCellEqTop, C'.hCellEqTop])
    (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cellIdentity_2 hE, C'.cellIdentity_2 hE]; exact iSup_congr h
  · rw [C.cellIdentity hE, C'.cellIdentity hE]; exact iInf_congr h

theorem cellIdentity_5 (C : MeasurableSpaceMeasureFinCellData ℝ L) (a : ℝ) :
    C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
  refine le_antisymm ?_ (iSup₂_le fun b hb => cellBound_3 C measurableSet_Iic measurableSet_Iio
    fun x hx => Set.mem_Iio.2 (lt_of_le_of_lt hx (by linarith)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht, C.cellIdentity_2 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (by linarith [hlt n]) (by simp)
end Line

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {e φ : M.toSubmoduleSystem.subalgebraEnd}

theorem leAntisymmSubmoduleSystemEq {a : K} (ha : a ≠ 0) (φ : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (a • φ) = integrableGtNorm φ := by
  refine le_antisymm (SubmoduleSystem.Sub.smulMemLe a φ (⊤ : M.Sub Unit)) ?_
  have h := SubmoduleSystem.Sub.smulMemLe a⁻¹ (a • φ) (⊤ : M.Sub Unit)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h

theorem uEqV_3 {J : Type} {π : J → M.toSubmoduleSystem.subalgebraEnd} (top : ⨆ j, integrableGtNorm (π j) = ⊤)
    {u v : M.toSubmoduleSystem.subalgebraEnd}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← botIff, integrableGtNorm, ← top, FiniteMassSubmoduleSystem.subIdentity_11]
  simp [← mulIdentity_48, sub_mul, h, botIff]

theorem tBound_5 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → M.toSubmoduleSystem.subalgebraEnd} (lim : Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (φ - ψ n)) l (𝓝 0))
    (h : ∀ n, S.subInProof_3 (ψ n) ≤ T) : S.subInProof_3 φ ≤ T := by
  refine FiniteMassSubmoduleSystem.aLeB_4 (T := fun n => integrableGtNorm (φ - ψ n)) (by simpa only [stabEq] using lim)
    (.of_forall fun n => (add_sub_cancel (ψ n) φ ▸ SubmoduleSystem.Sub.addBound_11 (ψ n) (φ - ψ n) S).trans
      (sup_le_sup (h n) (submoduleSystemSubLe _ _)))

theorem commuteInProof_8 (he : e * e = e) (h₁ : Stab φ (integrableGtNorm e)) (h₂ : Stab φ (integrableGtNorm (1 - e))) :
    Commute e φ := by
  have a := (mulIff he).1 ((mulIdentity_48 φ e).trans_le h₁)
  have b := (mulIff (IsIdempotentElem.one_sub he)).1 ((mulIdentity_48 φ (1 - e)).trans_le h₂)
  calc e * φ = e * (φ * e) + (φ * (1 - e) - (1 - e) * (φ * (1 - e))) := by noncomm_ring
    _ = φ * e := by rw [b, sub_self, add_zero, a]

theorem stabInProof_15 (h : Commute e φ) : Stab φ (integrableGtNorm e) := by
  show (integrableGtNorm e).subInProof_3 φ ≤ integrableGtNorm e
  rw [← mulIdentity_48, ← h.eq]
  exact mulBoundInProof_24 e φ

theorem stabCell (C : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) :
    Stab φ (C.cell E) := by
  refine genMeasurableSpace (P := fun E => Stab φ (C.cell E)) Ici Iic
    (by rw [Stab, C.cellEqBot]; exact (SubmoduleSystem.Sub.subEqBot_5 φ).le)
    (by rw [Stab, C.hCellEqTop]; exact le_top)
    (fun E hE h => by rw [Stab, C.cellIdentity_2 hE, FiniteMassSubmoduleSystem.subIdentity_11]; exact iSup_mono h)
    (fun E hE h => by
      rw [Stab, C.cellIdentity hE]
      exact le_iInf fun n => (SubmoduleSystem.Sub.monotoneLLe φ (iInf_le _ n)).trans (h n)) hE

end ArithmeticProofFramework.PrimePowerModules.IUnionIicEqIioOfLtOfTendstoSumTheory
