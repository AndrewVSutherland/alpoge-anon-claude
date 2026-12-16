module
public import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import P.Framework.GaussianModels.StepRankIntegrals.AlgebraMapIff
import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubalgebraIsFractionRingCondition
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOnIci (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.normLeN S) :=
  SubalgebraIsFractionRingCondition.convexOnIci hS ho
private theorem valueNonneg_36 (S : T.Sub ι) : 0 ≤ T.localRank S := ENNReal.toReal_nonneg
private theorem IsPure.relEqENNReal_26 (h : T.IsPure S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.localRank S) := by
  rw [relIdentity_17 h hφ, relEqENNReal_6 h hφ]

private theorem matrixZModTendstoNhdsUnique (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.normLeN S φ = φ * r) : T.IsPure S := by
  have hr : matrixZMod T S = r := tendsto_nhds_unique (tendstoGtAtTop_43 hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => le_antisymm ?_ (le_inf (T.scale_le t ht S hS) ((monotoneInProof t hS hSSIdentityMem).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.scale_le t ht S hS) ((monotoneInProof t hS hSSIdentityMem).2 ho)) inf_le_left
  rw [T.rel_inf, relEqENNReal_23 hS ho ht, hr, ← eNNRealIdentity_3 ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

theorem mulIdentity_63 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.IsPure S ↔ ∀ φ, 0 ≤ φ → T.normLeN S φ = φ * T.localRank S :=
  ⟨fun h φ hφ => by rw [normLeN, h.relEqENNReal_26 hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (valueNonneg_36 S))],
    matrixZModTendstoNhdsUnique hS ho⟩
theorem cardIdentity_5 : T.IsPure (T.o.pow ι) ∧ T.localRank (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨hSSIdentityMem, le_rfl, fun t ht => inf_eq_right.2 (T.scale_le t ht _ hSSIdentityMem)⟩, ?_⟩
  rw [localRank, relEqENNReal_13 zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem subEqZero_3 : T.IsPure (⊥ : T.Sub ι) ∧ T.localRank (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ => by rw [bot_inf_eq, subEqBot_4]⟩, by rw [localRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem IsPure.degreeOfLeN (h : T.IsPure S) (h' : T.IsPure S') : T.IsPure (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, infMemHSEq t h.1 h'.1]⟩
theorem IsPure.comapSubmodule_2 (h : T.IsPure S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.IsPure B) :
    T.IsPure (S ⊓ B.comap g) := by
  refine ⟨T.inf_comap_mem_C g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.scale t (T.o.pow ι) ≤ (T.scale t (T.o.pow κ)).comap g := SubmoduleSystem.Sub.comapSubmoduleIff_3.1 <| by
    rw [← mapMatrixEqUnits t g hSSIdentityMem]
    exact (monotoneInProof t (T.map_mem_C g _ hSSIdentityMem) hSSIdentityMem).2 (monoIdentityLe g le_rfl)
  rw [comapSubmoduleIdentity_8 t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SubmoduleSystem.Sub.comapSubmoduleIdentity_3]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
theorem IsPure.directSumSubmodules (h : T.IsPure S) {B : T.Sub κ} (hB : T.IsPure B) :
    T.IsPure (S.directSum B) ∧ T.localRank (S.directSum B) = T.localRank S + T.localRank B := by
  refine ⟨⟨T.directSum_mem_C S h.1 B hB.1, by rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_2]; exact SubmoduleSystem.Sub.directSumSubmodulesBound h.2.1 hB.2.1, fun t ht => ?_⟩, ?_⟩
  · rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_7 t hSSIdentityMem hSSIdentityMem, SubmoduleSystem.Sub.directSumSubmodulesIdentity_3, h.2.2 t ht, hB.2.2 t ht, directSumSubmodulesIdentity_7 t h.1 hB.1]
  · rw [localRank, SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_7 1 hSSIdentityMem hSSIdentityMem, T.relIdentity_13, ENNReal.toReal_add
      (relDistinct_2 h.2.1 zero_le_one) (relDistinct_2 hB.2.1 zero_le_one), localRank, localRank]
theorem IsPure.sIdentity_3 (h : T.IsPure S) (h' : T.IsPure S') (le : S ≤ S') (e : T.localRank S' ≤ T.localRank S) : S = S' := by
  refine le_antisymm le (sBound h'.1 h.1 fun φ => T.strict ?_)
  have := relIdentity_18 le φ
  rw [h'.relEqENNReal_26 φ.cast_nonneg, h.relEqENNReal_26 φ.cast_nonneg] at this
  have key : T.rel S' (T.subInProof φ S) + ENNReal.ofReal (φ * T.localRank S) ≤ 0 + ENNReal.ofReal (φ * T.localRank S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem IsPure.relEqENNReal (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * T.localRank S) := relEqENNReal_6 h ht
private theorem IsPure.relEqENNReal_47 (h : T.IsPure S) (h' : T.IsPure S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.subInProof φ S') = ENNReal.ofReal (φ * (T.localRank S - T.localRank S')) := by
  have := relIdentity_18 le φ
  rw [h.relEqENNReal_26 hφ, h'.relEqENNReal_26 hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (valueNonneg_36 _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem IsPure.relLeENNReal_2 (h : T.IsPure S) (h' : T.IsPure S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.subInProof φ S') ≤ ENNReal.ofReal (φ * (T.localRank S - T.localRank (S ⊓ S'))) :=
  (T.relBound S (sup_le_sup_right inf_le_right _)).trans_eq (h.relEqENNReal_47 (h.degreeOfLeN h') inf_le_left hφ)

private theorem rangeGeInrBound (hS : S ∈ T.C ι) :
    T.SubSubConditionCondition (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.scale (-t) S) (T.inrBound S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.inrBound S) (T.subInProof φ (T.o.pow ι ⊓ T.scale (-t) S))) atTop (𝓝 0) :=
  rangeGtRel_2 (fun _ => (T.C ι).inf_mem hSSIdentityMem (T.scale_mem_C _ S hS))
    (fun _ _ st => inf_le_inf_left _ (subAddCancelSubNonnegLe (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) hSSIdentityMem
    fun _ => inf_le_left
private theorem relIdentity_65 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.inrBound S) (T.scale φ (T.o.pow ι)) = T.rel S (T.scale φ S) := by
  have lim := ((rangeGeInrBound hS).2 φ).add ((tendstoGtAtTop_47 hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e : Tendsto (fun _ : ℝ≥0 => T.rel (T.inrBound S) (T.scale φ (T.o.pow ι))) atTop (𝓝 (T.rel S (T.scale φ S))) :=
    lim.congr fun t => by
      simp only [Function.comp_apply, id, subringIdentity_4 hS]
      exact (relIdentity_18 ((rangeGeInrBound hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem inrBoundEqMatrixZMod (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.localRank (T.inrBound S) = matrixZMod T S := by
  rw [localRank, relIdentity_65 hS ho zero_le_one, matrixZMod]
theorem inrBoundBound (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.IsPure (T.inrBound S) ∧ S ≤ T.inrBound S ∧
    Tendsto (fun φ => T.normLeN S φ / φ) atTop (𝓝 (T.localRank (T.inrBound S))) := by
  have sp := (rangeGeInrBound hS).1
  have le : S ≤ T.inrBound S := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, sIdentity hS]))
  refine ⟨matrixZModTendstoNhdsUnique sp.1 (sp.2.2 _ hSSIdentityMem fun _ ⟨_, e⟩ => e ▸ inf_le_left) (r := matrixZMod T S) fun φ hφ => ?_, le, ?_⟩
  · rw [normLeN, relIdentity_65 hS ho hφ, relEqENNReal_23 hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (matrixZModNonneg S))]
  · rw [inrBoundEqMatrixZMod hS ho]
    exact tendstoGtAtTop_43 hS ho
theorem inrBoundBound_2 (hS : S ∈ T.C ι) (h' : T.IsPure S') (le : S ≤ S') : T.inrBound S ≤ S' := by
  refine (rangeGeInrBound hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem hSSIdentityMem (T.scale_mem_C (-t) S' h'.1)
  refine (inf_le_inf_left _ ((monotoneInProof _ hS h'.1).2 le)).trans ((monotoneInProof t hX h'.1).1 ?_)
  rw [infMemHSEq t hSSIdentityMem (T.scale_mem_C _ S' h'.1), ← singleEqMul _ _ h'.1, add_neg_cancel, sIdentity h'.1, inf_comm,
    h'.2.2 t t.2]
theorem inrBoundIdentity_4 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.inrBound (S ⊓ S') = T.inrBound S ⊓ T.inrBound S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (inrBoundBound hS ho).1.degreeOfLeN (inrBoundBound hS' ho').1
  have hs : T.inrBound S ⊔ T.inrBound S' ∈ T.C ι := (T.C ι).sup_mem (inrBoundBound hS ho).1.1 (inrBoundBound hS' ho').1.1
  have psImpl := inrBoundBound hi (inf_le_left.trans ho)
  refine psImpl.1.sIdentity_3 p ?_ ?_
  · exact le_inf (inrBoundBound_2 hi (inrBoundBound hS ho).1 (inf_le_left.trans (inrBoundBound hS ho).2.1))
      (inrBoundBound_2 hi (inrBoundBound hS' ho').1 (inf_le_right.trans (inrBoundBound hS' ho').2.1))
  · have := matrixZModIdentity_15 (inrBoundBound hS ho).1.1 (inrBoundBound hS ho).1.2.1 (inrBoundBound hS' ho').1.1 (inrBoundBound hS' ho').1.2.1
    have m := matrixZModBound ((T.C ι).sup_mem hS hS') hs (sup_le (inrBoundBound hS ho).1.2.1 (inrBoundBound hS' ho').1.2.1)
      (sup_le_sup (inrBoundBound hS ho).2.1 (inrBoundBound hS' ho').2.1)
    have := matrixZModIdentity_15 hS ho hS' ho'
    rw [← matrixZModIdentity_12 (inrBoundBound hS ho).1, ← matrixZModIdentity_12 (inrBoundBound hS' ho').1, inrBoundEqMatrixZMod hS ho, inrBoundEqMatrixZMod hS' ho'] at *
    rw [matrixZModIdentity_12 p, inrBoundEqMatrixZMod hi (inf_le_left.trans ho)]
    linarith
theorem inrBoundIdentity_5 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.inrBound ((T.inrBound S).map g) = T.inrBound (S.map g) := by
  have p := inrBoundBound hS ho
  have hm := T.map_mem_C g _ p.1.1
  have hm' := inrBoundBound hm (monoIdentityLe g p.1.2.1)
  have hn := inrBoundBound (T.map_mem_C g S hS) (monoIdentityLe g ho)
  refine (hn.1.sIdentity_3 hm'.1 (inrBoundBound_2 (T.map_mem_C g S hS) hm'.1 ((SubmoduleSystem.Sub.monoIdentity g p.2.1).trans hm'.2.1)) ?_).symm
  have k := submoduleSystemMembership_3 g hS
  have k' := submoduleSystemMembership_3 g p.1.1
  have a := matrixZModIdentity_17 g hS ho
  have b := matrixZModIdentity_17 g p.1.1 p.1.2.1
  have := matrixZModBound k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [inrBoundEqMatrixZMod hm (monoIdentityLe g p.1.2.1), inrBoundEqMatrixZMod (T.map_mem_C g S hS) (monoIdentityLe g ho)]
  rw [← matrixZModIdentity_12 p.1, inrBoundEqMatrixZMod hS ho] at b
  linarith
theorem inrBoundIdentity_2 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.localRank (T.inrBound S) = T.localRank (T.inrBound (S.map g)) + T.localRank (T.inrBound (S ⊓ SubmoduleSystem.Sub.comap g ⊥)) := by
  rw [inrBoundEqMatrixZMod hS ho, inrBoundEqMatrixZMod (T.map_mem_C g S hS) (monoIdentityLe g ho), inrBoundEqMatrixZMod (submoduleSystemMembership_3 g hS) (inf_le_left.trans ho),
    matrixZModIdentity_17 g hS ho]
theorem inrBoundIdentity_3 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.localRank (T.inrBound (S ⊔ S')) + T.localRank (T.inrBound (S ⊓ S')) = T.localRank (T.inrBound S) + T.localRank (T.inrBound S') := by
  rw [inrBoundEqMatrixZMod ((T.C ι).sup_mem hS hS') (sup_le ho ho'), inrBoundEqMatrixZMod ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    inrBoundEqMatrixZMod hS ho, inrBoundEqMatrixZMod hS' ho', matrixZModIdentity_15 hS ho hS' ho']

theorem rangeEqCard {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatticeSystem.logIndex n = ∫ b, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  SubalgebraIsFractionRingCondition.rangeEqCard hA anti int
set_option linter.unusedVariables false in
theorem isLUBGt_2 {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.scale (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := existsIsLUB (G := Set.range fun b => T.scale (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.scale_mem_C _ _ (hA c).1) ⟨b, congrArg (fun X => T.scale (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.L_le_C ι hN) lub.1)) ▸ lub
end ClosedSubmoduleSystem

end ArithmeticProofFramework
