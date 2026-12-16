module

public import P.ResidueGeometry.AdaptedBases.IsAdaptedBasis

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.LinearEquivDilatransvection

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (linearEquivDilatransvection addIdentity_81 aEqSingle subalgebraEqAevalIdentity finrankEqCard subalgebraInProof_42)
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (subalgebraInProof_39 aevalIdentityMembership subalgebraInProof_33 subalgebraInProof_30 isUnitGtSingle aevalIdentityIdentity_31)
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (aevalIdentityIffValuationBound singleMemAevalIdentity aevalIdentity_2 aevalIdentityEqSpan)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (subgroupIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : stableGLModPow p j} {s s' : Finset ℕ}
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)}

namespace SupportSingleSubsetIsDenseTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory

theorem logHeightLeLog (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def idealInclusion : stableGLModPow p j →* stableGL (ZMod p) := (subgroupIdentity (p := p) (n := j)).choose

private theorem matrixIdentity_209 : Function.Surjective (idealInclusion (p := p) (j := j)) ∧
    (∀ (g : stableGLModPow p j) a, (idealInclusion g).1 (reduceModP a) = reduceModP (g.1 a)) ∧
    ∀ h m, stableGL.ActsBelow h m → ∃ g : stableGLModPow p j, idealInclusion g = h ∧ stableGL.ActsBelow g m :=
  (subgroupIdentity (p := p) (n := j)).choose_spec

theorem idealInclusionEqZMod (g : stableGLModPow p j) (a : VectorModPow p j) : (idealInclusion g).1 (reduceModP a) = reduceModP (g.1 a) :=
  matrixIdentity_209.2.1 g a

theorem exists_liftImpl {h : stableGL (ZMod p)} (hh : stableGL.ActsBelow h d) :
    ∃ g : stableGLModPow p j, idealInclusion g = h ∧ stableGL.ActsBelow g d :=
  matrixIdentity_209.2.2 h d hh

theorem zModIdentity_26 (n : ℕ) : digitAt p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem zModEqX_4 (x : ZMod p) : digitAt p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [zModIdentity_26, ZMod.natCast_zmod_val]

theorem zModIdentity_104 (a : VectorModPow p j) (l : ℕ) : reduceModP a l = digitAt p 0 (a l) := rfl

theorem zModEqFinsupp (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) = Finsupp.single l 1 := by
  ext m; rw [zModIdentity_104, basisVec, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact_mod_cast zModIdentity_26 (p := p) (j := j) 1
  · exact_mod_cast zModIdentity_26 (p := p) (j := j) 0

theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b := by
  ext l; simp only [zModIdentity_104, Finsupp.add_apply, zModIdentity_5]

theorem zModIdentity_11 (c : ZMod (p ^ (j + 1))) (a : VectorModPow p j) :
    reduceModP (c • a) = digitAt p 0 c • reduceModP a := by
  ext l; simp only [zModIdentity_104, Finsupp.smul_apply, smul_eq_mul, zModIdentity_6]

private theorem zModIdentity_154 (a b : VectorModPow p j) : reduceModP (a - b) = reduceModP a - reduceModP b :=
  eq_sub_of_add_eq (by rw [← zModIdentity_4, sub_add_cancel])

theorem surjectiveZMod_3 : Function.Surjective (reduceModP : VectorModPow p j → FpSpace p) := fun x =>
  ⟨x.mapRange (fun c => (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [zModIdentity_104, Finsupp.mapRange_apply, zModEqX_4]⟩

theorem zModMemAevalIdentity {a : VectorModPow p j} (h : a.support ⊆ s) : reduceModP a ∈ aevalIdentity_2 (ZMod p) s :=
  aevalIdentityIffValuationBound.2 (Finsupp.support_mapRange.trans h)

theorem idealInclusionEqZMod_2 (g : stableGLModPow p j) (l : ℕ) :
    (idealInclusion g).1 (Finsupp.single l 1) = reduceModP (column g l) := by
  rw [← zModEqFinsupp, idealInclusionEqZMod]

theorem zModNeZero (g : stableGLModPow p j) (l : ℕ) : reduceModP (column g l) ≠ 0 := by
  rw [← idealInclusionEqZMod_2, LinearEquiv.map_ne_zero_iff]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem subgroupSubalgebra_11 (hg : stableGL.ActsBelow g d) : stableGL.ActsBelow (idealInclusion g) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [idealInclusionEqZMod_2, column, hg.1 l hl, ← basisVec, zModEqFinsupp]
  · rw [idealInclusionEqZMod_2]
    exact Finsupp.support_mapRange.trans (hg.2 l hl)

theorem finsuppSupportedMonoLe {d d' : ℕ} (h : d ≤ d') : coordSubspace p d ≤ coordSubspace p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

private theorem submoduleIdentity_76 (g : stableGLModPow p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => reduceModP (column g l)) '' s) =
      (aevalIdentity_2 (ZMod p) s).map (idealInclusion g).1.toLinearMap := by
  rw [aevalIdentityEqSpan, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => (idealInclusionEqZMod_2 g l).symm)

theorem subgroupIff_3 : IsAdaptedBasis g s d BsImpl ↔
    stableGL.ActsBelow g d ∧ s ⊆ Finset.range d ∧ BsImpl = (aevalIdentity_2 (ZMod p) s).map (idealInclusion g).1.toLinearMap := by
  rw [IsAdaptedBasis, submoduleIdentity_76]

theorem rangeInProof_15 (hg : stableGL.ActsBelow g d) : IsAdaptedBasis g (Finset.range d) d (coordSubspace p d) :=
  subgroupIff_3.2 ⟨hg, subset_rfl, (aevalIdentityIdentity_31 (subgroupSubalgebra_11 hg)).symm⟩

theorem emptySubsetSubgroup (hg : stableGL.ActsBelow g d) : IsAdaptedBasis g ∅ d ⊥ :=
  ⟨hg, Finset.empty_subset _, by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]⟩

theorem submoduleSpanInProof_3 (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) :
    IsAdaptedBasis g {i} d (Submodule.span (ZMod p) {reduceModP (column g i)}) :=
  ⟨hg, Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi), by
    rw [Finset.coe_singleton, Set.image_singleton]⟩

end SupportSingleSubsetIsDenseTheory

open SupportSingleSubsetIsDenseTheory

namespace IsAdaptedBasis

theorem finrankEqCard_2 (h : IsAdaptedBasis g s d BsImpl) : Module.finrank (ZMod p) BsImpl = s.card := by
  obtain ⟨-, -, rfl⟩ := subgroupIff_3.1 h
  rw [LinearEquiv.finrank_map_eq, finrankEqCard]

theorem mono (h : IsAdaptedBasis g s d BsImpl) {d' : ℕ} (hd : d ≤ d') : IsAdaptedBasis g s d' BsImpl :=
  ⟨subalgebraInProof_33 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩

theorem submoduleEqTop (h : IsAdaptedBasis g s d BsImpl) (h' : IsAdaptedBasis g s' d finrankZModSubmodule) :
    IsAdaptedBasis g (s ∪ s') d (BsImpl ⊔ finrankZModSubmodule) :=
  ⟨h.1, Finset.union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, Finset.coe_union, Set.image_union, Submodule.span_union]⟩

theorem degreeOfLeN (h : IsAdaptedBasis g s d BsImpl) (h' : IsAdaptedBasis g s' d finrankZModSubmodule) :
    IsAdaptedBasis g (s ∩ s') d (BsImpl ⊓ finrankZModSubmodule) := by
  obtain ⟨hg, hs, rfl⟩ := subgroupIff_3.1 h
  obtain ⟨-, -, rfl⟩ := subgroupIff_3.1 h'
  refine subgroupIff_3.2 ⟨hg, Finset.inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (idealInclusion g).1.injective, aevalIdentity_2, aevalIdentity_2, aevalIdentity_2, Finset.coe_inter,
    Finsupp.supported_inter]

theorem move (h : IsAdaptedBasis g s d BsImpl) (hg : stableGL.ActsBelow g' d)
    (e : ∀ a, reduceModP a ∈ BsImpl ↔ reduceModP (g'.1 a) ∈ finrankZModSubmodule) : IsAdaptedBasis (g' * g) s d finrankZModSubmodule := by
  refine ⟨subalgebraInProof_30 hg h.1, h.2.1, ?_⟩
  have key : finrankZModSubmodule = BsImpl.map (idealInclusion g').1.toLinearMap := by
    ext w
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, ha⟩ := surjectiveZMod_3 (j := j) ((idealInclusion g').1.symm w)
    have hw : w = reduceModP (g'.1 a) := by rw [← idealInclusionEqZMod, ha, LinearEquiv.apply_symm_apply]
    rw [← ha, e a, hw]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => idealInclusionEqZMod g' (column g l))

end IsAdaptedBasis

theorem existsSubgroupZMod {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d : ℕ} (h : BsImpl ≤ coordSubspace p d)
    (h' : finrankZModSubmodule ≤ coordSubspace p d) :
    ∃ (g : stableGLModPow p j) (s s' : Finset ℕ), IsAdaptedBasis g s d BsImpl ∧ IsAdaptedBasis g s' d finrankZModSubmodule ∧
      IsAdaptedBasis g (s ∪ s') d (BsImpl ⊔ finrankZModSubmodule) ∧ IsAdaptedBasis g (s ∩ s') d (BsImpl ⊓ finrankZModSubmodule) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := subalgebraEqAevalIdentity h h'
  obtain ⟨g, rfl, hg⟩ := exists_liftImpl (j := j) hk
  have hA := subgroupIff_3.2 ⟨hg, hs, rfl⟩; have hA' := subgroupIff_3.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.submoduleEqTop hA', hA.degreeOfLeN hA'⟩

theorem spanIdentity_27 {BsImpl : Submodule (ZMod p) (FpSpace p)} {d : ℕ} (h : BsImpl ≤ coordSubspace p d) :
    ∃ (g : stableGLModPow p j) (s : Finset ℕ), IsAdaptedBasis g s d BsImpl :=
  let ⟨g, s, _, hA, _⟩ := existsSubgroupZMod (j := j) h h; ⟨g, s, hA⟩

namespace SupportSingleSubsetIsDenseTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory

private theorem finiteDimensionalZMod (s : Finset ℕ) : FiniteDimensional (ZMod p) (aevalIdentity_2 (ZMod p) s) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] finiteDimensionalZMod

theorem finrankIdentityEqA_2 (h : BsImpl ≤ coordSubspace p d) {a : VectorModPow p j} (ha : reduceModP a ≠ 0)
    (sumBound : a.support ⊆ Finset.range d) :
    ∃ (g : stableGLModPow p j) (s : Finset ℕ) (i : ℕ), IsAdaptedBasis g s d BsImpl ∧ i < d ∧ column g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    existsSubgroupZMod (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (zModMemAevalIdentity sumBound))
  obtain ⟨i, rfl⟩ : ∃ i, s' = {i} := by
    rw [← Finset.card_eq_one, ← hA'.finrankEqCard_2, finrank_span_singleton ha]
  have hi : i < d := Finset.mem_range.1 (hA'.2.1 (Finset.mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • reduceModP (column g₀ i) = reduceModP a := by
    have h2 := hA'.2.2; rw [Finset.coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v : VectorModPow p j := (g₀⁻¹).1 a with hvImpl
  have hav : g₀.1 v = a := g₀.1.apply_symm_apply a
  have hbv : reduceModP v = c • Finsupp.single i 1 := by
    rw [hvImpl, ← idealInclusionEqZMod, ← hc, map_smul, idealInclusionEqZMod, ← zModEqFinsupp]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact ha hc.symm
  have hviImpl : digitAt p 0 (v i) = c := by simpa [zModIdentity_104] using congrArg (· i) hbv
  set w : VectorModPow p j := v - basisVec i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (VectorModPow p j) := Finsupp.lapply i with hDerivativeEqPow
  have hunit : IsUnit (1 + ψ w) := by
    rw [hDerivativeEqPow, Finsupp.lapply_apply, hw, Finsupp.sub_apply, basisVec, Finsupp.single_eq_same,
      add_sub_cancel]
    exact (isUnitIffZMod _).2 (hviImpl ▸ hc0)
  have finsuppSingle_54 : ∀ l, l ≠ i → ψ (Finsupp.single l 1) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn => finsuppSingle_54 n (by omega)⟩
  have hWLeD : w ∈ aevalIdentity_2 (ZMod (p ^ (j + 1))) (Finset.range d) := Submodule.sub_mem _
    (aevalIdentityMembership (subalgebraInProof_39 hA.1) (aevalIdentityIffValuationBound.2 sumBound)) (singleMemAevalIdentity (Finset.mem_range.2 hi))
  set m : stableGLModPow p j := linearEquivDilatransvection ψ w hunit hψ
  have hm : stableGL.ActsBelow m d := subalgebraInProof_42 hunit hψ (fun l hl => finsuppSingle_54 l (by omega)) hWLeD
  have hmxImpl : ∀ x, m.1 x = x + ψ x • w := addIdentity_81 hunit hψ
  have hbw : reduceModP w = (c - 1) • Finsupp.single i 1 := by
    rw [hw, zModIdentity_154, hbv, zModEqFinsupp, sub_smul, one_smul]
  have hIdealInclusionEqBy : ∀ x ∈ aevalIdentity_2 (ZMod p) s, (idealInclusion m).1 x ∈ aevalIdentity_2 (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := surjectiveZMod_3 (j := j) x
    rw [idealInclusionEqZMod, hmxImpl, zModIdentity_4, zModIdentity_11, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (singleMemAevalIdentity his))
    · have hbiImpl : reduceModP b i = 0 := Finsupp.notMem_support_iff.1 fun h => his (aevalIdentityIffValuationBound.1 hx h)
      have : digitAt p 0 (ψ b) = 0 := by rw [hDerivativeEqPow, Finsupp.lapply_apply, ← zModIdentity_104, hbiImpl]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have hspImpl : (aevalIdentity_2 (ZMod p) s).map (idealInclusion m).1.toLinearMap = aevalIdentity_2 (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 hIdealInclusionEqBy)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, subgroupIff_3.2 ⟨subalgebraInProof_30 hA.1 hm, hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(subgroupIff_3.1 hA).2.2]
    conv_lhs => rw [← hspImpl]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (basisVec i)) = a
    rw [hmxImpl, show ψ (basisVec i) = 1 from Finsupp.single_eq_same, one_smul, hw, add_sub_cancel, hav]

private theorem univEqCard {d : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range d) :
    (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s).card = s.card :=
  Finset.card_bij (fun α _ => (α : ℕ)) (fun _ hα => (Finset.mem_filter.1 hα).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun l hl => ⟨⟨l, Finset.mem_range.1 (h hl)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩)

private theorem atTopIdentity_2 {d : ℕ} {s s' : Finset ℕ} (h : s ⊆ Finset.range d)
    (h' : s' ⊆ Finset.range d) (hc : s.card = s'.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s := by
  classical
  have e1 : Fintype.card {α : Fin d // (α : ℕ) ∈ s} =
      Fintype.card {α : Fin d // (α : ℕ) ∈ s'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, univEqCard h, univEqCard h', hc]
  have e2 : Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s} = Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s'} :=
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, e1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq e1) (Fintype.equivOfCardEq e2), fun α => ?_⟩
  by_cases hα : (α : ℕ) ∈ s
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e1 ⟨α, hα⟩).2
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e2 ⟨α, hα⟩).2

theorem isUnitEqFinsupp (h : IsAdaptedBasis g s d BsImpl) (h' : IsAdaptedBasis g' s' d BsImpl) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → digitAt p 0 (M α β) = 0) ∧
      ∀ α, column g' (π α) = ∑ β, M α β • column g β := by
  obtain ⟨π, hπ⟩ := atTopIdentity_2 h.2.1 h'.2.1 (h.finrankEqCard_2.symm.trans h'.finrankEqCard_2)
  have hIn : stableGL.ActsBelow (g⁻¹ * g') d := subalgebraInProof_30 (subalgebraInProof_39 h.1) h'.1
  refine ⟨π, _, isUnitGtSingle hIn π, hπ, fun α β hα hβ => ?_, fun α => ?_⟩
  · have hmem : reduceModP (column g' (π α)) ∈ BsImpl :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, Finset.mem_coe.2 ((hπ α).2 hα), rfl⟩
    obtain ⟨y, hy, hyeq⟩ := (subgroupIff_3.1 h).2.2 ▸ hmem
    have hred : reduceModP ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) = y := by
      show reduceModP ((g⁻¹).1 (column g' (π α))) = y
      rw [← idealInclusionEqZMod, ← hyeq, LinearEquiv.coe_coe, map_inv]
      exact (idealInclusion g).1.symm_apply_apply y
    show reduceModP ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) β = 0
    rw [hred]
    exact Finsupp.notMem_support_iff.1 fun hb => hβ (aevalIdentityIffValuationBound.1 hy hb)
  · have hx := aEqSingle
      (aevalIdentityMembership hIn (singleMemAevalIdentity (R := ZMod (p ^ (j + 1))) (Finset.mem_range.2 (π α).2)))
    calc column g' (π α) = g.1 ((g⁻¹ * g').1 (basisVec (π α))) := (g.1.apply_symm_apply _).symm
      _ = _ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => map_smul _ _ _

theorem existsSubgroupZModFinsupp {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    ∃ (g : stableGLModPow p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, column g l = basisVec l) ∧ column g i = basisVec i ∧
    (∀ l, (column g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d →
      IsAdaptedBasis g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ coordSubspace p d) := by
  classical
  obtain ⟨hConstantCoeffEqZero, hfin⟩ := hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  set t := (Finset.range N).filter fun l => φ (Finsupp.single l 1) ≠ 0 with ht
  have hmem : ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 := fun l => by
    rw [ht, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨not_le.1 fun hl => h (hN l hl), h⟩⟩
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine hConstantCoeffEqZero (Finsupp.basisSingleOne.ext fun l => ?_)
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact not_not.1 fun h => by simpa [h0] using (hmem l).2 h
  have hInjectiveEqMvPolynomial : φ (Finsupp.single i 1) ≠ 0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l =>
    ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have hclImpl : ∀ l, l ≠ i →
      c l = ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : _) :=
    fun l hl => Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl => by
    rw [hclImpl l fun h => hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl), neg_zero, zero_div,
      ZMod.val_zero, Nat.cast_zero]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (VectorModPow p j) := Finsupp.linearCombination _ c with hDerivativeEqPow
  have hψs : ∀ l, ψ (Finsupp.single l 1) = c l := fun l => by
    rw [hDerivativeEqPow, Finsupp.linearCombination_single, one_smul]
  have hunit : IsUnit (1 + ψ (basisVec i)) := by rw [basisVec, hψs, hci, add_zero]; exact isUnit_one
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => by
      rw [hψs, hc0 n fun h => (hmem n).1 h (hN n hn)]⟩
  set g : stableGLModPow p j := linearEquivDilatransvection ψ (basisVec i) hunit hψ
  have hfr : ∀ l, column g l = basisVec l + c l • basisVec i := fun l => by rw [column, addIdentity_81, basisVec, hψs]
  have hFinrankIdentityEqSubmoduleSubfield : column g i = basisVec i := by rw [hfr, hci, zero_smul, add_zero]
  have hsupp : ∀ l, (column g l).support ⊆ {l, i} := fun l => by
    rw [hfr]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp))
  refine ⟨g, i, t, hi, hmem, fun l hl => ?_, hFinrankIdentityEqSubmoduleSubfield, hsupp, fun d htd => ?_⟩
  · rw [hfr, hc0 l hl, zero_smul, add_zero]
  have hidImpl : i < d := Finset.mem_range.1 (htd hi)
  have hIn : stableGL.ActsBelow g d := subalgebraInProof_42 hunit hψ
    (fun l hl => by rw [hψs, hc0 l fun h => by have := Finset.mem_range.1 (htd h); omega])
    (singleMemAevalIdentity (Finset.mem_range.2 hidImpl))
  refine ⟨hIn, Finset.erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (coordSubspace p d) := finiteDimensionalZMod _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
    refine ⟨?_, zModMemAevalIdentity ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, zModIdentity_4, zModIdentity_11, zModEqFinsupp, basisVec, zModEqFinsupp, hclImpl l hl'.1, zModEqX_4, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [Finset.insert_subset_iff, Finset.mem_range.1 hl'.2, hidImpl]
  · have hlt : LinearMap.ker φ ⊓ coordSubspace p d < coordSubspace p d := lt_of_le_of_ne inf_le_right fun h =>
      hInjectiveEqMvPolynomial (show Finsupp.single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ coordSubspace p d by
        rw [h]; exact singleMemAevalIdentity (Finset.mem_range.2 hidImpl)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (coordSubspace p d) = d := by
      rw [show coordSubspace p d = aevalIdentity_2 (ZMod p) (Finset.range d) from rfl, finrankEqCard, Finset.card_range]
    rw [submoduleIdentity_76, LinearEquiv.finrank_map_eq, finrankEqCard,
      Finset.card_erase_of_mem (Finset.mem_range.2 hidImpl), Finset.card_range]
    omega

end SupportSingleSubsetIsDenseTheory

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
