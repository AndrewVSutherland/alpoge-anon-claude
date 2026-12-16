module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
import P.ResidueGeometry.AdaptedBases.Box

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry
variable {p m : ℕ}

def low (p m d : ℕ) : subringInProof_5 p m := Finsupp.supported _ _ (Set.Iio d)

def SubgroupZModFinrankIdentityCondition (a : VectorModPow p m) : Prop := ∃ g : stableGLModPow p m, ResidueGeometry.column g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : subringInProof_5 p m} {g g' : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ}

private theorem lowEqSpan_4 (d : ℕ) : low p m d = .span _ (basisVec '' Set.Iio d) :=
  Finsupp.supported_eq_span_single (ZMod (p ^ (m + 1))) (Set.Iio d)

private theorem lowEqAdd (d : ℕ) : low p m d = wittVector_3 1 fun _ : Fin d => m + 1 := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqSpan_2, lowEqSpan_4]
  rfl

theorem lowInProof (d : ℕ) : (low p m d).FG := by
  rw [lowEqSpan_4]
  exact Submodule.fg_span ((Set.finite_Iio d).image _)

theorem leLowIff (h : N'.FG) (le : N ≤ N') : N.FG := h.of_le le

theorem iffIffFgFiniteOfFinite : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem lowIff : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => leLowIff (lowInProof d) le⟩
  refine ⟨(s.biUnion fun a => a.support).sup id + 1, hs ▸ Submodule.span_le.2 fun a ha => ?_⟩
  refine (Finsupp.mem_supported _ _).2 fun l hl => Set.mem_Iio.2 (Nat.lt_succ_of_le ?_)
  exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hl⟩)

theorem AtTopCondition_4.notLowIffMem (h : AtTopCondition_4 N) : ¬ N.FG := fun hN => by
  obtain ⟨d, le⟩ := lowIff.1 hN
  obtain ⟨l, hl, hd⟩ := (h.and (eventually_ge_atTop d)).exists
  have := (Finsupp.mem_supported _ _).1 (le hl)
    (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (show (basisVec l : VectorModPow p m) l ≠ 0 by
      simpa using AddOrderOfCoeIsComplIffTheory.one_ne_zero' (p := p) (m := m))))
  exact absurd this (by simpa using hd)

theorem AtTopCondition_4.mono (h : AtTopCondition_4 N) (le : N ≤ N') : AtTopCondition_4 N' := Eventually.mono h fun _ hl => le hl

theorem AtTopCondition_4.degreeOfLeN (h : AtTopCondition_4 N) (h' : AtTopCondition_4 N') : AtTopCondition_4 (N ⊓ N') := (h.and h').mono fun _ hl => hl

theorem ofForallFilterUpwards : AtTopCondition_4 (⊤ : subringInProof_5 p m) := Eventually.of_forall fun _ => Submodule.mem_top

private theorem finrankIdentityEqSubmoduleSubfield_5 (g : stableGLModPow p m) : ∀ᶠ l in atTop, ResidueGeometry.column g l = basisVec l := g.2

theorem filterUpwardsEventuallyGeAtTop (g : stableGLModPow p m) (d : ℕ) : AtTopCondition_4 (signIdentity g d) := by
  filter_upwards [finrankIdentityEqSubmoduleSubfield_5 g, eventually_ge_atTop d] with l h hl
  exact h ▸ Submodule.subset_span ⟨l, hl, rfl⟩

theorem filterUpwardsEventuallyNeAtTop (g : stableGLModPow p m) (l : ℕ) : AtTopCondition_4 (hyp g l) := by
  filter_upwards [finrankIdentityEqSubmoduleSubfield_5 g, eventually_ne_atTop l] with k h hk
  exact h ▸ Submodule.subset_span ⟨k, hk, rfl⟩

theorem submoduleFgSpanSingleton (a : VectorModPow p m) (i : ℕ) : (isHomogeneousMemAlgebraMap a i).FG := Submodule.fg_span_singleton _

theorem submoduleFgISup (g : stableGLModPow p m) (j : Fin d → ℕ) : (wittVector_3 g j).FG :=
  Submodule.fg_iSup _ fun _ => submoduleFgSpanSingleton _ _

theorem ModulesCondition.submoduleEqTop (h : ModulesCondition N) (h' : ModulesCondition N') : ModulesCondition (N ⊔ N') := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.sup h')
    · exact Or.inr (h'.mono le_sup_right)
  · exact Or.inr (h.mono le_sup_left)

theorem ModulesCondition.degreeOfLeN (h : ModulesCondition N) (h' : ModulesCondition N') : ModulesCondition (N ⊓ N') := by
  rcases h with h | h
  · exact Or.inl (leLowIff h inf_le_left)
  · rcases h' with h' | h'
    · exact Or.inl (leLowIff h' inf_le_right)
    · exact Or.inr (h.degreeOfLeN h')

theorem ArithmeticCondition.inlInr_11 (h : ArithmeticCondition g N) : ModulesCondition N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact Or.inl (submoduleFgISup g j)
  · exact Or.inr ((filterUpwardsEventuallyGeAtTop g d).mono le_sup_right)

theorem FinrankIdentityCondition.inlInr_11 {l : ℕ} (h : FinrankIdentityCondition g l N) : ModulesCondition N := h.imp And.left And.left

theorem isComplGtAdd (g : stableGLModPow p m) (d : ℕ) :
    IsCompl (wittVector_3 g fun _ : Fin d => m + 1) (signIdentity g d) := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqSpan_2, signIdentity, ← Set.compl_Iio]
  exact AddOrderOfCoeIsComplIffTheory.isComplSpan_3 g _

theorem isComplLow (d : ℕ) : IsCompl (low p m d) (signIdentity 1 d) := by
  rw [lowEqAdd]
  exact isComplGtAdd 1 d

theorem cEqLow (h : ∀ l, d ≤ l → basisVec l ∈ C) : C = C ⊓ low p m d ⊔ signIdentity 1 d := by
  have le : signIdentity 1 d ≤ C := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl
  rw [inf_sup_assoc_of_le _ le, (isComplLow d).sup_eq_top, inf_top_eq]

theorem isComplSpan (g : stableGLModPow p m) (l : ℕ) :
    IsCompl (.span _ {ResidueGeometry.column g l}) (hyp g l) := by
  simpa [Set.image_singleton, hyp] using AddOrderOfCoeIsComplIffTheory.isComplSpan_3 g {l}

theorem nIdentity_2 (N : subringInProof_5 p m) : valuationStrictBound 1 N = N := Submodule.map_id N

theorem mulIdentity_18 (g g' : stableGLModPow p m) (N : subringInProof_5 p m) : valuationStrictBound (g * g') N = valuationStrictBound g (valuationStrictBound g' N) :=
  Submodule.map_comp _ _ N

theorem submoduleMapSupEq : valuationStrictBound g (N ⊔ N') = valuationStrictBound g N ⊔ valuationStrictBound g N' := Submodule.map_sup _ _ _

theorem submoduleMapInfEq : valuationStrictBound g (N ⊓ N') = valuationStrictBound g N ⊓ valuationStrictBound g N' := Submodule.map_inf _ g.1.injective

theorem moveEqBot : valuationStrictBound g (⊥ : subringInProof_5 p m) = ⊥ := Submodule.map_bot _

theorem spanIdentity_21 (s : Set (VectorModPow p m)) : valuationStrictBound g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ _

theorem spanIdentityImageSingletonEq (a : VectorModPow p m) (i : ℕ) : valuationStrictBound g (isHomogeneousMemAlgebraMap a i) = isHomogeneousMemAlgebraMap (g.1 a) i := by
  rw [isHomogeneousMemAlgebraMap, spanIdentity_21, Set.image_singleton, isHomogeneousMemAlgebraMap, map_smul]

theorem mulIdentity_282 : valuationStrictBound g (wittVector_3 g' j) = wittVector_3 (g * g') j := by
  rw [valuationStrictBound, wittVector_3, Submodule.map_iSup]
  exact iSup_congr fun l => spanIdentityImageSingletonEq _ _

theorem mulIdentity_72 (l : ℕ) : valuationStrictBound g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, spanIdentity_21, Set.image_image]
  rfl

private theorem subringEqNorm (N : subringInProof_5 p m) : valuationStrictBound g⁻¹ (valuationStrictBound g N) = N := by
  rw [← mulIdentity_18, inv_mul_cancel, nIdentity_2]

theorem iffNIdentityInvMulCancel : (valuationStrictBound g N).FG ↔ N.FG :=
  ⟨fun h => subringEqNorm (g := g) N ▸ h.map _, fun h => h.map _⟩

theorem iffEventuallyCongrEventually : AtTopCondition_4 (valuationStrictBound g N) ↔ AtTopCondition_4 N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, finrankIdentityEqSubmoduleSubfield_5 g] with l hl hg
    have := (Submodule.mem_map_equiv _).1 hl
    rwa [g.1.symm_apply_eq.2 hg.symm] at this
  · filter_upwards [h, finrankIdentityEqSubmoduleSubfield_5 g] with l hl hg
    exact hg ▸ Submodule.mem_map_of_mem hl

theorem ModulesCondition.valuationStrictBound (h : ModulesCondition N) (g : stableGLModPow p m) : ModulesCondition (valuationStrictBound g N) := h.imp iffNIdentityInvMulCancel.2 iffEventuallyCongrEventually.2

theorem FinrankIdentityCondition.valuationStrictBound {l : ℕ} (h : FinrankIdentityCondition g' l N) (g : stableGLModPow p m) : FinrankIdentityCondition (g * g') l (valuationStrictBound g N) := by
  rcases h with ⟨hf, le⟩ | ⟨hc, mem⟩
  · exact Or.inl ⟨iffNIdentityInvMulCancel.2 hf, mulIdentity_72 (g := g) l ▸ Submodule.map_mono le⟩
  · exact Or.inr ⟨iffEventuallyCongrEventually.2 hc, Submodule.mem_map_of_mem mem⟩

private theorem lowBound_7 (h : stableGL.ActsBelow g d) : valuationStrictBound g (low p m d) ≤ low p m d := by
  rw [lowEqSpan_4, spanIdentity_21, Submodule.span_le, Set.image_image, ← lowEqSpan_4]
  rintro _ ⟨l, hl, rfl⟩
  exact (Finsupp.mem_supported (ZMod (p ^ (m + 1))) _).2 fun k hk =>
    Set.mem_Iio.2 (Finset.mem_range.1 (h.2 l hl (by simpa using hk)))

theorem lowIdentity_7 (g : stableGLModPow p m) : ∀ᶠ d in atTop,
    valuationStrictBound g (low p m d) = low p m d ∧ signIdentity g d = signIdentity 1 d ∧
      (wittVector_3 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [stableGL.atTopSubgroup g, stableGL.atTopSubgroup g⁻¹] with d h h'
  have keep : valuationStrictBound g (low p m d) = low p m d := le_antisymm (lowBound_7 h) <| calc
    low p m d = valuationStrictBound g (valuationStrictBound g⁻¹ (low p m d)) := by rw [← mulIdentity_18, mul_inv_cancel, nIdentity_2]
    _ ≤ valuationStrictBound g (low p m d) := Submodule.map_mono (lowBound_7 h')
  refine ⟨keep, ?_, ?_⟩
  · rw [signIdentity, signIdentity]
    refine congrArg _ (Set.image_congr fun l hl => ?_)
    exact (h.1 l hl).trans rfl
  · rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqSpan_2, ← keep, lowEqSpan_4, spanIdentity_21, Set.image_image]

theorem addEqSpan (a : VectorModPow p m) : isHomogeneousMemAlgebraMap a (m + 1) = .span _ {a} := by simp [isHomogeneousMemAlgebraMap]

theorem botIdentity_11 (a : VectorModPow p m) : isHomogeneousMemAlgebraMap a 0 = ⊥ := by
  rw [isHomogeneousMemAlgebraMap, Nat.sub_zero, AddOrderOfCoeIsComplIffTheory.zModEqZero le_rfl, zero_smul, Submodule.span_singleton_eq_bot.2 rfl]

theorem powDvdPowZModLe (a : VectorModPow p m) {i i' : ℕ} (h : i ≤ i') : isHomogeneousMemAlgebraMap a i ≤ isHomogeneousMemAlgebraMap a i' := by
  rw [isHomogeneousMemAlgebraMap, isHomogeneousMemAlgebraMap, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i - (m + 1 - i')), by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩

private theorem valueNeZero_288 (g : stableGLModPow p m) (l : ℕ) : reduceModP (ResidueGeometry.column g l) ≠ 0 := fun h => by
  have hz : (p : ZMod (p ^ (m + 1))) ^ m • ResidueGeometry.column g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := AddOrderOfCoeIsComplIffTheory.zModIff_5.1 (by simpa [reduceModP] using congrArg (· k) h)
    rw [Finsupp.smul_apply, smul_eq_mul, hc, ← mul_assoc, ← pow_succ, AddOrderOfCoeIsComplIffTheory.zModEqZero le_rfl,
      zero_mul, Finsupp.zero_apply]
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hz
  exact AddOrderOfCoeIsComplIffTheory.zModNeZero_12 le_rfl hz

theorem iffLinearIndependentUniqueIffVal {a : VectorModPow p m} : SubgroupZModFinrankIdentityCondition a ↔ reduceModP a ≠ 0 :=
  ⟨fun ⟨g, e⟩ => e ▸ valueNeZero_288 g 0, fun ha => (derivationIdentity ![a]
    (linearIndependent_unique_iff.2 (by simpa using ha)) Fin.valEmbedding).imp fun _ h => h 0⟩

theorem finrankIdentity_4 (g : stableGLModPow p m) (l : ℕ) : SubgroupZModFinrankIdentityCondition (ResidueGeometry.column g l) := iffLinearIndependentUniqueIffVal.2 (valueNeZero_288 g l)

set_option linter.unusedVariables false in
theorem valueEqZero_195 (hj : ∀ l, j l ≤ m + 1) {a : VectorModPow p m} : a ∈ wittVector_3 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.piFinsetGtIcc]
  refine ⟨fun h => ⟨fun l => by simpa [l.2] using h l, fun l hl => ?_⟩, fun ⟨h, h'⟩ l => ?_⟩
  · exact AddOrderOfCoeIsComplIffTheory.zModIff_3.1 (by simpa [not_lt.2 hl] using h l)
  · by_cases hl : l < d
    · simpa [hl] using h ⟨l, hl⟩
    · simp [hl, h' l (not_lt.1 hl)]

theorem zModDivisibility (hj : ∀ l, j l ≤ m + 1) {a : VectorModPow p m} {i : ℕ} (hi : i ≤ m + 1) :
    isHomogeneousMemAlgebraMap a i ≤ wittVector_3 g j ↔
      (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
        ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [isHomogeneousMemAlgebraMap, Submodule.span_singleton_le_iff_mem, valueEqZero_195 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · rw [AddOrderOfCoeIsComplIffTheory.zModIff_2 (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by
      have := hj l; omega]
  · rw [← AddOrderOfCoeIsComplIffTheory.zModIff_3, AddOrderOfCoeIsComplIffTheory.zModIff_2 le_rfl, show m + 1 - (m + 1 - i) = i by omega]

theorem transLeLt {d' : ℕ} (h : d ≤ d') :
    wittVector_3 g j = wittVector_3 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.wittVectorEqBox]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

theorem addIdentity_208 {d' : ℕ} (h : d ≤ d') : wittVector_3 g j ⊔ signIdentity g d =
    (wittVector_3 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ signIdentity g d' := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.signIdentityEqBox, AddOrderOfCoeIsComplIffTheory.signIdentityEqBox,
    AddOrderOfCoeIsComplIffTheory.boxIdentity_3, AddOrderOfCoeIsComplIffTheory.boxIdentity_3]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

set_option linter.unusedVariables false in
theorem addIdentity_229 (hj : ∀ l, j l ≤ m + 1) :
    (wittVector_3 g j ⊔ signIdentity g d) ⊓ (wittVector_3 g fun _ : Fin d => m + 1) = wittVector_3 g j := by
  rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.signIdentityEqBox, AddOrderOfCoeIsComplIffTheory.boxIdentity_3, AddOrderOfCoeIsComplIffTheory.boxIdentity_4]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d <;> simp [h1]

private theorem leAntisymmISupLeEq_2 (i i' : ℕ) :
    wittVector_3 g ![i, i'] = isHomogeneousMemAlgebraMap (ResidueGeometry.column g 0) i ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_)
    (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  fin_cases l
  · exact le_sup_left
  · exact le_sup_right

theorem addIdentity_117 (g : stableGLModPow p m) (s) : ∃ g' : stableGLModPow p m,
    ResidueGeometry.column g' 0 = ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1 ∧
      (∀ l, l ≠ 0 → ResidueGeometry.column g' l = ResidueGeometry.column g l) ∧ subringInProof_63 g s = wittVector_3 g' ![m + 1, m] := by
  obtain ⟨t, h0, ht⟩ := AddOrderOfCoeIsComplIffTheory.zModIdentity_3 (p := p) (m := m) s
  have e0 : ResidueGeometry.column (g * t) 0 = ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1 := by
    change g.1 (ResidueGeometry.column t 0) = _
    rw [h0, map_add, map_smul]
  refine ⟨g * t, e0, fun l hl => congrArg g.1 (ht l hl), ?_⟩
  rw [leAntisymmISupLeEq_2, addEqSpan, isHomogeneousMemAlgebraMap, e0,
    show ResidueGeometry.column (g * t) 1 = _ from congrArg g.1 (ht 1 one_ne_zero),
    subringInProof_63, Submodule.span_insert,
    show m + 1 - m = 1 by omega, pow_one]

theorem submoduleIdentity_29 (g : stableGLModPow p m) :
    (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1} : subringInProof_5 p m) = wittVector_3 g ![m + 1, m + 1] := by
  rw [leAntisymmISupLeEq_2, addEqSpan, addEqSpan, Submodule.span_insert]

private theorem toAddSubgroupIdentity (A N : subringInProof_5 p m) :
    (A ⊓ N).toAddSubgroup = A.toAddSubgroup ⊓ N.toAddSubgroup := rfl

private theorem toAddSubgroupNeZero (h : A.FG) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have : Finite A.toAddSubgroup := iffIffFgFiniteOfFinite.1 h
  exact AddSubgroup.index_ne_zero_of_finite (H := N.toAddSubgroup.addSubgroupOf A.toAddSubgroup)

theorem submoduleNeZero_2 (h : A.FG ∨ AtTopCondition_4 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  rcases h with h | h
  · exact toAddSubgroupNeZero h
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  have le : signIdentity (1 : stableGLModPow p m) d ≤ N := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ hd l hl
  have top : ⊤ ≤ N ⊔ low p m d := by
    rw [← (isComplLow d).sup_eq_top, sup_comm N]
    exact sup_le_sup_left le _
  have : N.toAddSubgroup.IsFiniteRelIndex (N ⊔ low p m d).toAddSubgroup := ⟨by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact toAddSubgroupNeZero (lowInProof d)⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ (K := A.toAddSubgroup)
    (L := (N ⊔ low p m d).toAddSubgroup) (le_top.trans top)).relIndex_ne_zero

theorem valueEqZero_595 (h : A ≤ N) : logbToAddSubgroup A N = 0 := by
  rw [logbToAddSubgroup, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem addSubgroupInfRelIndexLeftEq (A N : subringInProof_5 p m) : logbToAddSubgroup A (A ⊓ N) = logbToAddSubgroup A N := by
  rw [logbToAddSubgroup, logbToAddSubgroup, toAddSubgroupIdentity, AddSubgroup.inf_relIndex_left]

theorem submoduleSupToAddSubgroupEq (A N : subringInProof_5 p m) : logbToAddSubgroup (A ⊔ N) N = logbToAddSubgroup A N := by
  rw [logbToAddSubgroup, logbToAddSubgroup, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_left]

private theorem castAddNeNatAdd {n : ℕ} (h : n ≠ 0) : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h

theorem nIdentity_11 {N'' : subringInProof_5 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ AtTopCondition_4 N'') :
    logbToAddSubgroup N N'' = logbToAddSubgroup N N' + logbToAddSubgroup N' N'' := by
  have a := submoduleNeZero_2 (A := N') (N := N'') (h.imp (leLowIff · h₂) id)
  have b := submoduleNeZero_2 (A := N) (N := N') (h.imp id (·.mono h₁))
  have e := AddSubgroup.relIndex_mul_relIndex (H := N''.toAddSubgroup) (K := N'.toAddSubgroup)
    (L := N.toAddSubgroup) h₁ h₂
  rw [logbToAddSubgroup, logbToAddSubgroup, logbToAddSubgroup, ← e, Nat.cast_mul,
    Real.logb_mul (castAddNeNatAdd a) (castAddNeNatAdd b), add_comm]

private theorem botEqLogb (A : subringInProof_5 p m) : logbToAddSubgroup A ⊥ = Real.logb p (Nat.card A) := by
  rw [logbToAddSubgroup, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  rfl

theorem botIdentity_10 (h : N.FG) (h' : N'.FG) :
    logbToAddSubgroup (N ⊔ N') ⊥ + logbToAddSubgroup (N ⊓ N') ⊥ = logbToAddSubgroup N ⊥ + logbToAddSubgroup N' ⊥ := by
  rw [nIdentity_11 (N := N ⊔ N') bot_le le_sup_left (Or.inl (h.sup h')),
    nIdentity_11 (N := N') (N' := N ⊓ N') bot_le inf_le_right (Or.inl h'), sup_comm N N', submoduleSupToAddSubgroupEq,
    inf_comm N N', addSubgroupInfRelIndexLeftEq]
  ring

private theorem botEqI_2 (g : stableGLModPow p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    logbToAddSubgroup (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) i) ⊥ = i := by
  have e : (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) i).toAddSubgroup =
      AddSubgroup.zmultiples ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • ResidueGeometry.column g l) := by
    refine le_antisymm (fun y hy => ?_)
      (AddSubgroup.zmultiples_le.2 (Submodule.mem_span_singleton_self _))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨r.val, ?_⟩
    change ((r.val : ℕ) : ℤ) • _ = r • _
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ZMod.natCast_zmod_val]
  have o : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • ResidueGeometry.column g l) = p ^ i := by
    rw [← AddOrderOfCoeIsComplIffTheory.addOrderOfEqPow (p := p) hi]
    have ex : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • ResidueGeometry.column g l =
        g.1.toLinearMap.toAddMonoidHom
          (Finsupp.singleAddHom l ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))) := by
      change _ = g.1 (Finsupp.single l _)
      rw [← Finsupp.smul_single_one, map_smul]
    rw [ex, addOrderOf_injective _ g.1.injective,
      addOrderOf_injective _ (Finsupp.single_injective l)]
  rw [botEqLogb]
  change Real.logb p (Nat.card (isHomogeneousMemAlgebraMap _ i).toAddSubgroup) = _
  rw [e, Nat.card_zmultiples, o, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (Fact.out : p.Prime).one_lt), mul_one]

theorem botEqSum (hj : ∀ l, j l ≤ m + 1) : logbToAddSubgroup (wittVector_3 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [show wittVector_3 g j = ⊥ from iSup_of_empty _, valueEqZero_595 le_rfl]; simp
  | succ d ih =>
    set A := wittVector_3 g fun l : Fin d => j l.castSucc
    set B := isHomogeneousMemAlgebraMap (ResidueGeometry.column g d) (j (Fin.last d))
    have e : wittVector_3 g j = A ⊔ B := by
      refine le_antisymm (iSup_le fun l => ?_)
        (sup_le (iSup_le fun l => le_iSup_of_le l.castSucc le_rfl)
          (le_iSup_of_le (Fin.last d) le_rfl))
      refine Fin.lastCases le_sup_right (fun l => le_sup_left.trans' (le_iSup_of_le l le_rfl)) l
    have hA : A ≤ wittVector_3 g fun _ : Fin d => m + 1 := by
      change wittVector_3 g (fun l : Fin d => j l.castSucc) ≤ _
      rw [AddOrderOfCoeIsComplIffTheory.wittVectorEqBox, AddOrderOfCoeIsComplIffTheory.wittVectorEqBox]
      exact AddOrderOfCoeIsComplIffTheory.boxBound fun l => by split_ifs <;> omega
    have disjointSpan : A ⊓ B = ⊥ := eq_bot_iff.2 <| (isComplGtAdd g d).inf_eq_bot ▸ inf_le_inf hA
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨d, Set.mem_Ici.2 le_rfl, rfl⟩)))
    have := botIdentity_10 (N := A) (N' := B) (submoduleFgISup g _) (submoduleFgSpanSingleton _ _)
    rw [← e, disjointSpan, valueEqZero_595 le_rfl, add_zero] at this
    rw [this, Fin.sum_univ_castSucc, ← ih fun l => hj _, ← botEqI_2 g d (hj _)]

theorem botEqI {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ} (hi : i ≤ m + 1) : logbToAddSubgroup (isHomogeneousMemAlgebraMap a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact botEqI_2 g 0 hi

theorem botIdentity_23 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logbToAddSubgroup N A' = logbToAddSubgroup (N ⊓ A) ⊥ ∧ logbToAddSubgroup ⊤ (N ⊔ A') = logbToAddSubgroup A N := by
  have disjointSpan : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
  have key : A ⊓ (N ⊔ A') = A ⊓ N := by
    have e : N ⊔ A' = N ⊓ A ⊔ A' := le_antisymm
      (sup_le (hN.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right inf_le_left _)
    rw [e, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
  refine ⟨?_, ?_⟩
  · rw [← addSubgroupInfRelIndexLeftEq N A']
    nth_rw 1 [hN]
    rw [submoduleSupToAddSubgroupEq, ← addSubgroupInfRelIndexLeftEq, disjointSpan]
  · rw [← show A ⊔ (N ⊔ A') = ⊤ from top_unique (h.sup_eq_top ▸ sup_le_sup_left le_sup_right A),
      submoduleSupToAddSubgroupEq, ← addSubgroupInfRelIndexLeftEq, key, addSubgroupInfRelIndexLeftEq]

end ArithmeticProofFramework.PrimePowerModules
