module

public import P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
public import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

open Filter Finsupp
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

abbrev subringInProof_85 (p m : ℕ) (S : Set ℕ) : subringInProof_5 p m := Finsupp.supported _ _ S

theorem valueEqZero_135 {S : Set ℕ} {v : VectorModPow p m} : v ∈ subringInProof_85 p m S ↔ ∀ l, l ∉ S → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem submoduleSubfieldMemSubring {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (basisVec l : VectorModPow p m) ∈ subringInProof_85 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem subringBound_6 {S T : Set ℕ} (h : S ⊆ T) : subringInProof_85 p m S ≤ subringInProof_85 p m T :=
  Finsupp.supported_mono h

theorem subringLeN {S : Set ℕ} {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} {N : subringInProof_5 p m}
    (h : ∀ l ∈ S, f (basisVec l) ∈ N) : (subringInProof_85 p m S).map f ≤ N := by
  rw [subringInProof_85, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  exact fun _ ⟨l, hl, e⟩ => e ▸ h l hl

theorem coeInjectiveImageCongrEq {B : subringInProof_5 p m} {f g : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m}
    (h : ∀ v ∈ B, f v = g v) : B.map f = B.map g := by
  ext
  exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

theorem bLeSubring {B : subringInProof_5 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ subringInProof_85 p m s := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v hvImpl => valueEqZero_135.2 fun l hl =>
    Finsupp.notMem_support_iff.1 fun h' => hl (Finset.mem_biUnion.2 ⟨v, hvImpl, h'⟩)⟩

theorem addEqSym (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def mvPolynomialIffMatrix (S : Set ℕ) [DecidablePred (· ∈ S)] : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem subringConditionMem (S : Set ℕ) [DecidablePred (· ∈ S)] (v : VectorModPow p m) (l : ℕ) :
    mvPolynomialIffMatrix S v l = if l ∈ S then v l else 0 := rfl

theorem vIdentity_47 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : VectorModPow p m} (h : v ∈ subringInProof_85 p m S) :
    mvPolynomialIffMatrix S v = v := by
  ext l
  rw [subringConditionMem]
  split_ifs with hl
  exacts [rfl, (valueEqZero_135.1 h l hl).symm]

theorem valueEqZero_669 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : VectorModPow p m}
    (h : v ∈ subringInProof_85 p m Sᶜ) : mvPolynomialIffMatrix S v = 0 := by
  ext l
  rw [subringConditionMem]
  split_ifs with hl
  exacts [valueEqZero_135.1 h l (not_not.2 hl), rfl]

theorem subringConditionEq (a : ℕ) (v : VectorModPow p m) (l : ℕ) : continuousLinearMapProj a v l = if l = a then 0 else v l := by
  rcases eq_or_ne l a with rfl | h
  · simp [continuousLinearMapProj]
  · simp [continuousLinearMapProj, Finsupp.single_apply, h, h.symm]

def subgroupZMod_15 (φ : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m) (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0) : stableGLModPow p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change basisVec l + φ (basisVec l) = basisVec l
      rw [hl, add_zero]⟩

theorem subgroupZMod_69 {φ : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (basisVec l) ∈ subringInProof_44 p m k (k l)) :
    SubringSubmoduleSubfieldCondition (subgroupZMod_15 φ h2 h0) k k := fun c => by
  have hN : ∀ v ∈ subringInProof_44 p m k c, φ v ∈ subringInProof_44 p m k c := fun v hvImpl =>
    subringLeN (S := {l | k l = c}) (fun l hl => hl ▸ hk l) (Submodule.mem_map_of_mem hvImpl)
  refine submoduleLinearEquivEq fun v => ⟨fun h => ?_, fun h => add_mem h (hN v h)⟩
  change v + φ v ∈ _ at h
  simpa [h2] using sub_mem h (hN _ h)

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem neZeroPowNeZero_2 {N N' : subringInProof_5 p m} (h : N'.FG) (le : N ≤ N') : N.FG :=
  Submodule.FG.of_le h le

namespace SubfieldActSubgroupZModModulesData
namespace SubringCondition_6
variable {k k' : ℕ →₀ ℤ} {B : subringInProof_5 p m}

theorem congr (hB : B.FG) (e : B ≤ subringInProof_85 p m {l | k l = k' l}) (h : X.SubringCondition_6 k B) :
    X.SubringCondition_6 k' B := by
  simpa using h.add (subringCondition_2 (.inl hB) (leAntisymmLeISupOfLe (c := 0) fun v hvImpl =>
    valueEqZero_110.2 fun l hl => valueEqZero_135.1 (e hvImpl) l fun h' => hl (by simp [show k l = k' l from h']))
    : X.SubringCondition_6 (k' - k) B)

theorem aevalElim (hB : B.FG) (h : X.SubringCondition_6 k B) (s : Finset ℕ) : X.SubringCondition_6 k (B.map (mvPolynomialIffMatrix (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    rw [coeInjectiveImageCongrEq (g := LinearMap.id) fun v _ => by ext l; simp [subringConditionMem], Submodule.map_id]
  | insert a s ha ih =>
    convert (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_ using 1
    · rw [← Submodule.map_comp]
      refine coeInjectiveImageCongrEq fun v _ => ?_
      ext l
      by_cases hl : l = a <;> by_cases hs : l ∈ s <;> simp [subringConditionMem, subringConditionEq, hl, hs]
    · rintro _ ⟨v, -, rfl⟩
      refine valueEqZero_135.2 fun l hl => ?_
      obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
      simp [subringConditionEq]

theorem aevalEqRange (hB : B.FG) (h : X.SubringCondition_6 k B) (s : Finset ℕ) : X.SubringCondition_6 k (B ⊓ subringInProof_85 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have e : B ⊓ subringInProof_85 p m (↑(insert a s))ᶜ = B ⊓ subringInProof_85 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, valueEqZero_135, subgroupZModIff, Set.mem_compl_iff, not_not,
        Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      exact ⟨fun ⟨hvImpl, h⟩ => ⟨⟨hvImpl, fun l hl => h l (.inr hl)⟩, h a (.inl rfl)⟩,
        fun ⟨⟨hvImpl, h⟩, ha⟩ => ⟨hvImpl, fun l hl => hl.elim (· ▸ ha) (h l)⟩⟩
    rw [e]
    refine (ih.degreeOfLeN (neZeroPowNeZero_2 hB inf_le_left) a).congr
      (neZeroPowNeZero_2 hB (inf_le_left.trans inf_le_left)) fun v hvImpl => valueEqZero_135.2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
    exact subgroupZModIff.1 hvImpl.2

theorem submoduleInProof_272 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ subringInProof_85 p m s)
    {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (hf : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_85 p m (↑s)ᶜ)
    (hk : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_44 p m k (k l)) (h : X.SubringCondition_6 k B) : X.SubringCondition_6 k (B.map f) := by
  have fs : ∀ {w : VectorModPow p m}, w ∈ subringInProof_85 p m s → f w ∈ subringInProof_85 p m (↑s)ᶜ := fun hw =>
    subringLeN hf (Submodule.mem_map_of_mem hw)
  have flipCondition : ∀ w : VectorModPow p m, mvPolynomialIffMatrix (↑s) w ∈ subringInProof_85 p m s := fun w =>
    valueEqZero_135.2 fun _ hl => if_neg hl
  have h2 : ∀ v, (f ∘ₗ mvPolynomialIffMatrix (↑s)) ((f ∘ₗ mvPolynomialIffMatrix (↑s)) v) = 0 := fun v => by
    simp only [LinearMap.comp_apply]
    rw [valueEqZero_669 (fs (flipCondition v)), map_zero]
  have h0 : ∀ᶠ l in atTop, (f ∘ₗ mvPolynomialIffMatrix (↑s)) (basisVec l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => by
      rw [LinearMap.comp_apply, valueEqZero_669 (submoduleSubfieldMemSubring (S := (↑s)ᶜ)
        fun h => (Finset.le_sup (f := id) h).not_gt hl), map_zero]
  have hg : SubringSubmoduleSubfieldCondition (subgroupZMod_15 _ h2 h0) k k := subgroupZMod_69 h2 h0 fun l => by
    by_cases hl : l ∈ s
    · rw [LinearMap.comp_apply, vIdentity_47 (submoduleSubfieldMemSubring (S := ↑s) hl)]
      exact hk l hl
    · rw [LinearMap.comp_apply, valueEqZero_669 (submoduleSubfieldMemSubring (S := (↑s)ᶜ) hl), map_zero]
      exact zero_mem _
  convert (h.map hg (.inl hB)).aevalElim (hB.map _) s using 1
  rw [← Submodule.map_comp]
  refine coeInjectiveImageCongrEq fun v hvImpl => ?_
  have hv' := hs hvImpl
  change f v = mvPolynomialIffMatrix (↑s)ᶜ (v + (f ∘ₗ mvPolynomialIffMatrix ↑s) v)
  rw [LinearMap.comp_apply, vIdentity_47 hv', map_add,
    valueEqZero_669 (by rwa [compl_compl]), zero_add, vIdentity_47 (fs hv')]
end SubringCondition_6
end SubfieldActSubgroupZModModulesData
end ArithmeticProofFramework.PrimePowerModules
