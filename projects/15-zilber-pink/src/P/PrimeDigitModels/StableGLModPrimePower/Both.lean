module

public import P.PrimeDigitModels.StableGLModPrimePower.VectorModPow

import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (renamingInProof_3 bothInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (dependsOnRangeImage equivPerm_4 equivPerm_7 renamingGt)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter

open scoped BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

variable {q : ℕ} {Γ Δ : Type}

private theorem coordIff {hq : 2 ≤ q} {l : ℕ} {ω ω' : MixedSampleSpace} :
    coordVar q l ω = coordVar q l ω' ↔ ω (coordIndex q l) = ω' (coordIndex q l) := by
  have lt : ∀ ω : MixedSampleSpace, (ω (coordIndex q l) : ℕ) < q := fun ω =>
    (ω (coordIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
  rw [coordVar, coordVar, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt
      (lt ω'), Fin.val_inj]

theorem locIdentity_4 (g g' : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar (g * g') Z = moveVar g (moveVar g' Z) := rfl

theorem iffBoth {a b : ℕ} : coordIndex q a = coordIndex q b ↔ a = b := ⟨congrArg Prod.snd, congrArg _⟩

theorem bothNe (a b : ℕ) : evenEmbedding a ≠ submoduleSubfieldZMod_4 b := by change 2 * a ≠ 2 * b + 1; omega

theorem iffDisjointDisjointRight {ι : ℕ ↪ ℕ} {d : ℕ} {n : MixedAlphabetIndex} :
    n ∈ coordIndices q ι d ↔ ∃ l < d, coordIndex q (ι l) = n := by
  simp [coordIndices, Finset.mem_image, Finset.mem_range]

theorem disjointDisjointRightNotMem (d l : ℕ) : coordIndex q (submoduleSubfieldZMod_4 l) ∉ coordIndices q evenEmbedding d := fun h => by
  obtain ⟨m, -, e⟩ := iffDisjointDisjointRight.1 h; exact bothNe m l (iffBoth.1 e)

private theorem rangeImageNotMem_3 (d l : ℕ) : coordIndex q (evenEmbedding l) ∉ coordIndices q submoduleSubfieldZMod_4 d := fun h => by
  obtain ⟨m, -, e⟩ := iffDisjointDisjointRight.1 h; exact bothNe l m (iffBoth.1 e).symm

theorem disjointInProof {ι : ℕ ↪ ℕ} {I : Finset MixedAlphabetIndex} (h : ∀ l, coordIndex q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (coordIndices q ι d) :=
  Finset.disjoint_right.2 fun _ hn => by obtain ⟨l, -, rfl⟩ := iffDisjointDisjointRight.1 hn; exact h l

theorem disjointInProof_7 (d d' : ℕ) : Disjoint (coordIndices q evenEmbedding d) (coordIndices q submoduleSubfieldZMod_4 d') :=
  disjointInProof (fun l => disjointDisjointRightNotMem d l) d'

theorem dependsOnCoord_2 {I : Finset MixedAlphabetIndex} {l : ℕ} (h : coordIndex q l ∈ I) : DependsOn (coordVar q l)
    (I : Set MixedAlphabetIndex) :=
  fun _ _ e => by simp only [coordVar, e _ h]

theorem gIdentity_18 (hq : 2 ≤ q) {g g' : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, coordIndex q l = n ∧ moveVar g (coordVar q l) = moveVar g' (coordVar q l)) : g = g' := by
  have off : ∀ {k : mixedRenamingGroup}, Renaming k.1 I → ∀ ω, ∀ n ∉ I, k.1.symm ω n = ω n :=
    fun {k} hk ω n hn =>
    congrFun (Renaming.zIdentity_2 hk (Finset.disjoint_singleton_right.2 hn) (Z := fun ω : MixedSampleSpace => ω n)
      (fun x y hxy => hxy n (by simp))) ω
  have e : g.1.symm = g'.1.symm := by
    refine Equiv.ext fun ω => funext fun n => ?_
    by_cases hn : n ∈ I
    · obtain ⟨l, rfl, hl⟩ := h n hn
      exact (coordIff (hq := hq)).1 (congrFun hl ω)
    · rw [off hg ω n hn, off hg' ω n hn]
  exact Subtype.ext (by simpa using congrArg Equiv.symm e)

theorem sumIdentity_217 {ι : ℕ ↪ ℕ} {g : mixedRenamingGroup} {a : ℕ →₀ ZMod q} {f : ℕ → MixedSampleSpace → ZMod q}
    (h : ∀ l ∈ a.support, moveVar g (coordVar q (ι l)) = f l) :
    moveVar g (linearForm q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => show (a.sum fun l c => c * coordVar q (ι l) (g.1.symm ω)) = _ from
    Finsupp.sum_congr fun l hl => by rw [← h l hl]; rfl

theorem submoduleHA [Fintype Γ] [Fintype Δ] {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ}
    (h : IsUniformLocal (pairVariables A B)) : IsUniformLocal (pairVariables B A) :=
  ExportDependsOnTheory.submoduleIndep h (Equiv.prodComm Γ Δ)

theorem updateGt [Fintype Γ] [AddCommGroup Γ] {A B : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables A B)) :
    IsUniformLocal (pairVariables (fun ω => A ω + B ω) B) :=
  ExportDependsOnTheory.submoduleIndep h
    ⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩

theorem bothInProof [Fintype Γ] {A B : MixedSampleSpace → Γ} (hA : IsUniformLocal A) (hB : IsUniformLocal B) : SameLaw A B :=
  ExportDependsOnTheory.bothInProof hA hB

def both (q : ℕ) (s : Finset ℕ) : Finset MixedAlphabetIndex :=
  (s.image fun l => coordIndex q (evenEmbedding l)) ∪ s.image fun l => coordIndex q (submoduleSubfieldZMod_4 l)

theorem bothIff {s : Finset ℕ} {n : MixedAlphabetIndex} :
    n ∈ both q s ↔ ∃ l ∈ s, coordIndex q (evenEmbedding l) = n ∨ coordIndex q (submoduleSubfieldZMod_4 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]

theorem coordIdentity_3 {g : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) {l : ℕ}
    (h : coordIndex q l ∉ I) :
    moveVar g (coordVar q l) = coordVar q l :=
  Renaming.zIdentity_2 hg (Finset.disjoint_singleton_right.2 h)
      (dependsOnCoord_2 (Finset.mem_singleton_self _))

private theorem rangeImageSubsetBoth (d : ℕ) :
    coordIndices q evenEmbedding d ⊆ both q (Finset.range d) ∧ coordIndices q submoduleSubfieldZMod_4 d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := iffDisjointDisjointRight.1 hn <;>
    exact bothIff.2 ⟨l, by simpa using hl, by simp⟩

def RenamingBothCondition (q : ℕ) (s : Finset ℕ) (σ : mixedRenamingGroup) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  moveVar σ (coordVar q (evenEmbedding l)) = (fun ω => coordVar q (evenEmbedding l) ω + coordVar q (submoduleSubfieldZMod_4 l) ω) ∧
    moveVar σ (coordVar q (submoduleSubfieldZMod_4 l)) = coordVar q (submoduleSubfieldZMod_4 l)

theorem rangeIff_7 {p j d : ℕ} {σ : mixedRenamingGroup} :
    RenamingRangeImageCondition p j d σ ↔ RenamingBothCondition (p ^ (j + 1)) (Finset.range d) σ := by
  have e : coordIndices (p ^ (j + 1)) evenEmbedding d ∪ coordIndices (p ^ (j + 1)) submoduleSubfieldZMod_4 d =
      both (p ^ (j + 1)) (Finset.range d) := by
    ext n; simp only [Finset.mem_union, iffDisjointDisjointRight, bothIff, Finset.mem_range]; grind
  simp only [RenamingRangeImageCondition, RenamingBothCondition, e, Finset.mem_range]

theorem coordGt_4 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    IsUniformLocal (pairVariables (fun ω (l : s) => coordVar q (evenEmbedding l) ω) fun ω (l : s) => coordVar q (submoduleSubfieldZMod_4 l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (fun l => evenEmbedding l) fun l => submoduleSubfieldZMod_4 l,
    (evenEmbedding.injective.comp Subtype.val_injective).sumElim (submoduleSubfieldZMod_4.injective.comp Subtype.val_injective)
      fun a b => bothNe a b⟩
  exact ExportDependsOnTheory.submoduleIndep (coordGt hq i) (Equiv.sumArrowEquivProdArrow _ _ _)

private def zMod_11 (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem zModEqFinsupp_6 {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    zMod_11 q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [zMod_11]

private theorem zModEqZero_13 {s : Finset ℕ} (x : ℕ →₀ ZMod q) : zMod_11 q s (zMod_11 q s x) = 0 := by
  have h : ∀ a b : ℕ, (2 * a + 1 = 2 * b) ↔ False := fun a b => iff_false_intro (by omega)
  simp [zModEqFinsupp_6, h]

private theorem zModEqZero_16 {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    zMod_11 q s (Finsupp.single m 1) = 0 := by
  rw [zModEqFinsupp_6]; exact Finset.sum_eq_zero fun l hl => by simp [h l hl]

private theorem zModEqFinsupp_5 {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    zMod_11 q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [zModEqFinsupp_6,
    Finset.sum_eq_single l (fun b _ hb => by simp [Finsupp.single_apply]; omega) (absurd hl)]
  simp

private def subgroupZMod_76 (q : ℕ) (s : Finset ℕ) : stableGL (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + zMod_11 q s) (1 - zMod_11 q s)
    (LinearMap.ext fun x => by simp [zModEqZero_13]) (LinearMap.ext fun x => by simp [zModEqZero_13]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn => by
      have h : ∀ l ∈ s, n ≠ 2 * l := fun l hl => by
        have := Finset.le_sup (f := id) hl; simp only [id] at this; omega
      simp [zModEqZero_16 h]⟩⟩

private theorem subgroupZModEqZMod_2 {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    (subgroupZMod_76 q s).1 x = x + zMod_11 q s x := rfl

theorem existsDependsOnCoord [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, RenamingBothCondition q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := subgroupZMod_76 q s
  let T := s.image (fun l => 2 * l) ∪ s.image (fun l => 2 * l + 1)
  have hc : ∀ m, coordVar q m = linearForm q ι (Finsupp.single m 1) := fun m => (finsuppEqCoord ι m).symm
  have hfix : ∀ m ∉ T, g.1 (Finsupp.single m 1) = Finsupp.single m 1 := fun m hm => by
    rw [subgroupZModEqZMod_2, zModEqZero_16 fun l hl e => hm (by simp [T, e, hl]), add_zero]
  have hsupp : ∀ m ∈ T, (g.1 (Finsupp.single m 1)).support ⊆ T := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    · rw [subgroupZModEqZMod_2, zModEqFinsupp_5 hl]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [subgroupZModEqZMod_2, zModEqZero_16 (m := 2 * l + 1) fun l' _ => by omega, add_zero]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)
  have hT : T.image (fun m => coordIndex q (ι m)) ⊆ both q s := by
    simp only [T, Finset.image_union, Finset.image_image]; exact subset_rfl
  refine ⟨stableGLToRenaming q ι g, Renaming.mono (renamingGt ι hq hfix) (Finset.union_subset hT
    ((Finset.image_subset_image (Finset.biUnion_subset.2 hsupp)).trans hT)),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [hc (evenEmbedding l), matrixZModIdentity_2 ι hq, show evenEmbedding l = 2 * l from rfl, subgroupZModEqZMod_2,
      zModEqFinsupp_5 hl, formEqSym,
      finsuppEqCoord, finsuppEqCoord]
    rfl
  · rw [hc (submoduleSubfieldZMod_4 l), matrixZModIdentity_2 ι hq, show submoduleSubfieldZMod_4 l = 2 * l + 1 from rfl, subgroupZModEqZMod_2,
      zModEqZero_16 (m := 2 * l + 1) fun l' _ => by omega, add_zero, finsuppEqCoord]

namespace RenamingBothCondition

variable {s t : Finset ℕ} {σ σ' : mixedRenamingGroup}

theorem addIdentity_127 (h : RenamingBothCondition q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    moveVar σ (linearForm q evenEmbedding a) = fun ω => linearForm q evenEmbedding a ω + linearForm q submoduleSubfieldZMod_4 a ω := by
  funext ω
  simp only [moveVar, Function.comp, linearForm, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem sumIdentityEq (h : RenamingBothCondition q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    moveVar σ (linearForm q submoduleSubfieldZMod_4 a) = linearForm q submoduleSubfieldZMod_4 a := by
  funext ω
  simp only [moveVar, Function.comp, linearForm, Finsupp.sum]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).2 ω)

end RenamingBothCondition

theorem matrixZModEqFinsupp (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : stableGL (ZMod q)) (l : ℕ) :
    moveVar (stableGLToRenaming q ι g) (coordVar q (ι l)) = linearForm q ι (g.1 (Finsupp.single l 1)) := by
  rw [← finsuppEqCoord ι l, matrixZModIdentity_2 ι hq]

theorem RenamingBothCondition.specIdentity_2 (hq : 2 ≤ q) {d : ℕ} {σ : mixedRenamingGroup} (h : RenamingBothCondition q (Finset.range d) σ)
    {g : stableGL (ZMod q)}
    (hg : stableGL.ActsBelow g d) : σ * (stableGLToRenaming q evenEmbedding g * stableGLToRenaming q submoduleSubfieldZMod_4 g) = stableGLToRenaming q evenEmbedding g * stableGLToRenaming q submoduleSubfieldZMod_4 g * σ := by
  have hE := renamingMatrixZMod evenEmbedding hq hg
  have hO := renamingMatrixZMod submoduleSubfieldZMod_4 hq hg
  have hLocEqCoord : ∀ l, moveVar (stableGLToRenaming q submoduleSubfieldZMod_4 g) (coordVar q (evenEmbedding l)) = coordVar q (evenEmbedding l) :=
    fun l => coordIdentity_3 hO (rangeImageNotMem_3 d l)
  have hLocEqCoord_2 : ∀ l, moveVar (stableGLToRenaming q evenEmbedding g) (coordVar q (submoduleSubfieldZMod_4 l)) = coordVar q (submoduleSubfieldZMod_4 l) :=
    fun l => coordIdentity_3 hE (disjointDisjointRightNotMem d l)
  have hLocIdentity_27 : ∀ l < d, moveVar (stableGLToRenaming q evenEmbedding g) (linearForm q submoduleSubfieldZMod_4 (g.1 (Finsupp.single l 1))) =
      linearForm q submoduleSubfieldZMod_4 (g.1 (Finsupp.single l 1)) := fun l hl =>
    Renaming.zIdentity_2 hE (disjointInProof_7 d d) (dependsOnRangeImage submoduleSubfieldZMod_4 (hg.2 l hl))
  have sub := rangeImageSubsetBoth (q := q) d
  have hRenamingIdentity := Renaming.mul (hE.mono sub.1) (hO.mono sub.2)
  refine gIdentity_18 hq (Renaming.mul h.1 hRenamingIdentity) (Renaming.mul hRenamingIdentity h.1) fun n hn => ?_
  obtain ⟨l, hl, rfl | rfl⟩ := bothIff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [locIdentity_4] <;>
    have hl' := Finset.mem_range.1 hl
  · have vadd : ∀ (k : mixedRenamingGroup) (Z Z' : MixedSampleSpace → ZMod q),
        moveVar k (fun ω => Z ω + Z' ω) = fun ω => moveVar k Z ω + moveVar k Z' ω :=
      fun _ _ _ => rfl
    rw [hLocEqCoord, matrixZModEqFinsupp hq, h.addIdentity_127 (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, hLocEqCoord, matrixZModEqFinsupp
        hq, matrixZModEqFinsupp hq,
      hLocIdentity_27 l hl']
  · rw [matrixZModEqFinsupp hq, hLocIdentity_27 l hl', h.sumIdentityEq (hg.2 l hl'), (h.2 l hl).2, matrixZModEqFinsupp hq,
      hLocIdentity_27 l hl']

def matrixGeneralLinearGroup (q d : ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n

theorem iteEqLeftMulModRightEq {d l : ℕ} (h : l < d) : matrixGeneralLinearGroup q d (coordIndex q (evenEmbedding l)) = coordIndex q (submoduleSubfieldZMod_4 l) := by
  simp only [matrixGeneralLinearGroup, coordIndex, show evenEmbedding l = 2 * l from rfl, show submoduleSubfieldZMod_4 l = 2 * l + 1 from rfl]
  simp [show 2 * l < 2 * d by omega]; rfl

theorem iteEqLeftIteEqRightEq_3 {d l : ℕ} (h : l < d) : matrixGeneralLinearGroup q d (coordIndex q (submoduleSubfieldZMod_4 l)) = coordIndex q (evenEmbedding l) := by
  simp only [matrixGeneralLinearGroup, coordIndex, show evenEmbedding l = 2 * l from rfl, show submoduleSubfieldZMod_4 l = 2 * l + 1 from rfl]
  simp [show 2 * l + 1 < 2 * d by omega, show (2 * l + 1) % 2 = 1 by omega]; rfl

theorem iteEqLeftIteEqRightEq_2 (d : ℕ) (n : MixedAlphabetIndex) : (matrixGeneralLinearGroup q d n).1 = n.1 := by
  unfold matrixGeneralLinearGroup
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d <;> simp [h]

theorem nIdentity_18 {d : ℕ} {n : MixedAlphabetIndex} (h : n ∉ both q (Finset.range d)) :
    matrixGeneralLinearGroup q d n = n := by
  obtain ⟨a, b⟩ := n
  refine if_neg fun hab => h (bothIff.2 ?_)
  obtain ⟨ha, hb⟩ : a = q - 2 ∧ b < 2 * d := hab
  subst ha
  refine ⟨b / 2, Finset.mem_range.2 (by omega), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  exacts [.inl (Prod.ext rfl (show 2 * (b / 2) = b by omega)),
    .inr (Prod.ext rfl (show 2 * (b / 2) + 1 = b by omega))]

theorem involutiveInProof_3 (q d : ℕ) : Function.Involutive (matrixGeneralLinearGroup q d) := by
  rintro ⟨a, b⟩
  by_cases h1 : a = q - 2
  · by_cases h2 : b < 2 * d
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have : b + 1 < 2 * d := by omega
        have : (b + 1) % 2 = 1 := by omega
        simp [matrixGeneralLinearGroup, h1, h2, hb, *]; rfl
      · have : b - 1 < 2 * d := by omega
        have : (b - 1) % 2 = 0 := by omega
        have : b - 1 + 1 = b := by omega
        simp [matrixGeneralLinearGroup, h1, h2, hb, *]; rfl
    · simp [matrixGeneralLinearGroup, h2]; rfl
  · simp [matrixGeneralLinearGroup, h1]; rfl

theorem matrixZModIdentity_10 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : mixedRenamingGroup,
    (∀ g : stableGL (ZMod q), stableGL.ActsBelow g d → τ * stableGLToRenaming q evenEmbedding g = stableGLToRenaming q submoduleSubfieldZMod_4 g * τ) ∧ ∀ l < d,
      (coordinatePartition {coordIndex q (evenEmbedding l)}).move τ.1 = coordinatePartition {coordIndex q (submoduleSubfieldZMod_4 l)} ∧
        (outsidePartition {coordIndex q (evenEmbedding l)}).move τ.1 = outsidePartition {coordIndex q (submoduleSubfieldZMod_4 l)} := by
  let t : ℕ → Equiv.Perm ℕ := fun k =>
    Function.Involutive.toPerm (fun m => (matrixGeneralLinearGroup q d (k, m)).2) fun m => by
    change (matrixGeneralLinearGroup q d (k, (matrixGeneralLinearGroup q d (k, m)).2)).2 = m
    rw [show ((k, (matrixGeneralLinearGroup q d (k, m)).2) : MixedAlphabetIndex) = matrixGeneralLinearGroup q d (k, m) from Prod.ext
        (iteEqLeftIteEqRightEq_2 (q := q) d (k, m)).symm rfl]
    exact congrArg Prod.snd (involutiveInProof_3 q d ((k, m) : MixedAlphabetIndex))
  have ht : equivPerm_4 t = matrixGeneralLinearGroup q d := funext fun n => Prod.ext (iteEqLeftIteEqRightEq_2 (q := q) d n).symm rfl
  have inv : ∀ n, equivPerm_4 t (equivPerm_4 t n) = n := fun n => by rw [ht]; exact involutiveInProof_3 q d n
  have hτ : Renaming (equivPerm_7 t) (both q (Finset.range d)) :=
    ExportDependsOnTheory.renamingInProof_3 inv fun n hn => ht ▸ nIdentity_18 hn
  let τ : mixedRenamingGroup := ⟨equivPerm_7 t, _, hτ⟩
  have hc : ∀ m, moveVar τ (coordVar q m) = coordVar q (matrixGeneralLinearGroup q d (coordIndex q m)).2 := fun m => rfl
  have subalgebraMatrixOfReal : ∀ l < d, moveVar τ (coordVar q (evenEmbedding l)) = coordVar q (submoduleSubfieldZMod_4 l) := fun l hl => by
    rw [hc, iteEqLeftMulModRightEq hl]; rfl
  have isAdicCompleteSpan : ∀ l < d, moveVar τ (coordVar q (submoduleSubfieldZMod_4 l)) = coordVar q (evenEmbedding l) := fun l hl => by
    rw [hc, iteEqLeftIteEqRightEq_3 hl]; rfl
  refine ⟨τ, fun g hg => ?_, fun l hl => ⟨?_, ?_⟩⟩
  · have hE := renamingMatrixZMod evenEmbedding hq hg
    have hO := renamingMatrixZMod submoduleSubfieldZMod_4 hq hg
    have sub := rangeImageSubsetBoth (q := q) d
    refine gIdentity_18 hq (Renaming.mul hτ (hE.mono sub.1)) (Renaming.mul (hO.mono sub.2) hτ)
      fun n hn => ?_
    obtain ⟨l, hl, rfl | rfl⟩ := bothIff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [locIdentity_4] <;>
      have hl' := Finset.mem_range.1 hl
    · rw [subalgebraMatrixOfReal l hl', matrixZModEqFinsupp hq, matrixZModEqFinsupp hq,
        sumIdentity_217 fun m hm => subalgebraMatrixOfReal m (Finset.mem_range.1 (hg.2 l hl' hm))]
      rfl
    · rw [isAdicCompleteSpan l hl', coordIdentity_3 hE (disjointDisjointRightNotMem d l), isAdicCompleteSpan l hl',
        coordIdentity_3 hO (rangeImageNotMem_3 d l)]
  · ext a b
    simp only [ElimCondition.elimInrIff, ElimCondition.valuationBoundIff, Finset.mem_singleton, forall_eq]
    have key : ∀ {x y : MixedAlphabetIndex}, x = y → (a x = b x ↔ a y = b y) := by rintro x y rfl; rfl
    exact key (show equivPerm_4 t (coordIndex q (evenEmbedding l)) = coordIndex q (submoduleSubfieldZMod_4 l) by rw [ht, iteEqLeftMulModRightEq hl])
  · ext a b
    simp only [ElimCondition.elimInrIff, ElimCondition.iffElimCondition, Finset.mem_singleton]
    have e : ∀ n, equivPerm_4 t n = coordIndex q (evenEmbedding l) ↔ n = coordIndex q (submoduleSubfieldZMod_4 l) := fun n =>
      ⟨fun h' => (inv n).symm.trans (by rw [show equivPerm_4 t n = _ from h', ht, iteEqLeftMulModRightEq hl]),
        fun h' => by rw [show n = _ from h', ht, iteEqLeftIteEqRightEq_3 hl]⟩
    constructor
    · intro H n hn
      have := H (equivPerm_4 t n) fun h' => hn ((e n).1 h')
      have key : ∀ {x y : MixedAlphabetIndex}, x = y → (a x = b x → a y = b y) := by
        rintro x y rfl; exact id
      exact key (inv n) this
    · intro H n hn
      exact H _ fun h' =>
        hn ((inv n).symm.trans (by rw [show equivPerm_4 t n = _ from h', ht, iteEqLeftIteEqRightEq_3 hl]))

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
