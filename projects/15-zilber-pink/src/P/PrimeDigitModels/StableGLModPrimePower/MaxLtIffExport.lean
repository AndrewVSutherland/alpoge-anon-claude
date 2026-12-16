module

public import P.GaloisReductionEstimates.LiftingModels.MatrixSubmoduleZMod

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ArithmeticAction

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (move existsCharZeroIsAlgClosed)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (moveLoc)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory (coordIff)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (unionIdentity_2 renamingGt)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def mvPolynomialDvdAeval (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : stableGLModPow p j :=
  let t : VectorModPow p j →ₗ[ZMod (p ^ (j + 1))] VectorModPow p j :=
    (Finsupp.lapply a).smulRight (basisVec b) + (Finsupp.lapply c).smulRight (basisVec d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem submoduleSubfieldIdentity {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : VectorModPow p j) :
    (mvPolynomialDvdAeval p j h).1 x = x + (x a • basisVec b + x c • basisVec d) := rfl

def finsuppDomLCongr (p j a b : ℕ) : stableGLModPow p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem equivIdentity (a b l : ℕ) : (finsuppDomLCongr p j a b).1 (basisVec l) = basisVec (Equiv.swap a b l) := by
  simp [finsuppDomLCongr]

def subgroupZMod_7 (p j i : ℕ) : stableGLModPow p j :=
  mvPolynomialDvdAeval p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def subgroupZMod_12 (p j i : ℕ) : stableGLModPow p j :=
  mvPolynomialDvdAeval p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def subgroupZMod_13 (p j i : ℕ) : stableGLModPow p j := finsuppDomLCongr p j 0 (2 * i + 2) * finsuppDomLCongr p j 1 (2 * i + 3)

theorem finrankIdentityIdentity (g h : stableGLModPow p j) (l : ℕ) : column (g * h) l = g.1 (column h l) := rfl

theorem finrankIdentityEqSubmoduleSubfield (i : ℕ) : column (subgroupZMod_7 p j i) (2 * i + 2) = basisVec 0 + basisVec (2 * i + 2) ∧
    column (subgroupZMod_7 p j i) (2 * i + 3) = basisVec 1 + basisVec (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → column (subgroupZMod_7 p j i) l = basisVec l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [column, subgroupZMod_7, submoduleSubfieldIdentity, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem finrankIdentityEqSubmoduleSubfield_3 (i : ℕ) :
    column (subgroupZMod_12 p j i) 0 = basisVec 0 + basisVec (2 * i + 2) ∧ column (subgroupZMod_12 p j i) 1 = basisVec 1 + basisVec (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → column (subgroupZMod_12 p j i) l = basisVec l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [column, subgroupZMod_12, submoduleSubfieldIdentity, *]

theorem finrankIdentityEqSubmoduleSubfield_2 (i : ℕ) :
    column (subgroupZMod_13 p j i) 0 = basisVec (2 * i + 2) ∧ column (subgroupZMod_13 p j i) 1 = basisVec (2 * i + 3) ∧
    column (subgroupZMod_13 p j i) (2 * i + 2) = basisVec 0 ∧ column (subgroupZMod_13 p j i) (2 * i + 3) = basisVec 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → column (subgroupZMod_13 p j i) l = basisVec l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [subgroupZMod_13, finrankIdentityIdentity, equivIdentity, Equiv.swap_apply_def, *]

end Frames

theorem locEqSubmoduleZMod (g : stableGLModPow p j) (a : VectorModPow p j) : moveVar (stableGLToRenaming _ evenEmbedding g) (evenForm a) = evenForm (g.1 a) :=
  matrixZModIdentity_2 evenEmbedding (powBoundInProof_21 p j) g a

def matrixZModSubgroupZMod_2 (g : stableGLModPow p j) (a b : ℕ) : FamElimInrDepNilData := ⟨stableGLToRenaming _ evenEmbedding g, flatInProof p j a b⟩

private theorem locIdentity_12 (g : stableGLModPow p j) (a b : ℕ) :
    moveVar (stableGLToRenaming _ evenEmbedding g) (pairVariables (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)) = pairVariables (evenForm (column g a)) (evenForm (column g b)) := by
  simp only [column, ← locEqSubmoduleZMod]; rfl

theorem submoduleZModFinrankIdentity_5 (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) :
    (matrixZModSubgroupZMod_2 g a b).Is (pairVariables (evenForm (column g a)) (evenForm (column g b))) := by
  simpa [FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul, matrixZModSubgroupZMod_2, locIdentity_12] using
    ExportDependsOnTheory.moveLoc (generalPositionSubmoduleZMod (p := p) (j := j) h).is (stableGLToRenaming _ evenEmbedding g)

theorem matrixZModTopIdentityEq (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) :
    (matrixZModSubgroupZMod_2 g a b).existsCharZeroIsAlgClosed W = (matrixZModSubgroupZMod evenEmbedding g a).existsCharZeroIsAlgClosed W ⊞₂ (matrixZModSubgroupZMod evenEmbedding g b).existsCharZeroIsAlgClosed W := by
  simp only [FamElimInrDepNilData.existsCharZeroIsAlgClosed, matrixZModSubgroupZMod_2, matrixZModSubgroupZMod, flatInProof]
  rw [unionIdentity_2 (by simpa [iffInjectivePrime (p := p) (j := j)] using h)]
  exact W.subgroupEquivNatAbsEq_2 _ _ _

theorem submoduleZModFinrankIdentity (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) :
    IsUniformLocal (pairVariables (evenForm (column g a)) (evenForm (column g b))) :=
  locIdentity_12 g a b ▸ (generalPositionSubmoduleZMod (p := p) (j := j) h).valuationIdentity_2.locInProof (stableGLToRenaming _ evenEmbedding g)

theorem subgroupZModEqSubmoduleZMod (i : ℕ) : (matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).existsCharZeroIsAlgClosed W = submoduleZMod_24 W j (2 * i + 2) (2 * i + 3) := by
  have hJImpl := generalPositionSubmoduleZMod (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (flatInProof p j 0 1) (flatInProof p j (2 * i + 2) (2 * i + 3)) :=
    disjointInProof_3 (by omega)
  have hR : Renaming (stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i)).1
      (flatInProof p j 0 1 ∪ flatInProof p j (2 * i + 2) (2 * i + 3)) := by
    refine (renamingGt evenEmbedding (powBoundInProof_21 p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (finrankIdentityEqSubmoduleSubfield i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [flatInProof, oneLeMulOfOneLeOfOneLe_2]
      · simp only [subgroupZMod_7, submoduleSubfieldIdentity, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [flatInProof, oneLeMulOfOneLeOfOneLe_2]
  simp only [FamElimInrDepNilData.existsCharZeroIsAlgClosed, matrixZModSubgroupZMod_2]
  rw [hJImpl.unionIdentity hd]
  have existsNumberFieldFinrank : stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i) • negCoordinateFiltration W (flatInProof p j 0 1 ∪ flatInProof p j (2 * i + 2) (2 * i + 3)) =
      negCoordinateFiltration W (flatInProof p j 0 1 ∪ flatInProof p j (2 * i + 2) (2 * i + 3)) :=
    (FamElimInrDepNilData.subIdentityBackEq (B := ⟨_, _⟩) (B' := FamElimInrDepNilData.cardLeMul _) hR.valuationBoundIdentity.2).trans (one_smul _ _)
  rw [show ∀ (g : mixedRenamingGroup) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.subgroupEquivNatAbsEq_2, existsNumberFieldFinrank,
    locIdentity _ hJImpl.is.detLog, submoduleZMod_24, generalPosition_2]
  congr 2
  rw [locIdentity_12, (finrankIdentityEqSubmoduleSubfield i).1, (finrankIdentityEqSubmoduleSubfield i).2.1]
  funext ω
  exact Prod.ext (by simp [formEqSym]) (by simp [formEqSym])

theorem subgroupZModSubmoduleZMod (i : ℕ) : (matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).Is (submoduleZMod_9 p j 0 1) := by
  have := submoduleZModFinrankIdentity_5 (subgroupZMod_7 p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(finrankIdentityEqSubmoduleSubfield i).2.2 0 (by omega) (by omega), (finrankIdentityEqSubmoduleSubfield i).2.2 1 (by omega) (by omega)] at this

theorem coordIff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : MixedSampleSpace) :
    coordVar q l x = coordVar q l y ↔ x (coordIndex q l) = y (coordIndex q l) :=
  SymmCompCompSymmTheory.coordIff hq

theorem subgroupPowBoundEq {g : stableGLModPow p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : column g m = basisVec 0)
    (h₁ : column g m' = basisVec 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → column g l = basisVec l) :
    (matrixZModSubgroupZMod_2 g 0 1).evalEqFderiv = outsidePartition (flatInProof p j m m') := by
  obtain ⟨d, hd⟩ := (stableGL.atTopSubgroup g).exists
  set σ := (stableGLToRenaming _ evenEmbedding g).1.symm
  have hMaxLtIff : ∀ n, (∀ l, oneLeMulOfOneLeOfOneLe_2 p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((renamingMatrixZMod evenEmbedding (powBoundInProof_21 p j) hd).fderivIdentity.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have existsMatrixFull : ∀ {l l'}, column g l = basisVec l' → ∀ x y : MixedSampleSpace,
      (σ x (oneLeMulOfOneLeOfOneLe_2 p j l) = σ y (oneLeMulOfOneLeOfOneLe_2 p j l) ↔ x (oneLeMulOfOneLeOfOneLe_2 p j l') = y (oneLeMulOfOneLeOfOneLe_2 p j l')) := fun {l l'} e x y => by
    rw [← coordIff (powBoundInProof_21 p j), ← coordIff (powBoundInProof_21 p j), ← submoduleZModEqCoord, ← submoduleZModEqCoord]
    have t := locEqSubmoduleZMod g (basisVec l)
    rw [show g.1 (basisVec l) = basisVec l' from e] at t
    rw [submoduleZMod_6, submoduleZMod_6, ← t]; rfl
  have hFlatIdentity_5 : ∀ {a b n}, (∀ l, oneLeMulOfOneLeOfOneLe_2 p j l ≠ n) → n ∉ flatInProof p j a b := fun hn => by
    simp [flatInProof, fun l => (hn l).symm]
  have out : ∀ {a b l}, oneLeMulOfOneLeOfOneLe_2 p j l ∉ flatInProof p j a b ↔ l ≠ a ∧ l ≠ b := by simp [flatInProof, iffInjectivePrime]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, oneLeMulOfOneLeOfOneLe_2 p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [matrixZModSubgroupZMod_2, σ, hMaxLtIff n hl] using congrFun e ⟨n, hFlatIdentity_5 hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | analyticAtInProof
    · exact (existsMatrixFull h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (existsMatrixFull h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (existsMatrixFull (h l analyticAtInProof l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨analyticAtInProof, l1⟩⟩)
  · obtain ⟨analyticAtInProof, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (existsMatrixFull h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | lInProof_3
    · exact (existsMatrixFull h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (existsMatrixFull (h l analyticAtInProof l1 lm lInProof_3) x y).2 (congrFun e ⟨_, out.2 ⟨lm, lInProof_3⟩⟩)

omit [Fact p.Prime] in
theorem atTopIdentity (I : Finset MixedAlphabetIndex) :
    ∃ m, ∀ i ≥ m, Disjoint (flatInProof p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, evenEmbedding l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [flatInProof, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [oneLeMulOfOneLeOfOneLe_2, coordIndex, hE] at h₁ <;> omega

theorem finsuppIdentity_8 (g : stableGLModPow p j) (a : ℕ) (θ : ℝ≥0) :
    AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single a (-(θ : ℝ))) = θ • (matrixZModSubgroupZMod evenEmbedding g a).existsCharZeroIsAlgClosed W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [AddSubmonoidIsFormCondition, boxSum]
  · rw [AddSubmonoidIsFormCondition, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [boxSum, subMembership, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def finsuppSingle_6 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem finsuppSingleIdentity_2 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    finsuppSingle_6 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [finsuppSingle_6, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem finsuppSingleEqFinsupp {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    finsuppSingle_6 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [finsuppSingle_6, Finset.sum_pair h]

abbrev submoduleAddSubmonoid (g : stableGLModPow p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (column g '' s)

omit [Fact p.Prime] in
theorem coePairImagePairEq {g g' : stableGLModPow p j} {a b a' b' : ℕ} (h : column g a = column g' a') (h' : column g b = column g' b') :
    submoduleAddSubmonoid g {a, b} = submoduleAddSubmonoid g' {a', b'} := by
  simp [submoduleAddSubmonoid, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem aevalIdentityIffValuationBound (g : stableGLModPow p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : column g l ∈ submoduleAddSubmonoid g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem rangeEqAeval {g g' : stableGLModPow p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, column g l ∈ submoduleAddSubmonoid g' s')
    (h' : ∀ l ∈ s', column g' l ∈ submoduleAddSubmonoid g s) : submoduleAddSubmonoid g s = submoduleAddSubmonoid g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def prodMapInProof (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | AtTopMatrixCondition G g (finsuppSingle_6 s ϱ) x}

theorem prodMapInProof.uMembership {G : PrimePowerFiltrationRule W j} {g : stableGLModPow p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ prodMapInProof G g s ϱ) : x ∈ subInProof_15 G g :=
  closure_mono (fun y (hy : AtTopMatrixCondition G g (finsuppSingle_6 s ϱ) y) => (⟨finsuppSingle_6 s ϱ, hy⟩ : ∃ β, AtTopMatrixCondition G g β y)) h

theorem xMembership_3 {G : PrimePowerFiltrationRule W j} {g : stableGLModPow p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : AtTopMatrixCondition G g β x) :
    x ∈ subInProof_15 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {g g' : stableGLModPow p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem finsuppSingle_5 (e : submoduleAddSubmonoid g s = submoduleAddSubmonoid g' s') (hx : AtTopMatrixCondition G g (finsuppSingle_6 s ϱ) x) : AtTopMatrixCondition G g' (finsuppSingle_6 s' ϱ) x :=
  hx.congr h hG (onesFinsuppEq h hG g g' s s' e ϱ _ _ (finsuppSingleIdentity_2 s ϱ) (finsuppSingleIdentity_2 s' ϱ))

theorem prodMapInProof.aevalIdentity_2 (e : submoduleAddSubmonoid g s = submoduleAddSubmonoid g' s') (hx : x ∈ prodMapInProof G g s ϱ) : x ∈ prodMapInProof G g' s' ϱ :=
  closure_mono (fun _ hy => finsuppSingle_5 h hG e hy) hx

theorem prodMapInProof.move (hx : x ∈ prodMapInProof G g s ϱ) (g' : stableGLModPow p j) : stableGLToRenaming _ evenEmbedding g' • x ∈ prodMapInProof G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (stableGLToRenaming _ evenEmbedding g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem prodMapInProof.box (hd : Disjoint s s') (hx : x ∈ prodMapInProof G g s ϱ) (hy : y ∈ prodMapInProof G g s' ϱ) :
    x ⊞₂ y ∈ prodMapInProof G g (s ∪ s') ϱ := by
  rw [prodMapInProof, show finsuppSingle_6 (s ∪ s') ϱ = finsuppSingle_6 s ϱ + finsuppSingle_6 s' ϱ by simp [finsuppSingle_6, Finset.sum_union hd]]
  exact map_mem_closure₂ continuousGt hx hy fun a ha b hb => ha.box h hG hb

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
