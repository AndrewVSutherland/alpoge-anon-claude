module

public import P.GaloisReductionEstimates.LiftingModels.FinsuppSingleEqSubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0 Module

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem finsuppSupportedMonoLe {d d' : ℕ} (h : d ≤ d') : coordSubspace p d ≤ coordSubspace p d' := SupportSingleSubsetIsDenseTheory.finsuppSupportedMonoLe h

theorem supportIff_3 {d : ℕ} {v : FpSpace p} : v ∈ coordSubspace p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem finsuppSingleMemSupportedMem {i d : ℕ} (h : i < d) : e p i ∈ coordSubspace p d :=
  supportIff_3.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem vMembership_8 (v : FpSpace p) : ∀ᶠ d in atTop, v ∈ coordSubspace p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => supportIff_3.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance instZMod (d : ℕ) : Module.Finite (ZMod p) (coordSubspace p d) := by
  rw [coordSubspace, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem linearMapIdentity_4 {d : ℕ} {BsImpl : Submodule (ZMod p) (FpSpace p)} (hB : BsImpl ≤ coordSubspace p d) {φ : FpDual p}
    {v : FpSpace p} (hvImpl : v ∈ BsImpl) (hφ : φ v ≠ 0) : BsImpl ⊔ LinearMap.ker φ ⊓ coordSubspace p d = coordSubspace p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (BsImpl.smul_mem _ hvImpl)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB hvImpl))⟩)
  simp [LinearMap.mem_ker, hφ]

def finrankZMod (BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)) : ℝ :=
  (finrank (ZMod p) BsImpl + finrank (ZMod p) finrankZModSubmodule -
    2 * finrank (ZMod p) (BsImpl ⊓ finrankZModSubmodule : Submodule (ZMod p) (FpSpace p))) * Real.log p

abbrev RangeImageMonoCondition (j d : ℕ) (u : W.M.F) : Prop := IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) u

theorem RangeImageMonoCondition.mono {d d' : ℕ} {u : W.M.F} (h : RangeImageMonoCondition j d u) (hd : d ≤ d') : RangeImageMonoCondition j d' u :=
  IsFixedByStabilizer.mono h <| SupportSingleSubsetIsDenseTheory.submoduleSize_2 fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem RangeImageMonoCondition.box {d : ℕ} {u u' : W.M.F} (h : RangeImageMonoCondition j d u) (h' : RangeImageMonoCondition j d u') :
    RangeImageMonoCondition j d (u ⊞₂ u') := fun g hg => by rw [isometrySmulLipschitzWithEq, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem indepRangeImage (d : ℕ) : Indep (evenForm (basisVec d : VectorModPow p j)) (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) :=
  indepInProof (SupportSingleSubsetIsDenseTheory.dependsOnImageInjective evenEmbedding Finsupp.support_single_subset)
    (SupportSingleSubsetIsDenseTheory.dependsOnSubmoduleSize _)
    (SupportSingleSubsetIsDenseTheory.disjointImageInjective (s := {d}) (t := Finset.range d) (by simp))

theorem zModNeZero_2 (d : ℕ) : reduceModP (basisVec d : VectorModPow p j) ≠ 0 := by
  rw [SupportSingleSubsetIsDenseTheory.zModEqFinsupp]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d₀ d : ℕ}

include h hG

theorem onePoint_26 (hB : BsImpl ≤ coordSubspace p d) : RangeImageMonoCondition j d (subspaceFiltration G BsImpl d) := (matrixNonneg_2 h hG hB).2.1

private theorem matrixIdentity_645 (hB : BsImpl ≤ coordSubspace p d) {u : W.M.F} (hu : RangeImageMonoCondition j d u) :
    conePairing (subspaceFiltration G BsImpl (d + 1)) u = conePairing (subspaceFiltration G BsImpl d) u ∧
      subspaceFiltration G BsImpl (d + 1) ⊞₂ u = G.up (j + 1) (evenForm (basisVec d)) ⊞₂ (subspaceFiltration G BsImpl d ⊞₂ u) := by
  have read := (hG.matrixGtIndicatorBase h j.le_succ).1
  have hN : IsPolarToInvariants (G.up (j + 1) (evenForm (basisVec d))) := read.isCentered _ (SupportSingleSubsetIsDenseTheory.submoduleZModFinrankIdentity_3 1 d)
  have := distIdentity_2 (indepRangeImage d) hN (fun q _ => (matrixEqZero_2 q).le) (by rwa [boxEqTop])
    (read.eqv.aevalEqU (SupportSingleSubsetIsDenseTheory.submoduleZModFinrankIdentity_3 1 d)) (fun g _ => valueEqZero_4 g) (onePoint_26 h hG hB) hu
  rw [xIdentity, matrixEqZero, zero_add, boxEqTop] at this
  rw [onePointIdentity_6 h hG hB, boxMidIdentityEq (subspaceFiltration G BsImpl d)]
  exact this.2

theorem onePointIdentity_30 (hB : BsImpl ≤ coordSubspace p d₀) {u : W.M.F} (hu : RangeImageMonoCondition j d₀ u) (hd : d₀ ≤ d) :
    conePairing (subspaceFiltration G BsImpl d) u = conePairing (subspaceFiltration G BsImpl d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(matrixIdentity_645 h hG (hB.trans (finsuppSupportedMonoLe hd)) (RangeImageMonoCondition.mono hu hd)).1, ih]

theorem onePointIdentity_28 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) {u u' : W.M.F} (hu : RangeImageMonoCondition j d₀ u)
    (hu' : RangeImageMonoCondition j d₀ u') (e : subspaceFiltration G BsImpl d₀ ⊞₂ u = subspaceFiltration G finrankZModSubmodule d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    subspaceFiltration G BsImpl d ⊞₂ u = subspaceFiltration G finrankZModSubmodule d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(matrixIdentity_645 h hG (hB.trans (finsuppSupportedMonoLe hd)) (RangeImageMonoCondition.mono hu hd)).2,
      (matrixIdentity_645 h hG (hB'.trans (finsuppSupportedMonoLe hd)) (RangeImageMonoCondition.mono hu' hd)).2, ih]

theorem distEqFinrankZMod_3 (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) :
    dist (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d) = √(finrankZMod BsImpl finrankZModSubmodule) := by
  have h1 := (matrixEqFinrank h hG hB hB').1
  have h2 := (matrixEqFinrank h hG hB hB).1
  have h3 := (matrixEqFinrank h hG hB' hB').1
  rw [ArithmeticProofFramework.RadialMetricAction.matrixEqPow, inf_idem] at h2 h3
  rw [conePairing] at h1
  have e : dist (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d) ^ 2 = finrankZMod BsImpl finrankZModSubmodule := by
    rw [finrankZMod]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem finrankZModNonneg (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) : 0 ≤ finrankZMod BsImpl finrankZModSubmodule := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : BsImpl ⊓ finrankZModSubmodule ≤ BsImpl))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : BsImpl ⊓ finrankZModSubmodule ≤ finrankZModSubmodule))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem rangeRenamingEqMul (hB : BsImpl ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d₀) = d₀ * (j * windowMass η) := by
  rw [← onePointEqRangeRenaming h hG, onePointIdentity_30 h hG bot_le (onePoint_26 h hG hB) hd, (matrixEqFinrank h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem rangeRenamingIdentity (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d₀ ⊞₂ subspaceFiltration G finrankZModSubmodule d₀) =
      conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d₀) + conePairing (coordBoxSum G d) (subspaceFiltration G finrankZModSubmodule d₀) := by
  rw [← onePointEqRangeRenaming h hG, onePointIdentity_30 h hG bot_le (RangeImageMonoCondition.box (onePoint_26 h hG hB) (onePoint_26 h hG hB')) hd,
    onePointIdentity_30 h hG bot_le (onePoint_26 h hG hB) hd, onePointIdentity_30 h hG bot_le (onePoint_26 h hG hB') hd, onePointEqRangeRenaming h hG]
  exact matrixIdentity_129 h hG hB hB'

theorem onePointIdentity_10 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥)
    (hd : d₀ ≤ d) : subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d₀ = subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ ⊞₂ coordBoxSum G d ∧
    conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d₀) =
      conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d) + conePairing (coordBoxSum G d) (subspaceFiltration G finrankZModSubmodule d₀) := by
  have one : subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d₀ = subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ ⊞₂ coordBoxSum G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(matrixEqFinrank h hG hB hB').2, finSuccEquivGtScalarColumnImage, onePointEqRangeRenaming h hG]
    | succ d hd ih =>
      rw [← onePointEqRangeRenaming h hG] at ih ⊢
      rw [(matrixIdentity_645 h hG (hB.trans (finsuppSupportedMonoLe hd)) (RangeImageMonoCondition.mono (onePoint_26 h hG hB') hd)).2, ih,
        boxMidIdentityEq (subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀) (subspaceFiltration G ⊥ (d + 1)),
        (matrixIdentity_645 h hG bot_le (RangeImageMonoCondition.mono (onePoint_26 h hG (sup_le hB hB')) hd)).2,
        boxMidIdentityEq (subspaceFiltration G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := fun x y => by
    rw [conePairing, distIdentity_4, powEqMatrix]; ring
  rw [one, boxMidIdentityEq, bs, ← ArithmeticProofFramework.RadialMetricAction.matrixEqPow, ← onePointEqRangeRenaming h hG,
    (matrixEqFinrank h hG bot_le bot_le).1, (matrixEqFinrank h hG bot_le (hB.trans (finsuppSupportedMonoLe hd))).1, onePointEqRangeRenaming h hG,
    rangeRenamingEqMul h hG (sup_le hB hB') hd, rangeRenamingEqMul h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem subgroupSubalgebra_2 (d : ℕ) : stableGL.ActsBelow (1 : stableGLModPow p j) d := SupportSingleSubsetIsDenseTheory.submoduleEqElim d

theorem valueEqZero_363 (d₀ : ℕ) : hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀ ⊞₂ Vf G d₀ = 0 :=
  (boxMidIdentityEq _ _).trans (supportSubsetRange h hG (SupportSingleSubsetIsDenseTheory.submoduleEqElim d₀)).1

theorem eqOrNeElim_2 (hB : BsImpl ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    L2Filtration.PairingsCancelOnSteps (Vf G d₀) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) (subspaceFiltration G BsImpl d) :=
  (supportSubsetRange h hG (SupportSingleSubsetIsDenseTheory.submoduleEqElim d₀)).2.2.2.1 BsImpl d hB hd

theorem onePoint_20 (hB : BsImpl ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    RadialMetricAction.IdealIndRenameBindData (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) (Vf G d₀) (subspaceFiltration G BsImpl d) :=
  ((supportSubsetRange h hG (SupportSingleSubsetIsDenseTheory.submoduleEqElim d₀)).1.iffStepAddComm.1 (eqOrNeElim_2 h hG hB hd)).symm

theorem onePointIdentity_9 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d₀ ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) =
      conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d₀) + conePairing (subspaceFiltration G BsImpl d) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) :=
  (supportSubsetRange h hG (SupportSingleSubsetIsDenseTheory.submoduleEqElim d₀)).1.symm.matrixBound (eqOrNeElim_2 h hG hB' le_rfl).symm
    (eqOrNeElim_2 h hG hB hd).symm

theorem onePointEqZero (hB : BsImpl ≤ finrankZModSubmodule) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (hd : d₀ ≤ d) :
    conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d₀ ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : conePairing (subspaceFiltration G BsImpl d) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) + conePairing (subspaceFiltration G BsImpl d) (Vf G d₀) = 0 :=
    onePoint_20 h hG hB₀ hd
  rw [onePointIdentity_9 h hG hB₀ hB' hd, onePointIdentity_30 h hG hB₀ (onePoint_26 h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, Vf, onePointIdentity_30 h hG hB₀ (onePoint_26 h hG le_rfl) hd,
    (matrixEqFinrank h hG hB₀ hB').1, (matrixEqFinrank h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
