module

public import P.WittLinearExtension.DenseCores.HBRead
public import P.Framework.PrimePowerFiltrations.LiftingModels.TagMove

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (ofForallAtTopGt)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory

open RadialMetricAction IsCompleteCAT0 Module

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {G : PrimePowerFiltrationRule W j}
  (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G))

def lowOnePoint (BsImpl : Submodule (ZMod p) (FpSpace p)) : T.N.F := T.low (subspaceFiltration G BsImpl)

def existsIsUnitFactorial (d₀ : ℕ) (BsImpl : Submodule (ZMod p) (FpSpace p)) : T.N.F := T.embed.mapFiltration (subspaceFiltration G BsImpl d₀)

def spanRangeSubgroupZMod (D : PrimeDigitModel W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.embed.mapFiltration (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀)

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d₀ : ℕ}

include h hG

private theorem kV (d₀ : ℕ) :
    ∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps (Vf G d₀) (hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) (coordBoxSum G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [onePointEqRangeRenaming h hG] using eqOrNeElim_2 h hG (BsImpl := ⊥) bot_le hd

theorem leRfl_11 (d₀ : ℕ) : L2Filtration.IsOpposite (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) :=
  (T.atTopLow (supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).1 (kV h hG d₀)).1

theorem leRflEventuallyGeAtTop (hB : BsImpl ≤ coordSubspace p d₀) :
    L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ BsImpl) :=
  (T.atTopLow (supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).1 (kV h hG d₀)).2.1 _ (eqOrNeElim_2 h hG hB le_rfl)

theorem eventuallyGeAtTopMono (hB : BsImpl ≤ coordSubspace p d₀) :
    L2Filtration.PairingsCancelOnSteps (existsIsUnitFactorial T d₀ (coordSubspace p d₀)) (spanRangeSubgroupZMod T D η l d₀) (lowOnePoint T BsImpl) := by
  refine (T.atTopLow (supportSubsetRange h hG (subgroupSubalgebra_2 d₀)).1 (kV h hG d₀)).2.2 _ (rangeRenamingOnePoint h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact eqOrNeElim_2 h hG hB hd

theorem onePointIdentity_31 (hB : BsImpl ≤ coordSubspace p d₀) :
    T.embed.mapFiltration (subspaceFiltration G BsImpl d₀ ⊞₂ hyperplaneCorrection D η l (1 : stableGLModPow p j) d₀) = existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀ := by
  refine (T.distIdentity_27 ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [onePointEqRangeRenaming h hG] using onePointIdentity_9 h hG (BsImpl := ⊥) bot_le hB hd

theorem linearMapIdentity_3 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.embed.mapFiltration (hyperplaneFiltration D η l G φ) = existsIsUnitFactorial T d₀ (LinearMap.ker φ ⊓ coordSubspace p d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀ := by
  rw [finsuppSingleIdentity h hG hφ hd]
  exact onePointIdentity_31 T h hG inf_le_right

theorem botEqZero_3 : lowOnePoint T ⊥ = 0 := by
  rw [lowOnePoint, show subspaceFiltration G ⊥ = coordBoxSum G from funext fun _ => onePointEqRangeRenaming h hG]
  exact T.lowEqZero

theorem valueEqZero_153 (hB : BsImpl ≤ coordSubspace p d₀) : (lowOnePoint T BsImpl).firstMoment = 0 := by
  refine T.lowEqR (rangeRenamingOnePoint h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (matrixNonneg_2 h hG (BsImpl := ⊥) (d := d) bot_le).1; rw [onePointEqRangeRenaming h hG] at h0
  rw [(matrixNonneg_2 h hG (hB.trans (finsuppSupportedMonoLe hd))).1.eNNRealLeBall, h0.eNNRealLeBall, sub_zero]

theorem distEqFinrankZMod_6 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    dist (lowOnePoint T BsImpl) (lowOnePoint T finrankZModSubmodule) ^ 2 = finrankZMod BsImpl finrankZModSubmodule := by
  rw [lowOnePoint, lowOnePoint, T.distEqMul_2 (rangeRenamingOnePoint h hG hB) (rangeRenamingOnePoint h hG hB') (r := √(finrankZMod BsImpl finrankZModSubmodule)) ?_,
    Real.sq_sqrt (finrankZModNonneg hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := finsuppSupportedMonoLe (p := p) hd
  exact ⟨matrixIdentity_129 h hG (hB.trans hm) (hB'.trans hm), distEqFinrankZMod_3 h hG (hB.trans hm) (hB'.trans hm)⟩

theorem matrixEqZero_38 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) :
    conePairing (lowOnePoint T BsImpl) (lowOnePoint T finrankZModSubmodule) = 0 := by
  have hn : ∀ {B}, B ≤ coordSubspace p d₀ → radius (lowOnePoint T B) ^ 2 = finrankZMod B ⊥ := fun hB => by
    rw [radius, ← botEqZero_3 T h hG]; exact distEqFinrankZMod_6 T h hG hB bot_le
  unfold conePairing
  rw [hn hB, hn hB', distEqFinrankZMod_6 T h hG hB hB']
  simp only [finrankZMod]
  rw [inf_bot_eq, inf_bot_eq, finSuccEquivGtScalarColumnImage, finrank_bot]
  push_cast; ring

theorem hBSupLeEq (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) :
    lowOnePoint T BsImpl ⊞₂ lowOnePoint T finrankZModSubmodule = lowOnePoint T (BsImpl ⊔ finrankZModSubmodule) := by
  refine T.lowIdentity_6 (rangeRenamingOnePoint h hG hB) (rangeRenamingOnePoint h hG hB') (rangeRenamingOnePoint h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := finsuppSupportedMonoLe (p := p) hd
  exact ⟨matrixIdentity_129 h hG (hB.trans hm) (hB'.trans hm),
    (onePointIdentity_10 h hG (hB.trans hm) (hB'.trans hm) finSuccEquivGtScalarColumnImage le_rfl).1⟩

theorem eventuallyGeAtTopMonoEq (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥) :
    lowOnePoint T BsImpl ⊞₂ existsIsUnitFactorial T d₀ finrankZModSubmodule = existsIsUnitFactorial T d₀ (BsImpl ⊔ finrankZModSubmodule) := by
  have e : ∀ᶠ d in atTop, subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d₀ = subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ ⊞₂ coordBoxSum G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (onePointIdentity_10 h hG hB hB' finSuccEquivGtScalarColumnImage hd).1
  have ha := (ofForallAtTopGt (coordBoxSum G) (subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀)).congr (e.mono fun _ h => h.symm)
  rw [lowOnePoint, existsIsUnitFactorial, T.lowIdentity_5 (rangeRenamingOnePoint h hG hB) ha ?_, T.lowIdentity_2 ha e, ← T.embed_eq_low]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (onePointIdentity_10 h hG hB hB' finSuccEquivGtScalarColumnImage hd).2

theorem elimLam (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (finSuccEquivGtScalarColumnImage : BsImpl ⊓ finrankZModSubmodule = ⊥)
    (sup : BsImpl ⊔ finrankZModSubmodule = coordSubspace p d₀) : L2Filtration.IsOpposite (lowOnePoint T BsImpl) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) := by
  have o := leRfl_11 T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.elimShiftEq (eventuallyGeAtTopMono T h hG hB).symm (leRflEventuallyGeAtTop T h hG hB').symm,
    eventuallyGeAtTopMonoEq T h hG hB hB' finSuccEquivGtScalarColumnImage, sup]
  exact o

theorem matrixNonneg_7 (hB : BsImpl ≤ finrankZModSubmodule) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    0 ≤ conePairing (lowOnePoint T BsImpl) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) := by
  rw [← onePointIdentity_31 T h hG hB']
  refine T.rLeMatrix (rangeRenamingOnePoint h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [onePointEqZero h hG hB hB' hd, ← onePointEqRangeRenaming h hG, onePointEqZero h hG bot_le hB' hd, sub_zero]

theorem distEqFinrankZMod_5 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    dist (existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) ^ 2 = finrankZMod BsImpl finrankZModSubmodule := by
  rw [(leRfl_11 T h hG d₀).symm.distBound (leRflEventuallyGeAtTop T h hG hB).symm (leRflEventuallyGeAtTop T h hG hB').symm,
    existsIsUnitFactorial, existsIsUnitFactorial, (T.distIdentity_27 (u := subspaceFiltration G BsImpl d₀) (u' := subspaceFiltration G finrankZModSubmodule d₀) ?_).1, distEqFinrankZMod_3 h hG hB hB',
    Real.sq_sqrt (finrankZModNonneg hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact rangeRenamingIdentity h hG hB hB' hd

theorem matrixIdentity_156 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) (sup : BsImpl ⊔ finrankZModSubmodule = coordSubspace p d₀) :
    conePairing (existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) = 0 := by
  have o := leRfl_11 T h hG d₀
  have hn : ∀ {B}, B ≤ coordSubspace p d₀ → radius (existsIsUnitFactorial T d₀ B ⊞₂ spanRangeSubgroupZMod T D η l d₀) ^ 2 = finrankZMod B (coordSubspace p d₀) :=
    fun hB => by
      rw [radius, ← show existsIsUnitFactorial T d₀ (coordSubspace p d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀ = 0 from o]
      exact distEqFinrankZMod_5 T h hG hB le_rfl
  unfold conePairing
  rw [hn hB, hn hB', distEqFinrankZMod_5 T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq BsImpl finrankZModSubmodule
  rw [sup] at e
  simp only [finrankZMod]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (coordSubspace p d₀) : ℝ) +
      finrank (ZMod p) (BsImpl ⊓ finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)) =
    finrank (ZMod p) BsImpl + finrank (ZMod p) finrankZModSubmodule := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem onePointIdentity_11 (hB : BsImpl ≤ coordSubspace p d₀) (hB' : finrankZModSubmodule ≤ coordSubspace p d₀) :
    (existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀) ⊞₂ (existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ spanRangeSubgroupZMod T D η l d₀) =
      T.embed.mapFiltration (subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ ⊞₂ subspaceFiltration G (BsImpl ⊓ finrankZModSubmodule) d₀) ⊞₂ spanRangeSubgroupZMod T D η l d₀ ⊞₂
        spanRangeSubgroupZMod T D η l d₀ := by
  have o := (leRfl_11 T h hG d₀).symm
  have kX := (leRflEventuallyGeAtTop T h hG hB).symm; have kY := (leRflEventuallyGeAtTop T h hG hB').symm
  have e : existsIsUnitFactorial T d₀ finrankZModSubmodule ⊞₂ existsIsUnitFactorial T d₀ BsImpl = T.embed.mapFiltration (subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d₀ ⊞₂ subspaceFiltration G (BsImpl ⊓ finrankZModSubmodule) d₀) := by
    rw [boxMidIdentityEq, ← (matrixEqFinrank h hG hB hB').2]
    refine ((T.distIdentity_27 ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact rangeRenamingIdentity h hG hB hB' hd
  rw [← o.elimShiftEq (o.stepInProof kX o.constSmul) kY,
    boxMidIdentityEq (existsIsUnitFactorial T d₀ BsImpl ⊞₂ spanRangeSubgroupZMod T D η l d₀) (existsIsUnitFactorial T d₀ finrankZModSubmodule), ← o.elimShiftEq kY kX, e]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
