module
public import P.GaloisReductionEstimates.RationalBoxSums.IsGoodRule
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.GaloisReductionEstimates.RationalBoxSums.IInfCongrConeEq
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.TripleIndATheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry

section BlockCopies
variable {Γ Δ : Type}

private theorem indepGt_16 {Z : MixedSampleSpace → Γ} {arithmeticRoth : ℕ → MixedSampleSpace → Δ} {g : ℕ → mixedRenamingGroup} (h : SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => arithmeticRoth l ω) Z := by
  induction N with
  | zero =>
    refine (DependsOnIndATheory.indepInProof_14 (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).elimInProof ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] [Fintype Δ]

theorem distLeMulNNRealLe {Z : MixedSampleSpace → Γ} {e : MixedSampleSpace → Δ} (he : IsUniformLocal e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (powerSeriesCoeff_13 : IsFixedByStabilizer Z Ξ) (hx : IsFixedByStabilizer (pairVariables Z e) x) (hN : IsPolarToInvariants a) (ha : IsFixedByStabilizer e a) (hb : IsFixedByStabilizer Z b)
    (isOpenMemTarget : IsAsymptotic Ξ x (a ⊞₂ b))
    (topInProof : ∀ {Θ : Type} (V : MixedSampleSpace → Θ), Indep V Z →
      ∃ hyInProof_2, L2Filtration.IsOpposite Ξ hyInProof_2 ∧ L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 b ∧ ∀ y, IsFixedByStabilizer V y → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) :
    radius (projFixedByStabilizer Z x) ≤ radius b := by
  obtain ⟨arithmeticRoth, g, rfl, h⟩ := InjInjectivePadicValNatData.addGt_11 he ind
  have ly := (distLeTendsto h (InjInjectivePadicValNatData.submoduleMatrixGt (ha.mono (DependsOnIndATheory.submoduleInjective_2 Z _))
    (hb.mono (DependsOnIndATheory.submoduleInjective _ (arithmeticRoth 0))))).2
  rw [projectionToBaseCongrMatrixEq ind (fun _ _ e => e) hN ha hb, InjInjectivePadicValNatData.vIdentity_5 hb] at ly
  have bound := IsDenseEqvTheory_2.powBoundInProof_89 (Ξ := Ξ) (distLeTendsto h hx).2 ly fun N => by
    obtain ⟨hyInProof_2, o, cardFactorial, grpOverEqSpan⟩ := topInProof _ (indepGt_16 h N)
    refine ⟨Ξ, hyInProof_2, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [isometrySmulLipschitzWithEq, hb _ (h.keep i)]
      refine (LevelLift.evalIffSmul o).box _ (grpOverEqSpan _ ?_) _ cardFactorial
      have singleMembership : IsFixedByStabilizer (arithmeticRoth i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact singleMembership.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [IsAsymptotic, ← powerSeriesCoeff_13 _ (h.keep i), IsDenseEqvTheory_2.smulCommRootEq]
      exact isOpenMemTarget
  nlinarith [valueNonneg (projFixedByStabilizer Z x), valueNonneg b, sq_nonneg (asymptoticDist Ξ (projFixedByStabilizer Z x) b)]

end BlockCopies

section Top
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))}

private theorem injectiveGtZMod_5 :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (digitAt p j x, lowDigits p j x) := fun x y e =>
  IndepIsDenseTheory.xEqY_10 fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (IndepIsDenseTheory.polynomialIdentityIffZMod j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem bijectiveGtZMod_3 :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (digitAt p j x, lowDigits p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨injectiveGtZMod_5, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem indepZMod_3 (hL : IsUniformLocal L) : Indep (digitAt p j ∘ L) (lowDigits p j ∘ L) :=
  IsDenseEqvTheory_2.indepInProof_6 (IndepIsDenseTheory.equivOfBijective hL bijectiveGtZMod_3)

theorem polynomialIdentityZMod_2 (L : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    IsDeterminedBy L (pairVariables (lowDigits p j ∘ L) (digitAt p j ∘ L)) :=
  fun _ _ e => injectiveGtZMod_5 (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem submoduleMatrixPolynomialIdentity_2 (hL : IsUniformLocal L) : IsFixedByStabilizer (lowDigits p j ∘ L) (truncEntropySum W (j + 1) L) :=
  (submoduleMatrixIsClosed _).1.spanInProof fun i hi => (submoduleMatrix_3 (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, polynomialIdentityIdentity_5 hi j.le_succ] using congrArg (lowDigits p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem addEqIndicatorIdentity (hγ : ∀ i, IsBoundedWeight p (γ i)) (hL : IsUniformLocal L) :
    digitFiltration D (j + 1) γ L = D.weightedFiltration (γ j) (digitAt p j ∘ L) ⊞₂ digitFiltration D j γ (lowDigits p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (IndepIsDenseTheory.zModGt hL)
  unfold digitFiltration
  rw [IndepIsDenseTheory.spanIdentity_22 flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), boxMidIdentityEq]
  refine congrArg _ (LevelLift.spanIdentity fun i hi => congrArg _ (funext fun ω => ?_))
  exact (zModIdentity_7 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem lamEqFinrankIdentity (hγ : ∀ i, IsBoundedWeight p (γ i)) (hL : IsUniformLocal L) {Θ : Type} (V : MixedSampleSpace → Θ)
    (hV : Indep V (lowDigits p j ∘ L)) : ∃ hyInProof_2, L2Filtration.IsOpposite (truncEntropySum W (j + 1) L) hyInProof_2 ∧
      L2Filtration.PairingsCancelOnSteps (truncEntropySum W (j + 1) L) hyInProof_2 (digitFiltration D j γ (lowDigits p j ∘ L)) ∧
      ∀ y, IsFixedByStabilizer V y → L2Filtration.PairingsCancelOnSteps (truncEntropySum W (j + 1) L) hyInProof_2 y := by
  obtain ⟨I, hI⟩ := hV.1.evalEqZero hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := InjInjectivePadicValNatData.existsSubmoduleDisjoint (ZMod p) I
  have hIndepIdentity_55 := indepInProof dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (bijectiveGtZMod_3 (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, lowDigits p j (L ω))
  have low : lowDigits p j ∘ L' = lowDigits p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : IsUniformLocal L' := IsDenseEqvTheory_2.submoduleIndep
    (indepIff.2 ⟨hd, hL.comp (polynomialIdentityZMod j.le_succ), DependsOnIndATheory.indepInProof_13 hIndepIdentity_55⟩) f
  have hIndepIdentity_69 : Indep L' V :=
    ((hIndepIdentity_55.elimInProof hV).2.mono (DependsOnIndATheory.submoduleInjectiveSubmodule V) (DependsOnIndATheory.dependsOnGt f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.rangeIdentity hIndepIdentity_69
  obtain ⟨o, -, -, hCopy, hHLInProof_3⟩ := matrixSpanRange (D := D) hL' hB
  have xiImpl : truncEntropySum W (j + 1) L' = truncEntropySum W (j + 1) L := by
    rw [(matrixEqZMod_2 (W := W) hL').2, (matrixEqZMod_2 (W := W) hL).2, low]
  rw [← xiImpl, ← low]
  refine ⟨_, o, ?_, fun y hy => hHLInProof_3 y (hy.existsMvPolynomialAeval off)⟩
  rw [show digitFiltration D j γ (lowDigits p j ∘ L') = _ from spanRangeIdentity_5 j.le_succ hγ hL']
  exact hCopy _ fun i => by split_ifs; exacts [hγ i, IsBoundedWeight.const 0]

theorem polynomialIdentityBound_2 (hγ : ∀ i, IsBoundedWeight p (γ i)) (hL : IsUniformLocal L) {x : W.M.F} (hx : IsFixedByStabilizer L x)
    (isOpenMemTarget : IsAsymptotic (truncEntropySum W (j + 1) L) x (digitFiltration D (j + 1) γ L)) :
    radius (projFixedByStabilizer (lowDigits p j ∘ L) x) ≤ radius (digitFiltration D j γ (lowDigits p j ∘ L)) := by
  have he : IsUniformLocal (digitAt p j ∘ L) := IndepIsDenseTheory.zMod_17 hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, topInProof_2, -⟩ := D.flat (IndepIsDenseTheory.zModGt hL)
  rw [addEqIndicatorIdentity hγ hL] at isOpenMemTarget
  exact distLeMulNNRealLe he (indepZMod_3 hL) (submoduleMatrixPolynomialIdentity_2 hL) (hx.mono (polynomialIdentityZMod_2 L))
    (topInProof_2 _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).aevalEqU he)
    ((spanRange_5 hγ).eqv.aevalEqU (hL.comp (polynomialIdentityZMod j.le_succ))) isOpenMemTarget
    fun V hV => lamEqFinrankIdentity hγ hL V hV

end Top

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.TripleIndATheory
