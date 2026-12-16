module
public import P.Framework.GaussianModels.StepRankIntegrals.NumberFieldFinrankCondition
import P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem algebraMapIdentity_139 {ι κ : Type} (t : Matrix κ ι ℤ) : (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t :=
  Matrix.ext fun i j => map_intCast (algebraMap K K') (t i j)

namespace FiniteMassSubmoduleSystem.BaseChange
variable {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) {ι : Type} [Fintype ι]

private theorem relIdentity_62 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  refine (ENNReal.toReal_eq_toReal_iff' (FiniteMassSubmoduleSystem.relDistinct _ _) (FiniteMassSubmoduleSystem.relDistinct _ _)).1 ?_
  rw [FiniteMassSubmoduleSystem.relIdentity_4, FiniteMassSubmoduleSystem.relIdentity_4]
  show val (B.app ι S) - val (B.app ι S ⊓ B.app ι S') = val S - val (S ⊓ S')
  rw [← InfHomClass.map_inf]
  exact congrArg₂ (· - ·) (B.hSubGt ι S) (B.hSubGt ι _)

end FiniteMassSubmoduleSystem.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem appOrderHomClass (A : GaussianGeometry K) {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange A.M N)
    {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubSubgroupEquivTopPairData N ⟨B.app Unit, OrderHomClass.mono _⟩ b where
  logLeNatAbs := B.hSubGt Unit
  top := TopHomClass.map_top (B.app Unit)
  act := hb
  pair := fun _ _ _ _ _ _ =>
    (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.hSubGt Unit _)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact B.congr (fun i => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))
      (fun t a' => A.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id

theorem NumberFieldFinrankCondition.appEqRel {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem} {b : ClosedSubPurePureData A.M T} (r : NumberFieldFinrankCondition A b K) :
    Nonempty (NumberFieldFinrankCondition A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := FiniteMassSubmoduleSystem.existsBaseChange (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  have h := appOrderHomClass r.res B (b := b') fun g S => hb' g Unit S
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (intMatrixCast K' t) = B.app κ (X.map (intMatrixCast K t)) := fun t X => by
    rw [B.kroneckerMapApplyOneApplyEq, algebraMapIdentity_139]
  exact ⟨{ res := h.cardIdentity
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           finrankBoundPolynomialIdentity := fun S => (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
           polynomialIdentityMemResidueField := fun x a hx => (congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x a hx)).trans (L2Filtration.stepIdentity_2
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.logLeNatAbs h.top (r.res.F x) a).symm
           polynomialIdentityEqFinrankBound := fun g ι _ S => (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (hb' g ι _).symm
           polynomialIdentityIdentity_3 := fun S S' => (congrArg (B.app _) (r.polynomialIdentityIdentity_3 S S')).trans (B.appIdentity_9 _ _)
           polynomialIdentityBound := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.polynomialIdentityBound t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (intMatrixCast ℚ t))))) (e t (r.red S))).trans
                (B.relIdentity_62 _ _)).trans_le (r.polynomialIdentityBound t S).2⟩ }⟩

end ArithmeticProofFramework
