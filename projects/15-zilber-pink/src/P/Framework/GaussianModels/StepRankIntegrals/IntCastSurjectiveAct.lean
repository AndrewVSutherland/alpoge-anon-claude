module
public import P.Framework.GaussianModels.StepRankIntegrals.NumberFieldFinrankCondition
import P.Framework.GaussianModels.StepRankIntegrals.DepSubalgebraEndDegreeDepData
import P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace ClosedSubPurePureData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) {K : Type} [Field K] (r : T.DepSubalgebraEndDegreeDepData K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def polynomialIdentity : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.grpOver

private theorem zModIff (S : M.Sub ι) : b.grpOver S ∈ T.C ι := (b.pure S).1.1
private theorem aboveBound (S : M.Sub ι) : b.grpOver S ≤ T.o.pow ι := (b.pure S).1.2.1
private theorem polynomialIdentityIdentity_37 (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (b.polynomialIdentity r S) = FiniteMassSubmoduleSystem.rank S :=
  (r.hMem_5 _ (b.zModIff S) (b.aboveBound S)).trans (b.pure S).2

private theorem polynomialIdentityIdentity_3 (S : M.Sub ι) (S' : M.Sub κ) :
    b.polynomialIdentity r (S.directSum S' : M.Sub (ι ⊕ κ)) = (b.polynomialIdentity r S).directSum (b.polynomialIdentity r S') := by
  show r.ρ (b.grpOver _) = (r.ρ (b.grpOver S)).directSum (r.ρ (b.grpOver S'))
  rw [b.directSumSubmodules, r.hBBound_3 _ (b.zModIff S) (b.aboveBound S) _ (b.zModIff S') (b.aboveBound S')]

private theorem polynomialIdentityBound (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.polynomialIdentity r S).map (intMatrixCast K t) ≤ b.polynomialIdentity r (S.map (intMatrixCast ℚ t)) ∧
    r.M.rel (b.polynomialIdentity r (S.map (intMatrixCast ℚ t))) ((b.polynomialIdentity r S).map (intMatrixCast K t)) ≤
      T.rel (b.grpOver (S.map (intMatrixCast ℚ t))) ((b.grpOver S).map t) := by
  show (r.ρ (b.grpOver S)).map _ ≤ r.ρ (b.grpOver _) ∧ r.M.rel (r.ρ (b.grpOver _)) ((r.ρ (b.grpOver S)).map _) ≤ _
  rw [← r.matrixInProof_369 t _ (b.zModIff S) (b.aboveBound S)]
  refine ⟨r.ρ.monotone (b.map t S), ?_⟩
  rw [r.relIdentity_46 (b.zModIff _) (b.aboveBound _) (T.map_mem_C t _ (b.zModIff S)) ((b.map t S).trans (b.aboveBound _))]
  exact MeasuredSubmoduleSystem.relBound _ _ le_sup_left

private theorem polynomialIdentityIdentity_39 {S S' : M.Sub ι} (h : b.grpOver (S ⊔ S') = b.grpOver S ⊔ b.grpOver S') :
    FiniteMassSubmoduleSystem.rank (b.polynomialIdentity r S ⊓ b.polynomialIdentity r S') = FiniteMassSubmoduleSystem.rank (S ⊓ S') := by
  have e : b.polynomialIdentity r S ⊔ b.polynomialIdentity r S' = b.polynomialIdentity r (S ⊔ S') := by
    show r.ρ _ ⊔ r.ρ _ = r.ρ (b.grpOver _)
    rw [h, r.hMem_7 _ (b.zModIff S) (b.aboveBound S) _ (b.zModIff S') (b.aboveBound S')]
  have h1 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (b.polynomialIdentity r S) (b.polynomialIdentity r S')
  have h2 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S'
  rw [e, b.polynomialIdentityIdentity_37 r, b.polynomialIdentityIdentity_37 r, b.polynomialIdentityIdentity_37 r] at h1
  linarith

private theorem submoduleSystemSub_24 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (M := r.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun j => intMatrixCast K v j i) (b.polynomialIdentity r (U i))) =
      T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => b.grpOver (U i)) := by
  have hV : ∀ i, b.grpOver (U i) ∈ T.C Unit ∧ b.grpOver (U i) ≤ T.o.pow Unit := fun i => ⟨b.zModIff _, b.aboveBound _⟩
  have hs : SubmoduleSystem.Sub.isUnitGtElim v (fun i => b.grpOver (U i)) ≤ T.o.pow ι :=
    Finset.sup_le fun i _ => (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.aboveBound _)
  rw [← r.hMem_5 _ (T.submoduleSystemMembership_2 v fun i => (hV i).1) hs, r.submoduleSystemIdentity_13 v hV, SubmoduleSystem.Sub.isUnitGtElim,
    Finset.sup_univ_eq_iSup]
  rfl

end ClosedSubPurePureData

namespace PowerInvariantGaussianModel.LocalImpl
variable {Z : PowerInvariantGaussianModel} {P : ℕ} [hP : Fact P.Prime] (D : Z.LocalImpl P) (r : D.R.T.DepSubalgebraEndDegreeDepData (ZMod P))

private theorem actInProof_4 {a : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.grpOverPrimes_2.polynomialIdentity r S) = D.grpOverPrimes_2.polynomialIdentity r ((Z.massRep.act.hom g).app Unit S)) :
    Z.massRep.SubSubgroupEquivTopPairData r.M (D.grpOverPrimes_2.polynomialIdentity r) a where
  logLeNatAbs := D.grpOverPrimes_2.polynomialIdentityIdentity_37 r
  top := by
    show r.ρ (D.grpOverPrimes_2.grpOver (⊤ : Z.M.Sub Unit)) = ⊤
    rw [D.grpOverPrimes_2.subIdentity_2 Z.massRep.mass, r.topIdentity_14]
  act := ha
  pair x x' hx hx' c c' := by
    rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
    exact D.grpOverPrimes_2.polynomialIdentityIdentity_39 r (D.stepIdentity_28 Fact.out hx hx' c c')
  power cp ρ' κ' _ _ v x a' h := by
    obtain ⟨w, rfl⟩ : ∃ w : Matrix _ _ ℤ, intMatrixCast (ZMod P) w = v :=
      ⟨Matrix.of fun i j => (v i j).cast, by ext i j; simp [intMatrixCast]⟩
    have e1 : ∀ i, D.grpOverPrimes_2.grpOver ((Z.F (cp.pow (x i))).step (a' i)) = D.R.mvPolynomialEqLam _ _ :=
      fun i => D.hGrpOverIdentity_3 _ _ (cp.ofFnInProof (h i)).1
    have e2 : ∀ i, D.grpOverPrimes_2.grpOver ((Z.F (PartitionPath.listSum (List.ofFn (x i)))).step (a' i)) = D.R.mvPolynomialEqLam _ _ :=
      fun i => D.hGrpOverIdentity_3 _ _ (cp.ofFnInProof (h i)).2
    have k1Impl := D.grpOverPrimes_2.submoduleSystemSub_24 r w fun i => (Z.F (cp.pow (x i))).step (a' i)
    have k2Impl := D.grpOverPrimes_2.submoduleSystemSub_24 r w fun i => (Z.F (PartitionPath.listSum (List.ofFn (x i)))).step (a' i)
    simp only [e1, e2] at k1Impl k2Impl
    exact k1Impl.trans ((D.submoduleSystemIdentity_18 Fact.out cp w x a' h).trans k2Impl.symm)

theorem zMod_81 : Nonempty (NumberFieldFinrankCondition Z.massRep D.grpOverPrimes_2 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.zMod_102 P (D.subgroupEquivProd Fact.out)
  obtain ⟨a, hlg, ha⟩ := r.subEqApp ZMod.intCast_surjective D.act
  have hact : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.grpOverPrimes_2.polynomialIdentity r S) = D.grpOverPrimes_2.polynomialIdentity r ((Z.massRep.act.hom g).app ι S) :=
    fun g ι _ S => (ha g ι _ (D.grpOverPrimes_2.zModIff S) (D.grpOverPrimes_2.aboveBound S)).trans
      (congrArg r.ρ (D.actIdentity_2 Fact.out g S))
  have hc := D.actInProof_4 r (a := ⟨a, hlg⟩) (hact · Unit)
  exact ⟨⟨hc.cardIdentity, D.grpOverPrimes_2.polynomialIdentity r, D.grpOverPrimes_2.polynomialIdentityIdentity_37 r, fun _ _ _ => rfl, fun g ι _ S => (hact g ι S).symm,
    D.grpOverPrimes_2.polynomialIdentityIdentity_3 r, D.grpOverPrimes_2.polynomialIdentityBound r⟩⟩
end PowerInvariantGaussianModel.LocalImpl

end ArithmeticProofFramework
