import P.PureShimuraBounds.CanonicalModels.OfNatLeSecondCountableTopology
import P.PureShimuraBounds.CanonicalModels.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.ContinuousIdMapMatrixApplyTheory
open PureShimura PureShimuraBounds.K
theorem zIdentity_18 (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ z ∈ S, σ z = z) {z} (m : z ∈ IntermediateField.adjoin ℚ S) : σ z = z := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast σ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem isAlgebraicIff_2 {b : ℕ} (h : ContainsSpecialLinearImpl b) : ∃ ζ, IsAlgebraicSubringCondition (A 1 b) ζ ∧ IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ ↔ subgroupRingAut b σ := by
  obtain ⟨-, -, ζ, a, i, e, -⟩ := ForAllDataInProof.detIdentity_2 b {z | IsAlgebraicSubringCondition b z} h fun _ => id
  exact ⟨ζ, a, (i.tower_top (A := ℚ)).isAlgebraic, fun σ => ⟨fun s z m => zIdentity_18 σ (S := {ζ}) (fun x (q : x = ζ) => q ▸ s)
    (e.ge (IntermediateField.subset_adjoin _ _ m)), fun s => zIdentity_18 σ s (e.le (IntermediateField.mem_adjoin_simple_self _ _))⟩⟩
theorem overEqLift (cn : AutomorphicForms.BasisAevalIdentityCondition) (ofRealIdentity : GaloisActionOnPoints.ToRCondition) (matrixIdentityEqToP : GaloisActionOnPoints.LamBijectiveCondition) (it : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (c2 : PureShimura.F.C2Impl) (un : GaloisActionOnPoints.MatrixIsNilpotentCondition) (ixImpl : mvPolynomialInProof_2.OneCardCondition)
    (addBound_3 : PureShimura.F.LieSubmoduleCondition) (dimInProof_2 : PureShimura.F.LieValuationPrimesCondition) (lieClosure : PureShimura.F.LieClosureCondition) (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : GaloisActionOnPoints.OfRealCondition) (el : GaloisActionOnPoints.IsAlgebraicSubDepCondition) (fx : GaloisActionOnPoints.CharZeroIsAlgClosedCondition)
    (mapDomainEqDegree : GaloisActionOnPoints.InjectiveSubringMonomialCondition) (natDegreeEqQ : GaloisActionOnPoints.ProConditionSubmoduleCondition) (boundedDegreePolynomial : GaloisActionOnPoints.ContractibleSpaceIsPreconnected) (existsCastSubmatrix : GaloisActionOnPoints.PlaceMaxPrimeCondition) (hk : GaloisActionOnPoints.SubgroupSubsemiringDepCondition) {F : ℕ → ℕ} (g : submoduleCompletion F) : HeightCanonCondition F := fun D R q K Y T => by
  obtain ⟨e, he, -⟩ := epImpl D
  obtain ⟨N₀, n0, n1, mk⟩ := casesZero_3 addBound_3 valuationLePow epImpl epsilonMulVecMulVec el fx mapDomainEqDegree dimInProof_2 lieClosure (ofNatLeSubsemiringDep q.sd (succHG g R))
    (q.gen R le_rfl 3 ⟨three_pos, dvd_rfl, le_trans (by norm_num) q.sd.1⟩) he
  have fr : ∀ M, F R ≤ F (max R (N₀ * M)) := fun M => g.mono (le_max_left _ _)
  choose ζ z1Impl z2Impl powMemAddSubmonoid using fun M => isAlgebraicIff_2 (b := F (max R (N₀ * M))) (q.sd.1.trans ((succHG g R).trans (fr M)))
  obtain ⟨C, c1, c3Impl, ofNatCond, ofNatCond_2⟩ := GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.ValMulIsPreconnectedConnectedTheory.cardEqOne_5 (K := K) (Y := Y) cn ofRealIdentity matrixIdentityEqToP it mulBoundInProof c2 un ixImpl addBound_3 valuationLePow epImpl epsilonMulVecMulVec el natDegreeEqQ boundedDegreePolynomial existsCastSubmatrix hk he n0 mk ζ
    fun M a b => ⟨z2Impl M, fun σ s => have f := (powMemAddSubmonoid M σ).1 s
      ⟨(powMemAddSubmonoid 3 σ).2 fun z m => f z (impOfNatLe m (g.mono (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd a b))))),
        fun i j => f _ (impOfNatLe (P.algebraMapIff_2 Complex.ofRealHom (ofRealHomInProof_2 q.sd Complex.ofRealHom (GaloisActionOnPoints.EventuallyMemNhdsWithinIffEqOrNeTheory.ofRealIdentity_6 epsilonMulVecMulVec he) i j))
          (((monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R).trans (g.le R)).trans (fr M))),
        T _ (le_max_left _ _) _ ⟨mul_pos n0 a, b.mul_left _, le_max_right _ _⟩ σ f⟩⟩
  refine ⟨C, c1, c3Impl, fun B l M m => ⟨ofNatCond ▸ impOfNatLe (z1Impl M) ?_, ofNatCond_2 M m.1 m.2.1⟩⟩
  have a1 : ∀ x, A 1 x ≤ F x := fun x => (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) x).trans (g.le x)
  have a2 : N₀ ≤ F (F B) := n1.trans (((monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _).trans (g.le _)).trans (g.mono (g.mono l)))
  have a3 : B ≤ F (F B) := (succHG g _).trans (succHG g _)
  have a4Impl : F (F B) * F (F B) ≤ F (F (F B)) := le_trans (by
    rw [← sq]; exact (Nat.pow_le_pow_left (Nat.le_add_right _ 3) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))) ((specialisesElim _).trans (a1 _))
  exact (a1 _).trans ((g.mono (g.mono (max_le (l.trans (a3.trans (succHG g _))) ((Nat.mul_le_mul a2 (m.2.2.trans a3)).trans a4Impl)))).trans
    (matrixEqTrace g (j := 5) (k := 99) (by omega) B))

end PureShimuraBounds.CanonicalModels.ContinuousIdMapMatrixApplyTheory
