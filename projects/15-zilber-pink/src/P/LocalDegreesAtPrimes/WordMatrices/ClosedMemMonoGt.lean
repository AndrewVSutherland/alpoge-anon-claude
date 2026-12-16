module

public import P.LocalDegreesAtPrimes.WordMatrices.Below
public import P.Framework.GaussianModels.StepRankIntegrals.LubDir

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem oneBound_193 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : expInProof_19 u (-φ) ≤ 1 := by
  unfold expInProof_19
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_6 (σ : UltrafilterFilterAtTopExpNonnegData) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  tendsto_const_nhds.div_atTop σ.tendstoGtHyperfilter
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_31 (σ : UltrafilterFilterAtTopExpNonnegData) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a))
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine WordFromColsTheory.tendstoGt_13 (fun ε hε => ?_) (fun ε hε => ?_) hg <;>
  filter_upwards [h, WordFromColsTheory.cLeMul σ c hε] with J h h' <;> linarith [abs_le.1 h]
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGtLog_10 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expInProof_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) :=
  WordFromColsTheory.tendstoGtLog_9 σ ϑ
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem subMatrix_3 (d : ArakelovDegree A) {S : A.M.Sub Unit} (hS : A.IsStepGenerated S)
    {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.rationalMapDegreeDefect (directSumSubspace S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FiniteMassSubmoduleSystem.rank S) * Real.log n| ≤ 3 * lamBinEntropy 3 := by
  have hn := h₀.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast h₀
  have key := d.matrixLeCard_2 (S₀ := (⊤ : A.M.Sub Unit)) (t := 1) subInProof_24 (SubmoduleSystem.Sub.matrixEqS _) hS
    (inv_pos.2 h₀) fun _ _ => by simpa using (one_le_inv₀ hnR).2 (by exact_mod_cast h₁)
  rw [ArakelovDegree.supportGtLog, SubmoduleSystem.Sub.comapIffValuation_4, top_inf_eq, d.matrixEqZero_11 hS, d.matrixEqZero_11 subInProof_24] at key
  have equivPerm : d.rationalMapDegreeDefect (directSumSubspace S ⊤) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.rationalMapDegreeDefect (directSumSubspace ⊤ S) (n • Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) :=
    submoduleSystemSubEq d (Equiv.sumComm Unit Unit) (submoduleSystemDirectSumSubmodules subInProof_24 hS) (fun _ => and_comm)
      (by rintro _ (_ | _) <;> simp [hn])
  have evalDistinct :
      (directSumSubspace (⊤ : A.M.Sub Unit) S).map (Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) = ⊤ :=
    top_le_iff.1 fun y _ => ⟨Sum.elim y 0, SubmoduleSystem.Sub.directSumSubmodulesIffInl.2 ⟨trivial, S.1.zero_mem⟩, by
      funext k; cases k; simp [arithmeticActionEqSum, Fintype.sum_sum_type]⟩
  rw [equivPerm, d.addIdentity_31 (submoduleSystemDirectSumSubmodules subInProof_24 hS) _ hn, evalDistinct, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, abs_of_pos hnR]
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, Nat.reduceAdd, Real.log_inv,
    Rat.cast_inv] at key ⊢
  convert key using 2
  ring
theorem selOfForallLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) (h' : ∀ J, A.IsStepGenerated (S' J))
    (le : ∀ J, S J ≤ S' J) : (intermediateFieldGt S h : SubMatrixWordWordData A σ) ≤ intermediateFieldGt S' h' :=
  belowIff_4.2 ⟨fun _ => 1, filterUpwardsAtTop fun J k i => by cases k; cases i; simp,
    .of_forall fun J x hx => ⟨by rw [arithmeticActionEqEval]; exact SubmoduleSystem.Sub.iffIffConst.1 (le J) hx, by simp [arithmeticActionEqEval]⟩⟩
theorem oBound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) : (intermediateFieldGt S h : SubMatrixWordWordData A σ) ≤ o :=
  selOfForallLe h (fun _ => subInProof_24) fun _ => le_top
theorem tendstoGt_9 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FiniteMassSubmoduleSystem.rank (S J)) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => FiniteMassSubmoduleSystem.rank (S J))) := by
  refine tendstoTendstoGt σ.𝒰 (C := 1) (.of_forall fun J => abs_le.2 ⟨?_, ?_⟩)
  · exact neg_one_lt_zero.le.trans ENNReal.toReal_nonneg
  · exact (FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top).trans (by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one]; simp)
variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem closedMonoLe {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) :
    R.U (intermediateFieldGt S h) ≤ R.C.o.pow Unit := by
  rw [ClosedSubmoduleSystem.nIdentity]
  exact (R.mono (oBound h)).trans R.unitInProof.le
theorem mulIdentity_497 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.normLeN (R.U (intermediateFieldGt S h)) φ = φ * ultralimit σ.𝒰 fun J => FiniteMassSubmoduleSystem.rank (S J) := by
  have v := tendsto_nhds_unique (tendstoGtMatrix_6 R φ (S := S) (t := fun _ => 1) (w := h)
    (r := filterLeMul_2 σ) (n := existsFilterMatrix σ)) (σ.tendstoGt_31
      (((tendsto_const_nhds.sub (tendstoGt_9 S)).mul (σ.tendstoGtLog_10 (-φ))).congr fun J =>
        (mul_div_assoc _ _ _).symm)
      (.of_forall fun J => subMatrix_3 d (h J) (valuePos_42 _ _) (oneBound_193 _ hφ)))
  rw [ClosedSubmoduleSystem.normLeN, ← R.C.relIdentity, ClosedSubmoduleSystem.relEqIntegralIdentity (R.C.sup_scale_mem_L φ _ (R.mem _))
    (ClosedSubmoduleSystem.hSTendstoMem φ (R.C.pow_mem Unit)) le_sup_right, ClosedSubmoduleSystem.integralIdentityIdentity_6 φ (R.C.pow_mem Unit),
    R.C.toLatticeSystem.integralIdentityEqZero Unit]
  erw [v]
  simp only [Fintype.card_unit, Nat.cast_one]
  ring
theorem mulIdentityZeroLeOneGt {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) :
    R.C.localRank (R.U (intermediateFieldGt S h)) = ultralimit σ.𝒰 fun J => FiniteMassSubmoduleSystem.rank (S J) :=
  (mulIdentity_497 R h zero_le_one).trans (one_mul _)
theorem closedMem_2 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) : R.C.IsPure (R.U (intermediateFieldGt S h)) :=
  (ClosedSubmoduleSystem.mulIdentity_63 (R.mem _) (closedMonoLe R h)).2 fun φ hφ => by rw [mulIdentity_497 R h hφ, mulIdentityZeroLeOneGt R h]
theorem closedMemMonoGt {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) (h' : ∀ J, A.IsStepGenerated (S' J))
    (e : Tendsto (fun J => RealValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (intermediateFieldGt (fun J => S J ⊓ S' J) fun J => submoduleSystemInf (h J) (h' J)) = R.U (intermediateFieldGt S h) := by
  refine (closedMem_2 R _).sIdentity_3 (closedMem_2 R h) (R.mono (selOfForallLe _ h fun J => inf_le_left))
    (le_of_eq ?_)
  rw [mulIdentityZeroLeOneGt R h, mulIdentityZeroLeOneGt R]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((tendstoGt_9 S).sub (tendstoGt_9 fun J => S J ⊓ S' J)) e)
end SubMatrixWordWordData
end ArithmeticProofFramework
