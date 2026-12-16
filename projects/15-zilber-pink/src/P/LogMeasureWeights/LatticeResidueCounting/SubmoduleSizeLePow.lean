module
public import P.LogMeasureWeights.LatticeResidueCounting.ToNatZMod
public import P.LogMeasureWeights.LatticeResidueCounting.ZModLeSubmodule
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {p n H N' : ℕ} {v : ℤ}

theorem valueNonneg_231 (x : SizeCarrier_3 H N') : 0 ≤ ltOfLtOfEq_4 x := by
  unfold ltOfLtOfEq_4 ltOfLtOfEq_5 ltOfLtOfEq_6
  positivity

theorem addNonneg_4 (x : SizeCarrier_3 H N') : 0 ≤ ltOfLtOfEq_4 x + H * ltOfLtOfEq_2 x := by
  have e : ltOfLtOfEq_4 x + H * ltOfLtOfEq_2 x = ltOfLtOfEq_5 x + H * ltOfLtOfEq_7 x := by unfold ltOfLtOfEq_4 ltOfLtOfEq_2; ring
  rw [e]
  unfold ltOfLtOfEq_5 ltOfLtOfEq_7
  positivity

theorem valueNonnegUnfold_4 (hN : 2 ≤ N') {w : ℤ} {K : ℕ} (hw : |w| ≤ K) (x : SizeCarrier_3 H N') :
    |w * ltOfLtOfEq_2 x| ≤ ((K * N' : ℕ) : ℤ) := by
  obtain ⟨a0, a1⟩ := valueNonneg_118 (H := H) hN x
  obtain ⟨b0Impl, b1Impl⟩ := valueNonneg_124 (H := H) hN x
  have hY : |ltOfLtOfEq_2 x| ≤ N' := by
    unfold ltOfLtOfEq_2
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul]
  push_cast
  exact mul_le_mul hw hY (abs_nonneg _) (by positivity)

theorem submoduleLeAdd_8 (hH : 2 ≤ H) (hN : 2 ≤ N') (K M : ℕ) :
    eventProbability (fun o => submoduleInProof_92 H N' o < K ∨ (M : ℤ) ≤ submoduleInProof_92 H N' o) ≤
      ((K + (H * N' - M) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) := by
  classical
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨X, hX, evalInProof_31⟩ := zModIdentity_56 hH hN
  have e : (fun o => submoduleInProof_92 H N' o < K ∨ (M : ℤ) ≤ submoduleInProof_92 H N' o) =
      fun o => (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val) (X o) := by
    funext o
    rw [← evalInProof_31]
    simp only [lieLeNorm]
    apply propext
    omega
  rw [e, ExportDependsOnTheory.filterIdentityUnivGt hX (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by convert univLeAdd_4 (N := H * N') K M)

theorem submoduleIdentity_114 (hH : 2 ≤ H) (hN : 2 ≤ N') (P : ℤ → Prop) :
    eventProbability (fun o => P (submoduleInProof_92 H N' o + H * submoduleInProof_95 N' o)) = eventProbability (fun o => P (submoduleInProof_92 H N' o)) := by
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨g, hg, -⟩ := locIdentity_14 hH hN
  obtain ⟨X, hX, evalInProof_31⟩ := zModIdentity_56 hH hN
  have hloc : Loc (fun o => P (submoduleInProof_92 H N' o)) := by
    rw [← evalInProof_31]
    exact hX.1.comp (fun x : ZMod (H * N') => P ((x.val : ℕ) : ℤ))
  rw [← locIdentity_2 g hloc]
  have e : ∀ o, submoduleInProof_92 H N' o + H * submoduleInProof_95 N' o = submoduleInProof_92 H N' (g.1.symm o) := fun o => (congrFun hg o).symm
  simp only [e]
  rfl

theorem submoduleSizeLePow [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') {H' : ℕ} (hvImpl : |v| ≤ H')
    (hv' : |v + p - H| ≤ 2 * H') :
    eventProbability (fun o => ¬ ToNatCondition p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)) ≤
      6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
  have hQ : 0 < p ^ (n + 1) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  have idealAbsNorm_17 : H * N' < H * N' / p ^ (n + 1) * p ^ (n + 1) + p ^ (n + 1) := Nat.lt_div_mul_add hQ
  have hv2Impl : |v + p - H| ≤ ((2 * H' : ℕ) : ℤ) := by push_cast; exact hv'
  have b1Impl : eventProbability (fun o => ¬ (0 ≤ ltOfLtOfEq v (submoduleSize (ltOfLtOfEq_3 H N') o) ∧
      ltOfLtOfEq v (submoduleSize (ltOfLtOfEq_3 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_)
      (submoduleLeAdd_8 hH hN (H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))
    intro o ho
    rw [submoduleSizeIdentity_5 hH hN o]
    have hw := abs_le.mp (valueNonnegUnfold_4 hN hvImpl (submoduleSize (ltOfLtOfEq_3 H N') o))
    have hU := valueNonneg_231 (submoduleSize (ltOfLtOfEq_3 H N') o)
    unfold ltOfLtOfEq at ho
    generalize v * ltOfLtOfEq_2 (submoduleSize (ltOfLtOfEq_3 H N') o) = w at ho hw
    generalize ltOfLtOfEq_4 (submoduleSize (ltOfLtOfEq_3 H N') o) = U at ho hw hU ⊢
    generalize H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  have b2Impl : eventProbability (fun o => ¬ (0 ≤ ltOfLtOfEq (v + p) (submoduleSize (ltOfLtOfEq_3 H N') o) ∧
      ltOfLtOfEq (v + p) (submoduleSize (ltOfLtOfEq_3 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    have hs := submoduleIdentity_114 hH hN (fun u : ℤ => u < ((2 * H' * N' : ℕ) : ℤ) ∨
      ((H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N' : ℕ) : ℤ) ≤ u)
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) (hs.trans_le
      (submoduleLeAdd_8 hH hN (2 * H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')))
    intro o ho
    rw [submoduleSizeIdentity_5 hH hN o, submoduleSizeIdentity_3 (H := H) hN o]
    have e : ltOfLtOfEq (v + p) (submoduleSize (ltOfLtOfEq_3 H N') o) = (ltOfLtOfEq_4 (submoduleSize (ltOfLtOfEq_3 H N') o) +
        H * ltOfLtOfEq_2 (submoduleSize (ltOfLtOfEq_3 H N') o)) + (v + p - H) * ltOfLtOfEq_2 (submoduleSize (ltOfLtOfEq_3 H N') o) := by
      unfold ltOfLtOfEq
      ring
    rw [e] at ho
    have hw := abs_le.mp (valueNonnegUnfold_4 hN hv2Impl (submoduleSize (ltOfLtOfEq_3 H N') o))
    have hU := addNonneg_4 (submoduleSize (ltOfLtOfEq_3 H N') o)
    generalize (v + p - H) * ltOfLtOfEq_2 (submoduleSize (ltOfLtOfEq_3 H N') o) = w at ho hw
    generalize ltOfLtOfEq_4 (submoduleSize (ltOfLtOfEq_3 H N') o) + H * ltOfLtOfEq_2 (submoduleSize (ltOfLtOfEq_3 H N') o) = U at ho hw hU ⊢
    generalize 2 * H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 ?_) ((add_le_add b1Impl b2Impl).trans ?_)
  · intro o h1 h2 h3
    exact h3 ⟨(not_not.mp h1).1, (not_not.mp h1).2, (not_not.mp h2).1, (not_not.mp h2).2⟩
  have inlInr : (0 : ℝ) < ((H * N' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ha : (H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) ≤
      6 * (H' * N') + 2 * p ^ (n + 1) := by
    rw [show 2 * H' * N' = 2 * (H' * N') by ring]
    generalize H' * N' = K
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at idealAbsNorm_17 ⊢
    generalize H * N' = N at idealAbsNorm_17 ⊢
    generalize p ^ (n + 1) = Q at idealAbsNorm_17 ⊢
    omega
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hInlInrDistinct : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
  calc _ = (((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by rw [← add_div, ← Nat.cast_add]
    _ ≤ ((6 * (H' * N') + 2 * p ^ (n + 1) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) inlInr.le
    _ = 6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
        push_cast
        field_simp

end ZeroFreeHalfPlane
