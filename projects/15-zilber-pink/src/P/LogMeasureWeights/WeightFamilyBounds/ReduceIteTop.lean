module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SpanRangeLam
public import P.LogMeasureWeights.WeightFamilyBounds.SpanRangeLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)

namespace TsubLeTsubRightDivLtIffLtMulTheory

variable {n : ℕ} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)}

theorem xEqY_16 {x y : ZMod (p ^ (n + 1))}
    (h1 : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n))) (h2 : zMod_60 p n x = zMod_60 p n y) :
    x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  unfold zMod_60 at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hlt : ∀ z : ZMod (p ^ (n + 1)), z.val / p ^ n < p := fun z => by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n), mul_comm, ← pow_succ]
    exact ZMod.val_lt z
  rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h2
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val (p ^ n), ← Nat.mod_add_div y.val (p ^ n), h1, h2]

def zMod_101 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), zMod_60 p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => xEqY_16 (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
theorem measurableConditionGtSub_3 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition (n + 1) a) :
    MeasurableCondition n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact (ha.1 m).sub measurable_const
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact le_trans tsub_le_self (hB m μ)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact tsub_le_tsub_right (ha.2.2.1 m μ) 1
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem measurableConditionGt_8 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition (n + 1) a) :
    MeasurableCondition n (fun i μ => if i < n then a i μ else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact ha.1 m
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact hB m μ
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact ha.2.2.1 m μ
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem measurableCondition_51 (j : ℕ) : MeasurableCondition j (coneInProof_2 j 1) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [coneInProof_2]
    split_ifs
    · exact measurable_const
    · exact measurable_const
  · simp only [coneInProof_2]
    split_ifs <;> simp
  · simp only [coneInProof_2]
    split_ifs with h1 h2 <;> simp
    omega
  · simp only [coneInProof_2]
    simp only [show ¬ m < j by omega, ↓reduceIte]

omit [W.IsDense] in
theorem addGt_38 {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (hU : IsUniformLocal fun o => ((submoduleZMod_135 o, submoduleZMod_136 o), Z o))
    (c : ZMod (p ^ n)) : IsUniformLocal (pairVariables (pairVariables (fun o => submoduleZMod_135 o + c * submoduleZMod_136 o) submoduleZMod_136) Z) := by
  let e : (ZMod (p ^ n) × ZMod (p ^ n)) × Γ ≃ (ZMod (p ^ n) × ZMod (p ^ n)) × Γ :=
    { toFun := fun q => ((q.1.1 + c * q.1.2, q.1.2), q.2)
      invFun := fun q => ((q.1.1 - c * q.1.2, q.1.2), q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact ExportDependsOnTheory.submoduleIndep hU e

theorem spanRangeIdentity_18 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c)
    (ha1Impl : ∀ i ≤ n, ∀ μ ∈ windowRange p, 1 ≤ a i μ) (han : ∀ μ ∈ windowRange p, a n μ ≤ 1)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] {F₁ F₂ : MixedSampleSpace → ZMod (p ^ (n + 1))} {Q : MixedSampleSpace → ρ}
    {ConstantCoeffRingHomCondition submoduleZMod_144 : MixedSampleSpace → ZMod (p ^ n)} (hF₁ : IsUniformLocal F₁) (hF₂ : IsUniformLocal F₂)
    (hr₁ : ∀ o, (((F₁ o).val : ℕ) : ZMod (p ^ n)) = ConstantCoeffRingHomCondition o) (hr₂ : ∀ o, (((F₂ o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_144 o)
    (hU : IsUniformLocal (pairVariables (pairVariables ConstantCoeffRingHomCondition submoduleZMod_144) fun o => (zMod_60 p n (F₁ o), Q o))) :
    (spanRange IsSymmSubCondition n (fun i μ => if i < n then a i μ else 0) ConstantCoeffRingHomCondition ⊞₂ spanRange IsSymmSubCondition n c submoduleZMod_144) ⊞₂
        entropyFiltration W (fun o => (zMod_60 p n (F₁ o), Q o)) =
      (spanRange IsSymmSubCondition (n + 1) a F₁ ⊞₂ spanRange IsSymmSubCondition (n + 1) c F₂) ⊞₂ entropyFiltration W Q := by
  set top : MixedSampleSpace → ZMod p := fun o => zMod_60 p n (F₁ o) with htop
  obtain ⟨hLE, hZu, overIndep_2⟩ := indepIff.1 hU
  obtain ⟨hValueNonneg_33, hArtinLSeries, hIndepIff_46⟩ := indepIff.1 hLE
  obtain ⟨hTuImpl, hAevalEqZero_3, hLogLePow_16⟩ := indepIff.1 (show IsUniformLocal (pairVariables top Q) from hZu)
  have fL : IsDeterminedBy ConstantCoeffRingHomCondition (pairVariables ConstantCoeffRingHomCondition submoduleZMod_144) := fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    exact h.1
  have hReduceIte_2 : IsDeterminedBy submoduleZMod_144 (pairVariables ConstantCoeffRingHomCondition submoduleZMod_144) := fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    exact h.2
  have submoduleInProof_51 : IsDeterminedBy top (pairVariables top Q) := fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    exact h.1
  have mvPolynomialEval_2 : IsDeterminedBy Q (pairVariables top Q) := fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    exact h.2
  have hIndepEqHNN : Indep (pairVariables ConstantCoeffRingHomCondition submoduleZMod_144) (pairVariables top Q) := overIndep_2
  have hLogBound_47 : Indep ConstantCoeffRingHomCondition top := hIndepEqHNN.mono fL submoduleInProof_51
  have hEqInProof_38 : Indep top (pairVariables ConstantCoeffRingHomCondition submoduleZMod_144) := hIndepEqHNN.symm.mono submoduleInProof_51 (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  set b : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then a i μ - 1 else 0 with hBEqMatrix
  have hb : MeasurableCondition n b := measurableConditionGtSub_3 ha
  have hb1 : MeasurableCondition (n + 1) b := ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (by omega)⟩
  have hA : spanRange IsSymmSubCondition (n + 1) a F₁ = spanRange IsSymmSubCondition n b ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W F₁ := by
    rw [spanRangeIdentity_7 IsSymmSubCondition (b := b + coneInProof_2 (n + 1) 1) (fun i μ hμ => ?_), addEqCastAdd IsSymmSubCondition hb1 (measurableCondition_51 _) hF₁,
      tendstoGtSingle IsSymmSubCondition hW le_rfl hF₁, (submoduleMatrixEqSpanRange IsSymmSubCondition hb (Nat.le_succ n) hF₁).2]
    · have e1 : lowDigits p n ∘ F₁ = ConstantCoeffRingHomCondition := funext fun o => hr₁ o
      have e2 : lowDigits p (n + 1) ∘ F₁ = F₁ := funext fun o => polynomialIdentityEqX _
      rw [e1, e2]
    · simp only [Pi.add_apply, hBEqMatrix, coneInProof_2]
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (ha1Impl i hi.le μ hμ)).symm
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Pi.one_apply, zero_add]
        exact le_antisymm (han μ hμ) (ha1Impl _ le_rfl μ hμ)
      · simp only [show ¬ i < n by omega, show ¬ i < n + 1 by omega, ↓reduceIte, ha.2.2.2 i (by omega)]
        simp
  have hX : spanRange IsSymmSubCondition n (fun i μ => if i < n then a i μ else 0) ConstantCoeffRingHomCondition = spanRange IsSymmSubCondition n b ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W ConstantCoeffRingHomCondition := by
    rw [spanRangeIdentity_7 IsSymmSubCondition (b := b + coneInProof_2 n 1) (fun i μ hμ => ?_), addEqCastAdd IsSymmSubCondition hb (measurableCondition_51 _) hValueNonneg_33,
      tendstoGtSingle IsSymmSubCondition hW le_rfl hValueNonneg_33]
    · have e2 : lowDigits p n ∘ ConstantCoeffRingHomCondition = ConstantCoeffRingHomCondition := funext fun o => polynomialIdentityEqX _
      rw [e2]
    · simp only [Pi.add_apply, hBEqMatrix, coneInProof_2]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (ha1Impl i hi.le μ hμ)).symm
      · simp only [hi, ↓reduceIte, Pi.zero_apply, add_zero]
  have hC : spanRange IsSymmSubCondition (n + 1) c F₂ = spanRange IsSymmSubCondition n c submoduleZMod_144 := by
    rw [(submoduleMatrixEqSpanRange IsSymmSubCondition hc (Nat.le_succ n) hF₂).2]
    congr 1
    exact funext fun o => hr₂ o
  have hFE : entropyFiltration W F₁ = entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W top := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep hLogBound_47).1]
    apply leAntisymmSetoidBoundEq
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h
      exact xEqY_16 (by rw [hr₁, hr₁, h.1]) h.2
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq, htop]
      exact ⟨by rw [← hr₁ ω, ← hr₁ ω', h], by rw [h]⟩
  have hZImpl : entropyFiltration W (fun o => (zMod_60 p n (F₁ o), Q o)) = entropyFiltration W top ⊞₂ entropyFiltration W Q := (entropyFiltration_pair_and_orthogonal_of_indep hLogLePow_16).1
  have hReduceIte_3 := (IsSymmSubCondition.coneMatrixCondition hValueNonneg_33).2 _ (coneSpanRange IsSymmSubCondition hb (E := ConstantCoeffRingHomCondition))
  have hReduceIte := (IsSymmSubCondition.coneMatrixCondition hValueNonneg_33).2 _ (coneSpanRange IsSymmSubCondition (measurableConditionGt_8 ha) (E := ConstantCoeffRingHomCondition))
  have isCartanSubalgebraEqC := (IsSymmSubCondition.coneMatrixCondition hArtinLSeries).2 _ (coneSpanRange IsSymmSubCondition hc (E := submoduleZMod_144))
  set X := spanRange IsSymmSubCondition n (fun i μ => if i < n then a i μ else 0) ConstantCoeffRingHomCondition with hAlgebraMapEqEval
  set B := spanRange IsSymmSubCondition n b ConstantCoeffRingHomCondition with hBdefImpl
  set C := spanRange IsSymmSubCondition n c submoduleZMod_144 with hCdef
  have s1 : B ⊞₂ (entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W top) = entropyFiltration W top ⊞₂ X := by
    calc B ⊞₂ (entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ entropyFiltration W top) = (entropyFiltration W top ⊞₂ entropyFiltration W ConstantCoeffRingHomCondition) ⊞₂ B := by
          rw [boxMidIdentityEq (entropyFiltration W ConstantCoeffRingHomCondition) (entropyFiltration W top), boxMidIdentityEq B]
      _ = entropyFiltration W top ⊞₂ (entropyFiltration W ConstantCoeffRingHomCondition ⊞₂ B) :=
          (distIdentity_3 hLogBound_47.symm (matrixCondition hTuImpl.1) (submoduleMatrix_3 hTuImpl.1) (submoduleMatrix_3 hValueNonneg_33.1) hReduceIte_3.2).2.symm
      _ = entropyFiltration W top ⊞₂ X := by rw [boxMidIdentityEq (entropyFiltration W ConstantCoeffRingHomCondition) B, hX]
  have s2 : (entropyFiltration W top ⊞₂ X) ⊞₂ C = entropyFiltration W top ⊞₂ (X ⊞₂ C) :=
    (distIdentity_3 hEqInProof_38 (matrixCondition hTuImpl.1) (submoduleMatrix_3 hTuImpl.1) (hReduceIte.2.mono fL) (isCartanSubalgebraEqC.2.mono hReduceIte_2)).2.symm
  have hTraceIdentity : IsPolarToInvariants (X ⊞₂ C) := (polynomialIffMatrixCondition hIndepIff_46 hReduceIte.1 hReduceIte.2 isCartanSubalgebraEqC.2).2 isCartanSubalgebraEqC.1
  have hSubmoduleMatrixIdentity_4 : IsFixedByStabilizer (pairVariables ConstantCoeffRingHomCondition submoduleZMod_144) (X ⊞₂ C) := fun g hg => by
    rw [isometrySmulLipschitzWithEq, hReduceIte.2.mono fL g hg, isCartanSubalgebraEqC.2.mono hReduceIte_2 g hg]
  have s3Impl : (X ⊞₂ C) ⊞₂ (entropyFiltration W top ⊞₂ entropyFiltration W Q) = ((X ⊞₂ C) ⊞₂ entropyFiltration W top) ⊞₂ entropyFiltration W Q :=
    (distIdentity_3 hIndepEqHNN hTraceIdentity hSubmoduleMatrixIdentity_4 ((submoduleMatrix_3 hTuImpl.1).mono submoduleInProof_51) ((submoduleMatrix_3 hAevalEqZero_3.1).mono mvPolynomialEval_2)).2
  rw [hC, hA, hFE, hZImpl, s3Impl, boxMidIdentityEq (X ⊞₂ C) (entropyFiltration W top), ← s2, ← s1]


end TsubLeTsubRightDivLtIffLtMulTheory

end ZeroFreeHalfPlane
