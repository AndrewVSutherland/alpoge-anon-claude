module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import P.EntropyEstimates.ScaleWindowEstimates.MatrixBound
public import P.EntropyEstimates.ScaleWindowEstimates.Matrix2
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroExp
public import P.EntropyEstimates.ScaleWindowEstimates.ZModGtAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem rangeLeAdd : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, coeffGt v * ∑ i : Fin m,
          ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (subringInProof_13 m : ℝ) * gam + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : MixedSampleSpace → CoeffEvalCondition (matrixInProof_253 E) N, IsUniformLocal X → ∀ B : FamElimInrDepNilData, B.Is X →
      -conePairing ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X) (FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B) ≤
        5 * m * H X + 5 * κ * (subringInProof_13 m : ℝ) * gam +
          15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + ResidueFamilyEstimates.oneInProof sc 5 := by
  obtain ⟨C, c, weierstrassCurve_31⟩ := DivLtDivOfPosRightRLeTheory.existsNeZeroExp
  refine ⟨C, c, ?_⟩
  intro w sc g hMaxEqBy_2 ε Θ r κ m N _ ϖ i₀ kl hMap hS E hreg hE R hR₁ hR₂ X hX B hB
  set powBoundInProof_14 := FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B with hnB
  have hn0Impl : powBoundInProof_14.firstMoment = 0 := KerMkEqMkTheory.valueEqZero_523 (w := w) B
  have hϖ : (0 : ℝ) < ϖ := by
    rw [hS.hExpIdentity]
    exact mul_pos (by norm_num) (mul_pos g.hValuePos (Real.exp_pos _))
  have valuationAlgebraMap_7 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  set zzImpl : Fin 3 → FamImpl w (CoeffEvalCondition (matrixInProof_253 E) N) := fun i =>
    FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 (matrixInProof_253 E) N)) with hzzImpl
  set matrixInjective := conePairing ((FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R zzImpl).Y X) powBoundInProof_14 with hMatrixIdentity_52
  have hA : ((3 : ℝ) * ϖ)⁻¹ * ∑ i, conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl i).Y X)) powBoundInProof_14 ≤ matrixInjective := by
    have h := IsCoprimeIffGcdEqOneDiteTrueTheory.matrixBound_174 injectiveInProof_2 hptImpl valuationAlgebraMap_7 R zzImpl X powBoundInProof_14 hn0Impl
    have e : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [e] at h
    exact h
  have hCoeffEqZero : conePairing ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X) powBoundInProof_14 = 3 * matrixInjective := by
    have e : (MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X = (3 : ℝ≥0) • (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R zzImpl).Y X := rfl
    rw [e, matrixIdentity_4, hMatrixIdentity_52]
    norm_num
  have hlab : ∀ i : Fin 3, (ϖ : ℝ) * ((padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * conePairing ((famInProof (w := w) m (artinLSeriesFilter_2 i)
      (matrixInProof_47 (matrixInProof_253 E) N)).Y X) powBoundInProof_14) - ϖ * (m + ResidueFamilyEstimates.oneInProof sc 5 / 3) ≤ conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl i).Y X)) powBoundInProof_14 := by
    intro i
    have h := weierstrassCurve_31 w sc g hMaxEqBy_2 ε Θ r κ m N ϖ i₀ kl hMap hS E hE R hR₁ hR₂ X hX B hB i
    have e : conePairing ((FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 (matrixInProof_253 E) N))).Y X) powBoundInProof_14 =
        (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * conePairing ((famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 (matrixInProof_253 E) N)).Y X) powBoundInProof_14 :=
      matrixIdentity_4 _ _ _
    rw [e] at h
    exact h
  have hToBlocksEqSym : ∀ (i : Fin 3) (v : Fin 3), artinLSeriesFilter_2 i = mulEqZero v →
      conePairing ((famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 (matrixInProof_253 E) N)).Y X) powBoundInProof_14 =
        -∑ j : Fin m, ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
          fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
            toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) := by
    intro i v hiv
    rw [KerMkEqMkTheory.matrixInProof_565 (artinLSeriesFilter_2 i) (matrixInProof_47 (matrixInProof_253 E) N) X hX B hB, Finset.sum_range, hiv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => NegMulLogZeroValCastLETheory.zModGtAdd_4 E X hX v j
  set S : Fin 3 → ℝ := fun v => ∑ j : Fin m, ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
      fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
        toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) with hSdef
  have rEqZero := hToBlocksEqSym 0 2 rfl
  have hf1 := hToBlocksEqSym 1 1 rfl
  have hf2 := hToBlocksEqSym 2 0 rfl
  have hc0 : ((padicIntDistinct (artinLSeriesFilter_2 0) : ℝ≥0) : ℝ) = 4 := by simp [padicIntDistinct, artinLSeriesFilter_2]
  have hc1 : ((padicIntDistinct (artinLSeriesFilter_2 1) : ℝ≥0) : ℝ) = 3 := by simp [padicIntDistinct, artinLSeriesFilter_2]
  have hc2Impl : ((padicIntDistinct (artinLSeriesFilter_2 2) : ℝ≥0) : ℝ) = 3 := by simp [padicIntDistinct, artinLSeriesFilter_2]
  have hAlgebraMapNeZero := hlab 0
  have hl1Impl := hlab 1
  have hl2Impl := hlab 2
  rw [hc0, rEqZero] at hAlgebraMapNeZero
  rw [hc1, hf1] at hl1Impl
  rw [hc2Impl, hf2] at hl2Impl
  rw [Fin.sum_univ_three] at hA
  have hAddLeArithmetic_2 : coeffGt 0 = 3 / 5 := by simp [coeffGt, A]; norm_num
  have hCoeffGtIdentity : coeffGt 1 = 3 / 5 := by simp [coeffGt, A]; norm_num
  have hCoeffGtIdentity_3 : coeffGt 2 = 4 / 5 := by simp [coeffGt, A]; norm_num
  rw [Fin.sum_univ_three, hAddLeArithmetic_2, hCoeffGtIdentity, hCoeffGtIdentity_3, ← NegMulLogZeroValCastLETheory.zModGt_52 E X hX] at hreg
  set Q : ℝ := 4 * S 2 + 3 * S 1 + 3 * S 0 with hQ
  have hsum : (ϖ : ℝ) * (-Q - (3 * m + ResidueFamilyEstimates.oneInProof sc 5)) ≤
      conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl 0).Y X)) powBoundInProof_14 + conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl 1).Y X)) powBoundInProof_14 +
        conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl 2).Y X)) powBoundInProof_14 := by
    have e : (ϖ : ℝ) * (-Q - (3 * m + ResidueFamilyEstimates.oneInProof sc 5)) =
        ((ϖ : ℝ) * (4 * -S 2) - ϖ * (m + ResidueFamilyEstimates.oneInProof sc 5 / 3)) + ((ϖ : ℝ) * (3 * -S 1) - ϖ * (m + ResidueFamilyEstimates.oneInProof sc 5 / 3)) +
          ((ϖ : ℝ) * (3 * -S 0) - ϖ * (m + ResidueFamilyEstimates.oneInProof sc 5 / 3)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have hC : (-Q - (3 * m + ResidueFamilyEstimates.oneInProof sc 5)) / 3 ≤ matrixInjective := by
    have e : (-Q - (3 * m + ResidueFamilyEstimates.oneInProof sc 5)) / 3 = ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + ResidueFamilyEstimates.oneInProof sc 5))) := by
      field_simp
    rw [e]
    calc ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + ResidueFamilyEstimates.oneInProof sc 5)))
        ≤ ((3 : ℝ) * ϖ)⁻¹ * (conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl 0).Y X)) powBoundInProof_14 + conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl 1).Y X)) powBoundInProof_14 +
          conePairing (BinaryForms.roundedTruncation R (ϖ • (zzImpl 2).Y X)) powBoundInProof_14) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ matrixInjective := hA
  have hL : 0 ≤ Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) := by
    have h := Real.log_natCast_nonneg (4 * ((m + 1) * κ))
    push_cast at h ⊢
    exact h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) * m ≤ 10 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) := by nlinarith
  rw [hCoeffEqZero]
  linarith

end ArtinLSeries.Filter
