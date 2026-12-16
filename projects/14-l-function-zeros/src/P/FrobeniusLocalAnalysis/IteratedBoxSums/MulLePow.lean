module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NumberFieldIsGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

theorem mulBoundInProof_155 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} {S : LamDenseIsDenseLamData h c p} {𝒢 : Set (h.W.M.F × h.W.M.F)}
    {A : ℝ≥0} {ρ γ : ℝ} (hI : Indep S 𝒢 A ρ γ) (z : h.W.M.F) (hz : MatrixDerivationCondition h.toExt ρ z) (r : ℕ)
    (y u w : ℕ → h.W.M.F) (pt : ℕ → S.X) (hyuImpl : ∀ j < r, (y j, u j) ∈ 𝒢)
    (hw : ∀ j < r, MatrixDerivationCondition h.toExt ρ (w j)) (hap : ∀ j < r, OrderDualCondition h.toExt {u j} {z, w j})
    (h0 : ∀ j < r, pt j = S.isUnitIffEval (A • (u j ⊞₂ w j))) (h1 : ∀ j < r, pt (j + 1) = S.isUnitIffEval (A • w j)) :
    S.b z (pt 0) - r * ((A : ℝ) * γ) ≤ S.b z (pt r) := by
  have key : ∀ n, n ≤ r → S.b z (pt 0) - n * ((A : ℝ) * γ) ≤ S.b z (pt n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < r := hn
      have ih' := ih hlt.le
      have hd := hI.drop (y n) (u n) (hyuImpl n hlt) z (w n) hz (hw n hlt) (hap n hlt)
      rw [← h0 n hlt, ← h1 n hlt] at hd
      push_cast
      calc S.b z (pt 0) - ((n : ℝ) + 1) * ((A : ℝ) * γ)
          = (S.b z (pt 0) - n * ((A : ℝ) * γ)) - (A : ℝ) * γ := by ring
        _ ≤ S.b z (pt n) - (A : ℝ) * γ := sub_le_sub_right ih' _
        _ ≤ S.b z (pt (n + 1)) := sub_le_comm.mp (abs_sub_le_iff.mp hd).1
  exact key r le_rfl

theorem mulLePow_73 (k : ℕ) (E : LocalResolutionData L) (hE : E.SubringLamCondition (k + 2)) (r : ℕ) (hr : (r : ℝ) ≤ E.Z) :
    (r : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  obtain ⟨-, hZT, hγ⟩ := hE
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZImpl
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hβ := E.g.hValuePos
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ hZ0).le
  have ncardInProof_5 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := le_trans hZT (le_self_pow₀ hT (by omega))
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := le_trans hγ (inv_anti₀ (pow_pos hZ0 _) ncardInProof_5)
  rw [hA]
  calc (r : ℝ) * (E.g.β * E.Z * E.γ) ≤ E.Z * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        have hIsIntegralEqBy : 0 ≤ E.g.β * E.Z := (mul_pos hβ hZ0).le
        exact mul_le_mul hr (mul_le_mul_of_nonneg_left hγ' hIsIntegralEqBy) (mul_nonneg hIsIntegralEqBy E.hValuePos_13.le) hZ0.le
    _ = E.g.β * (E.Z ^ k)⁻¹ := by
        field_simp
        ring

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory

end
