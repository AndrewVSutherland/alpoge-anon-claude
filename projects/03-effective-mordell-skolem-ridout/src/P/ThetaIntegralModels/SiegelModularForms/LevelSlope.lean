module
public import P.ThetaIntegralModels.SiegelModularForms.PowGtMatrixDet
public import P.ThetaIntegralModels.SiegelModularForms.FrameMatrix

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

variable {g M : ℕ}

theorem slopeInProof {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : LevelSlopeCondition level slope)
    (hM : 0 < M) (hdvd : levelInProof_12 level g ∣ M) : MatrixSiegelCondition_26 g M (arithmeticExplicitInequalities_2 slope g M) := by
  obtain ⟨hpos, h4, hvan⟩ := h g
  obtain ⟨injectivePos_2, -, hAevalIdentity_25⟩ := h (g + 1)
  have hMulBound_28 : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hLevelEqDvd : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have hvImpl : SubalgebraOpensPreimageCondition g M (max 1 (slope g M)) := (hvan M hM hMulBound_28).mono (le_max_right _ _)
  have hv' : SubalgebraOpensPreimageCondition (g + 1) M (max 1 (slope (g + 1) M)) :=
    (hAevalIdentity_25 M hM hLevelEqDvd).mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have h1Impl : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have hAckIdentity : 4 ∣ M := h4.trans hMulBound_28
  unfold arithmeticExplicitInequalities_2
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (powGt_61 hM hvImpl h1 a).mono (by omega)
  · have hJImpl := powGt_35 hM hvImpl h1 f
    exact hJImpl.mono (by omega)
  · exact (powGtMatrixDet hM hvImpl h1 E).mono (by omega)
  · exact (frameMatrix_3 hM hAckIdentity (fun a => powGt_61 hM hv' h1Impl a) f c).mono (by omega)

theorem levelSlope {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : LevelSlopeCondition level slope) :
    ArithmeticAbelianHeightsCondition_68 (levelInProof_12 level) (rangeSlope slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : arithmeticExplicitInequalities_2 slope g M ≤ rangeSlope slope (g + M) := by
    unfold rangeSlope
    calc arithmeticExplicitInequalities_2 slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), arithmeticExplicitInequalities_2 slope g M' :=
          Finset.single_le_sum (f := fun M' => arithmeticExplicitInequalities_2 slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), arithmeticExplicitInequalities_2 slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), arithmeticExplicitInequalities_2 slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := slopeInProof h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (c3Impl E).mono hle,
    fun f c => (ofNatCond f c).mono hle⟩

end Arithmetic.AbelianHeights.SpecialLinearGroupData
