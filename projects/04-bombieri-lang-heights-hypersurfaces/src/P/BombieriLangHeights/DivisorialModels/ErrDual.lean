module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.ExplicitTowerBounds.HgHgg

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition Arithmetic.ExplicitHeights
  Arithmetic.ExplicitHeights.PairLiftTheory

namespace LiftLangCondition_2

theorem hgHgg_2 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : LangImpl.PairAlgebraicIndependentCondition_2 G)
    (hV : RegularConditionCondition G) : LangVojtaWith G' := by
  intro g P T m f distCone hLinearIndependentGt hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := specialisesLeLogHeight hS distCone hind
  obtain ⟨g', hg', hgg', hLtOfLeOfLtIdentity_6⟩ := finrankBound_16 hL.1 g
  have hmgImpl : m ≤ g := by have := distCone.2.1; omega
  obtain ⟨e1, e2, -, -, e5, e6⟩ := sqrtBound (d := finrank ℚ F) hL hmgImpl hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptionalInProof e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (hsizeExceptional hgg' distCone) hLinearIndependentGt
      (fun i => boundedDegree hLtOfLeOfLtIdentity_6 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (exceptionalInProof e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := powBoundInProof_195 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (xLeAdd_4 (G' g) hA (valueNonneg_40 P y) hX hY (by exact_mod_cast e5)).trans ?_
  have hL0Impl := logNonneg_2 F
  have hFinrankEqBy_20 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast e6
  have h7 := mul_le_mul_of_nonneg_right hFinrankEqBy_20 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h8Impl : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le hL0Impl
  nlinarith

theorem hgHgg_3 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : LangImpl.PairAlgebraicIndependentCondition_2 G)
    (hV : PairMvPolynomialCondition G) : RegularPairCondition G' := by
  intro g P T m f distCone hLinearIndependentGt hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := specialisesLeLogHeight hS distCone hind
  obtain ⟨g', hg', hgg', hLtOfLeOfLtIdentity_6⟩ := finrankBound_16 hL.1 g
  have hmgImpl : m ≤ g := by have := distCone.2.1; omega
  obtain ⟨-, -, e3Impl, e4, e5, e6⟩ := sqrtBound (d := finrank ℚ F) hL hmgImpl hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptionalInProof (show G (2 * g) ≤ atSum G' g (finrank ℚ F) from e3Impl) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (hsizeExceptional hgg' distCone) hLinearIndependentGt
      (fun i => boundedDegree hLtOfLeOfLtIdentity_6 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (exceptionalInProof (show atSum G g' (finrank ℚ F) ≤ atSum G' g (finrank ℚ F) from e4) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := powBoundInProof_195 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (xLeAdd_4 (G' g) hA (valueNonneg_40 P y) hX hY (by exact_mod_cast e5)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (logNonneg_2 F) (Nat.cast_nonneg _)
  have hMulIdentity_74 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast e5
  have hFinrankEqBy_20 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast e6
  have h7 := mul_le_mul_of_nonneg_right hMulIdentity_74 hd
  nlinarith

end LiftLangCondition_2

theorem errDual : LiftLangCondition_2 := fun _ _ hL hS => ⟨LiftLangCondition_2.hgHgg_2 hL hS, LiftLangCondition_2.hgHgg_3 hL hS⟩

end Arithmetic.DivisorialModels
