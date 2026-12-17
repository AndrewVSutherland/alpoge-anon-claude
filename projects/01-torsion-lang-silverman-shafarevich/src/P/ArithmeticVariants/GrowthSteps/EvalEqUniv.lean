import P.ArithmeticVariants.GrowthSteps.ClsPrimesCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl MatrixCardCondition_2)
open AbcStatement (ht)
open Fintype (card)
open Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3 (addBound_4 hmonoLeTransLe polynomialMvPolynomial_44)

private theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic.AllDegreesForm.cfInProof_2 F := by
  unfold Arithmetic.AllDegreesForm.cfInProof_2 Arithmetic.AllDegreesForm.cfInProof
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem arithmeticOne {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : MvPolynomialAevalCondition_2 e R t) : MvPolynomialAevalCondition_2 e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem oneLeHeight {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ heightImpl c := by
  unfold Arithmetic.RelativeForm.heightImpl
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valueNonneg_2 (c k)]

theorem evalEqUniv_2 : ClsPrimesCondition := by
  intro hcomapEq hSE hSW hlowerEq _ hT extInProof_4 hTSubsetIcc a G G' hstepImpl dvdTrans_5 hAevalNeZero_5 hBallMembership_2 hadmissible F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize isIntegralInProof_181
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have expInProof_149 : 1 ≤ heightImpl c₀ := oneLeHeight c₀
  have he₀ : 0 ≤ Arithmetic.AllDegreesForm.cfInProof_2 F := valueNonneg_47 F
  have hgg : G g ≤ G' g := hmonoLeTransLe hstepImpl g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hCastNonnegIdentity_17 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases dvdTrans_5 F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize isIntegralInProof_181 with hrel | ⟨γ, _, 𝒮, c, ϑ, hLogLeZ, hc, hvalImpl, hreg, hcoord,
    hq, hstepHcoord_2, hlast⟩
  · refine Or.inr (Or.inl (arithmeticOne hgg ?_ hrel))
    exact (hlowerEq a G G' hstepImpl g (card σ) r 𝓛.s (heightImpl c₀) _ 0 hs ha expInProof_149 he₀ le_rfl
      (mul_nonneg hCastNonnegIdentity_17 (mul_nonneg hCastNonnegIdentity_17 (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := addBound_4 hstepImpl.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, hYbEqLam, hY⟩ := hBallMembership_2 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (polynomialMvPolynomial_44 𝒮 ρ h1 hLogLeZ)
  rcases hSE hT a G G' hstepImpl hAevalNeZero_5 hadmissible F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' hLogLeZ hvalImpl hreg hcoord hι hYbEqLam
      (fun S _ _ c z q t₀ germInProof_16 hw => (hY S c).1 z q t₀ germInProof_16 hw) with hexc | aevalElim_16
  · exact Or.inl hexc
  obtain ⟨E, _, _, _, normBoundInProof, z, q, t₀, germInProof_16, hw, hdegImpl, hcard, hNormBound_7, hzy, hqyImpl⟩ :=
    hSW extInProof_4 F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι hYbEqLam (fun S _ _ c y hy => (hY S c).2 y hy) aevalElim_16
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => valueNonneg_2 (c j)
  have hSLeMul : S ≤ G g * (G g * heightImpl c₀) := by
    calc S ≤ ∑ _j : γ, (G g * heightImpl c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * heightImpl c₀) := by simp
      _ ≤ G g * (G g * heightImpl c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLogLeZ.1) (mul_nonneg hCastNonnegIdentity_17 (by linarith))
  obtain ⟨hHlowerEqHstep_2, hHlowerEqHstep, hLatticeIff⟩ := hlowerEq a G G' hstepImpl g (card σ) r 𝓛.s (heightImpl c₀) _ S hs ha expInProof_149 he₀ hS0 hSLeMul
  have triMapIntCastEq : 1 ≤ PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) := by
    unfold PolynomialElimination.arithmeticInProof_13
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast triMapIntCastEq)
    nlinarith
  obtain ⟨z', hH1, hIdealEqBot, hzHspan_2⟩ := hTSubsetIcc F γ σ E 𝓛.s r (G (G g)) (arithmeticVariants_17 G g (card σ) r 𝓛.s) 𝒮 ρ c _ normBoundInProof
    z q t₀ germInProof_16 hw (hdegImpl.trans (by unfold arithmeticVariants_17; omega)) (hcard.trans (by unfold arithmeticVariants_17; omega))
    (by unfold arithmeticVariants_17; omega) hh hNormBound_7 hzy hqyImpl
  have hRestrictScalarsEqBy : 0 ≤ arithmeticVariants_16 G g (card σ) r 𝓛.s S (Arithmetic.AllDegreesForm.cfInProof_2 F) := by
    unfold arithmeticVariants_16
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ germInProof_16 (arithmeticVariants_16 G g (card σ) r 𝓛.s S (Arithmetic.AllDegreesForm.cfInProof_2 F)) hH1 hw.2.1
      hIdealEqBot with hrel | hspanImpl
  · exact Or.inr (Or.inl (arithmeticOne hgg hHlowerEqHstep hrel))
  refine Or.inr (Or.inr ?_)
  exact hcomapEq a G G' hstepImpl F γ σ r g 𝓛 c₀ x V A ha isIntegralInProof_181 ρ hρ 𝒮 c t ϑ _ _ rfl hLogLeZ hRestrictScalarsEqBy hHlowerEqHstep_2
    (fun k => (hc k).trans hLatticeIff) hreg hcoord hq hstepHcoord_2 z' hH1 hspanImpl (hzHspan_2 t ϑ hreg)

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
