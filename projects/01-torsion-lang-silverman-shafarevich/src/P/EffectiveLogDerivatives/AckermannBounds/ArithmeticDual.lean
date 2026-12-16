import P.EffectiveLogDerivatives.AckermannBounds.ConstantZeroJump
import P.EffectiveLogDerivatives.AckermannBounds.Arithmetic

namespace Arithmetic.AckermannBounds.AckWithReducibleTheory_2
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaNullHeight Arithmetic.AbelianHeights.SizedThetaPresentations Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives ExplicitAbelianVarieties Finset NumberField Height Module

def constantZeroJump_2 : ℕ → ℕ → ℕ → ℕ :=
  subgroupMaxBound E.constantZero EffectiveAlgebra.jumpInProof_3 (jump (jump EffectiveAlgebra.jumpInProof_3)) EffectiveAlgebra.jumpInProof_3

structure HermiteCondition (B : ℕ → ℕ) : Prop where
  good : ValuationCondition B
  algebraicIndependentIdentity : ChainLiftValidData B ArithmeticCondition_69
  hJumpBound : ∀ b, EffectiveAlgebra.jumpInProof_3 b ≤ B b
  sections : ∀ i j k, constantZeroJump_2 i j k ≤ B (i + j + k)
  frames : ∀ g n M, infinitePlaceInProof_8 g M (n + 1) ≤ B (g + n + M)
  relations : ∀ i j k, SpecialLinearGroupData.rangeSlope arithmeticAbelianHeights_13 i ≤ B (i + j + k)

theorem liftJump_2 {G : ℕ → ℕ} (h : ValuationCondition G) : Lift G (jump G) :=
  ⟨h, fun b => by simpa using h.powLeJump (i := 1) (by norm_num) b⟩

theorem existsLift {B : ℕ → ℕ} (hB : HermiteCondition B) {M₃ : ℕ → ℕ → ℕ} (hA : LiftPositivityCondition_3 M₃) : ChainLiftValidData (jump^[3] B)
    (SectionsConesFramesSeparatesData dualInProof_17 (fun g n => 4 * factorialMatrixMatrix g (n + 1)) M₃) := by
  intro G hG
  have h₀ := hB.good
  have up : ∀ i ≤ 3, ∀ b, jump^[i] B b ≤ G b := fun i hi b => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    exact (h₀.jumpLeRoot i j b).trans (hj ▸ hG b)
  have tendstoGtCoeff : ChainLiftValidData B ArithmeticAbelianHeightsCondition_8 := fun G' h =>
    relationsInProof_4.hGGIndepHspanHsize.2.2.2.2 G' fun b => (hB.hJumpBound b).trans (h b)
  have J : ClosedConditionDimCondition 1 B G := ⟨h₀, up 1 (by norm_num)⟩
  have L : Lift B G := ((iterateSuccPos _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ J).1
  have t₀ := tendstoGtCoeff _ fun _ => le_rfl
  have analyticAtId := tendstoGtCoeff G (up 0 (by norm_num))
  have l := (relationsInProof_4.hGGIndepHspanHsize.2.2.2.2 _ fun _ => le_rfl).2.1
  refine ⟨⟨analyticAtId.1, analyticAtId.2.1, analyticAtId.2.2, EffectiveAlgebra.hsizeCard_2 _ _ J t₀.1.1.1 t₀.1.1.2.2.2.1,
    EffectiveAlgebra.genIntermediateField _ _ L t₀.1.1.2.1 t₀.1.1.2.2.2.1, EffectiveAlgebra.hGGInjective _ _ L⟩, explicitInequalities_7 _ _ J t₀, ?_,
    hB.algebraicIndependentIdentity G (up 0 (by norm_num)), ?_, ?_, hA.1, (hA.2 _ _ J).1, (hA.2 _ _ J).2⟩
  · intro 𝒞 g e b N p₀ hs hg hCoeffLeN he hb hsecImpl d n hp K K' _ _ _ _ _ hd t y hI hΔ ht
    refine (coneCondition_12 constantZeroInProof l.2.2.2.2.1 l.2.2.1
      (relationsInProof_4.dualInProof_10 relationsInProof_4.hGGIndepHspanHsize.2.1 _ fun _ => le_rfl)
        𝒞 g e b N p₀ hs hg hCoeffLeN he hb hsecImpl d n hp K K' hd t y hI hΔ ht).trans ?_
    beta_reduce
    gcongr
    exact (hB.sections N d n).trans (up 0 (by norm_num) _)
  · intro g hg
    have hL := unfoldDvdLe g hg
    have hR := SpecialLinearGroupData.levelSlope dualGt g
    refine ⟨Nat.mul_pos hL.1 hR.1, fun M hM hd => ?_⟩
    have hlev := hL.2 M hM ((Dvd.intro _ rfl).trans hd)
    refine ⟨hlev, fun s₀ => ?_⟩
    have h₁ := h₀.jumpImpl
    have h₂ := h₁.jumpImpl
    have L₀ := liftJump_2 h₀
    have L₁ := liftJump_2 h₁
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hG
    have t₁ := tendstoGtCoeff _ h₀.xLeJump
    have le : ∀ b, B b ≤ jump (jump B) b := fun b => (h₀.xLeJump b).trans (h₁.xLeJump b)
    generalize jump (jump B) = H at h₂ L₁ le hG
    have lt := h₂.valuationStrictBound_2 (g + M + s₀)
    have hrel : MatrixSiegelCondition_26 g M (H (g + M + s₀)) := powLePowRightTwoPos_4 ((hB.relations (g + M) s₀ 0).trans (le _))
      (hR.2 M hM ((Dvd.intro_left _ rfl).trans hd))
    have lt₁ := h₂.valuationStrictBound_2 (H (g + M + s₀))
    have lt₂ := h₂.valuationStrictBound_2 (H (H (g + M + s₀)))
    have hAddIdentity_300 := h₂.valuationStrictBound_2 (H (H (H (g + M + s₀))))
    obtain ⟨P, hP⟩ := hgoodMono subfieldSubfield _ _ L₁ t₁ g M _ hlev (by omega)
      (hgoodValuationCondition _ _ L₁ g M _ hlev (by omega) hrel)
    refine ⟨_, by omega, ?_, hgoodLevel _ _ L₁ t₁ (rootSharpMordellConjecture_2 _ _ L₀ t₀) g M _ P hlev hP⟩
    refine le_trans (h₂.powLeSize (i := 4) (j := 99 ^ 1) (by norm_num) le_rfl)
      ((h₂.powLeJump (by norm_num) _).trans (hG _))
  · intro g hg n
    refine ⟨(addGt_48 g hg n).1, fun M hM hd τ hτ K K' _ _ _ _ _ i y w hy hw => ?_⟩
    refine ((addGt_48 g hg n).2 M hM hd τ hτ K K' i y w hy hw).trans ?_
    beta_reduce
    gcongr
    exact (hB.frames g n M).trans (up 0 (by norm_num) _)

def arithmeticDual_2 (M₃ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := arithmeticInProof_12 dualInProof_17 (fun g n => 4 * factorialMatrixMatrix g (n + 1)) M₃

theorem jumpGt_2 {B : ℕ → ℕ} (hB : HermiteCondition B) (S : BirationalData) {M₃ : ℕ → ℕ → ℕ} (hA : LiftPositivityCondition_3 M₃) :
    MatrixSiegelCondition_20 (arithmeticDual_2 M₃) fun g n M d => jump^[6] (jump^[3] B) (g + n + M + d) :=
  jumpGt_3 S (hB.good.valuationConditionEffectiveForm 3) (existsLift hB hA)

end Arithmetic.AckermannBounds.AckWithReducibleTheory_2
