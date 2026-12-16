module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.OneLeValuation
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.FamGtAlgOfSize
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.EvalIff
public import P.BombieriLangHeights.DivisorialModels.LogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.CompleteVarieties.LangCondition_2

namespace LangCondition_2

theorem cIdentity {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (z : PointImpl K F) (c : ℚ)
    (hc : (c : K) ∈ z.A) : z.val (c : K) = (c : F) := by
  have hden : ((c.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hnum : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have key : z.val (c : K) * (c.den : F) = (c.num : F) := by
    have h1 : (c : K) * (c.den : K) = (c.num : K) := by
      rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
    have h2 : z.val ((c.den : ℕ) : K) = (c.den : F) := by
      rw [Arithmetic.ExplicitHeights.LiftLangCondition.pointEq z hden]
      exact map_natCast z.φ c.den
    have h3 : z.val ((c.num : ℤ) : K) = (c.num : F) := by
      rw [Arithmetic.ExplicitHeights.LiftLangCondition.pointEq z hnum]
      exact map_intCast z.φ c.num
    rw [← h2, ← Arithmetic.ExplicitHeights.LiftLangCondition.algebraMapInProof_2 z hc hden, h1, h3]
  have hd : (c.den : F) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [eq_div_of_mul_eq hd key]
  exact_mod_cast (Rat.num_div_den c)

theorem unfoldLeRflLe_2 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {M M' : ℝ} (h : M ≤ M') :
    evalNeTop v M ≤ evalNeTop v M' := by
  unfold evalNeTop
  split_ifs <;> first | exact le_rfl | exact h

end LangCondition_2

theorem langCondition_13 : LangCondition_2 := by
  intro _ G G' liftInProof_39 logHeightInProof_12 hNormLeT_2 E g α β _ _ a b ha hb hO F _ _ z w hz hw
  have hG := liftInProof_39.1
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    (Arithmetic.ExplicitHeights.LiftLangCondition.powBoundInProof_6 hG hi g).trans (liftInProof_39.2 g)
  set c : ℚ := evalIff g w with submoduleInProof_696
  have hc0 : c ≠ 0 := by
    rcases evalIffEqFactorial g w with h | h <;> rw [submoduleInProof_696, h] <;> positivity
  obtain ⟨hfam, hHsizeIdentity_3⟩ := famGtAlgOfSize hG logHeightInProof_12.1 E g a ha c (evalIffEqFactorial g w)
  have hg₁ : g ≤ G^[4] g := Arithmetic.ExplicitHeights.LiftLangCondition.powBoundInProof_6 hG (Nat.zero_le 4) g
  have hb₁ : E.FamImpl (G^[4] g) b := famInProof_5 E hg₁ hb
  have h5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hz₁ : AlgOfSizeCondition (G (G^[4] g)) E.y z := arithmeticLangCondition (h5 ▸ hle 5 (by norm_num)) hz
  have hmemc : (c : E.K) ∈ z.A := hz _ (algOfSize (hle 4 (by norm_num)) hHsizeIdentity_3)
  have hTransIdentity_2 : ∀ i, a i ∈ z.A := fun i => hz _ (algOfSize ((hle 0 (by norm_num)).trans' le_rfl) (ha.2.2 i))
  have finsuppSingle_53 : ∀ i, placeAbsoluteValue_2 w (z.val (a i * c)) ≤ 1 := by
    intro i
    rw [Arithmetic.ExplicitHeights.LiftLangCondition.algebraMapInProof_2 z (hTransIdentity_2 i) hmemc, cIdentity z c hmemc]
    exact evalIffLeOne_2 w g _ (hw i)
  obtain ⟨N, hN, inlInr, k, hk⟩ := hNormLeT_2 E (G^[4] g) α β (fun i => a i * c) b hfam hb₁
    (fun O algebraicClosureInProof_19 ha' => oneLeValuation_9 a b c hc0 hO O algebraicClosureInProof_19 ha') F z (placeAbsoluteValue_2 w) hz₁
    finsuppSingle_53
  have hM : G (G^[4] g) ≤ G' g := h5 ▸ hle 5 (by norm_num)
  refine ⟨k, oneLeBound_5 w inlInr (hN.trans hM) _ (hk.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (unfoldLeRflLe_2 _ (by exact_mod_cast hM)) (AbsoluteValue.nonneg _ _)

end Arithmetic.CompleteVarieties
