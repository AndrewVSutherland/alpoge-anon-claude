module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
open NumberField Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Fintype (card)

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, logHeightLeFinrank⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, logHeightLeFinrank⟩

private theorem arithmeticLangCondition {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : PointImpl K F} {e e' : ℕ}
    (h : e ≤ e') (hz : AlgOfSizeCondition e' y z) : AlgOfSizeCondition e y z := fun f hf => hz f (algOfSize h hf)

private theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [PointImpl.val, hx]

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]; exact map_zero z.φ

private theorem xNeZero_3 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K}
    (h : z.val x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (valueEqZero_2 z)

private theorem eqOrNeInvZeroEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, valueEqZero_2, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [pointEq z hx, pointEq z hx', ← map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : z.A) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [h1, map_one]

private theorem oneIdentity_466 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {M N : ℕ} (hM : w (M.factorial : F) = 1) (hN : 0 < N) (hNM : N ≤ M) : w (N : F) = 1 := by
  have hle : ∀ n : ℕ, w (n : F) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
  have hmul : w (N : F) * w (k : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, ← hk, hM]
  refine le_antisymm (hle N) ?_
  nlinarith [hle k, w.nonneg (k : F), w.nonneg (N : F)]

private theorem factorialNonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : 0 ≤ evalNeTop w n := by
  unfold evalNeTop; split_ifs <;> positivity

private theorem unfoldLeRflLe_2 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {m n : ℕ} (h : m ≤ n) :
    evalNeTop w m ≤ evalNeTop w n := by
  unfold evalNeTop; split_ifs
  · exact le_rfl
  · exact_mod_cast h

private theorem algOfSize_84 {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hJImpl : DerivationCardCondition G^[4]) {E : FieldCharZeroCharZeroQuotData}
    {g s : ℕ} {D : Fin s → Derivation ℚ E.K E.K} {τ : Fin s → E.K} (b : Fin s) {f : E.K} (hCardLeG_2 : card E.τ ≤ g)
    (hs : s ≤ g) (hD : ∀ a i, AlgOfSize g E.y (D a (E.y i))) (hτ : ∀ a, AlgOfSize (G g) E.y (τ a))
    (hf : AlgOfSize (G g) E.y f) :
    AlgOfSize (G^[6] g) E.y (matrixDetUpdate D τ b f) ∧ AlgOfSize (G^[7] g) E.y (matrixDetUpdate D τ b f)⁻¹ := by
  have hg : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hjacImpl : ∀ u : Fin s → E.K, (∀ a, AlgOfSize (G g) E.y (u a)) →
      AlgOfSize (G^[5] g) E.y (matrixDet_2 D u) ∧ AlgOfSize (G^[5] g) E.y (matrixDet_2 D u)⁻¹ := fun u hu =>
    hJImpl E (G g) s D u (hCardLeG_2.trans hg) (hs.trans hg) (fun a i => algOfSize hg (hD a i)) hu
  have hupImpl : ∀ a, AlgOfSize (G g) E.y (Function.update τ b f a) := by
    intro a
    rcases eq_or_ne a b with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hτ a
  have e6 : G^[6] g = G (G^[5] g) := Function.iterate_succ_apply' G 5 g
  have e7Impl : G^[7] g = G (G^[6] g) := Function.iterate_succ_apply' G 6 g
  have hρ : AlgOfSize (G^[6] g) E.y (matrixDetUpdate D τ b f) := by
    rw [matrixDetUpdate, div_eq_mul_inv, e6]
    exact (hL.1 E (G^[5] g) _ _ (hjacImpl _ hupImpl).1 (hjacImpl τ hτ).2).2.1
  exact ⟨hρ, by rw [e7Impl]; exact (hL.1 E _ _ _ hρ hρ).2.2.2.1⟩

theorem hbestAlgOfSize : ValuationConditionCondition_45 := by
  intro G hG hL hC hNormLeT_2 injectiveAlgebraMap_27 hJImpl E g s γ _ c D τ b hc hs hD hτ hMvPolynomialNeZero_2 F _ _ z w hz hzJ hbest x hIsAlgebraicEqIsIntegral hx
  have hg : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hA : ∀ {i : ℕ} {f : E.K}, i ≤ 12 → AlgOfSize (G^[i] g) E.y f → f ∈ z.A := fun hi hf =>
    hz _ (algOfSize (hG.powLeSize hi le_rfl) hf)
  have hsize := fun f (hf : AlgOfSize (G g) E.y f) =>
    algOfSize_84 hG hL hJImpl b hc.1 hs hD (fun a => (hτ a).2) hf
  obtain ⟨hρ, integrableInProof_22⟩ := hsize x (algOfSize hg hx)
  have hMem_27 : matrixDetUpdate D τ b x ∈ z.A := hA (by norm_num) hρ
  have hOneLeValIff : (matrixDetUpdate D τ b x)⁻¹ ∈ z.A := hA (by norm_num) integrableInProof_22
  let S : Set E.K := {f | f ∈ gen c ∧ AlgOfSize (G g) E.y f}
  have hS : ∀ f : S, f.1 ∈ gen c ∧ AlgOfSize (G g) E.y f.1 := fun f => f.2
  have argumentInProof_39 := hC E (G g) (hc.1.trans hg)
  have hSfinImpl : S.Finite := argumentInProof_39.1.subset fun f hf => hf.2
  let _ : Fintype S := hSfinImpl.fintype
  have hRootsIdentity : card S ≤ G^[2] g := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun f hf => hf.2) argumentInProof_39.1).trans argumentInProof_39.2
  have h7 : ∀ {i : ℕ}, i ≤ 7 → G^[i] g ≤ G^[7] g := fun hi => hG.powLeSize hi le_rfl
  have hCardLeG_2 : card E.τ ≤ G^[7] g := hc.1.trans (hG.bLePow 7 g)
  have infinitePlaceInProof_41 : ∀ f : S, AlgOfSize (G^[7] g) E.y (matrixDetUpdate D τ b f) := fun f =>
    algOfSize (h7 (by norm_num)) (hsize f.1 (hS f).2).1
  have e8 : G^[8] g = G (G^[7] g) := Function.iterate_succ_apply' G 7 g
  have hgen : AlgOfSizeCondition (G (G^[7] g)) E.y z := by
    rw [← e8]; exact arithmeticLangCondition (hG.powLeSize (by norm_num) le_rfl) hz
  have hNle : ∀ {N : ℕ}, N ≤ G (G^[7] g) → N ≤ G^[12] g := fun h =>
    h.trans (by rw [← e8]; exact hG.powLeSize (by norm_num) le_rfl)
  have hvalImpl : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      ∀ strict : Prop, (∀ f : S, ValuationStrictCondition_2 O strict (algebraMap E.K _ (matrixDetUpdate D τ b f)) (algebraMap E.K _ f)) →
        ValuationStrictCondition_2 O strict (algebraMap E.K _ (matrixDetUpdate D τ b x)) (algebraMap E.K _ x) :=
    fun O hO strict h => injectiveAlgebraMap_27 E g s γ c D τ b hc hMvPolynomialNeZero_2 O hO strict
      (fun f hf hfsImpl => h ⟨f, (⟨hf, hfsImpl⟩ : f ∈ gen c ∧ AlgOfSize (G g) E.y f)⟩) x hIsAlgebraicEqIsIntegral hx
  have subringLeCard : ∃ N : ℕ, 0 < N ∧ N ≤ G^[12] g ∧
      w (N : F) * w (z.val (matrixDetUpdate D τ b x)) ≤ evalNeTop w (G^[12] g) := by
    by_cases h0 : z.val (matrixDetUpdate D τ b x) = 0
    · refine ⟨1, one_pos, by have := hG.addLeMax 12 g; omega, ?_⟩
      rw [h0, map_zero, mul_zero]; exact factorialNonneg w _
    have hNeInProof : matrixDetUpdate D τ b x ≠ 0 := xNeZero_3 z h0
    have hr0 : algebraMap E.K (AlgebraicClosure E.K) (matrixDetUpdate D τ b x) ≠ 0 := (map_ne_zero _).2 hNeInProof
    obtain ⟨N, hN, inlInr, k, hk⟩ := hNormLeT_2 E (G^[7] g) S Unit (fun f => matrixDetUpdate D τ b f)
      (fun _ => (matrixDetUpdate D τ b x)⁻¹)
      ⟨hCardLeG_2, hRootsIdentity.trans (h7 (by norm_num)), infinitePlaceInProof_41⟩
      ⟨hCardLeG_2, by rw [Fintype.card_unit]; have := hG.addLeMax 7 g; omega, fun _ => integrableInProof_22⟩
      (fun O hO ha => ⟨(), by
        have hr := (hvalImpl O hO False fun f => ⟨(O.valuation_le_one_iff _).2 (ha f), fun h => h.elim⟩).1
        rw [map_inv₀]
        exact (O.valuation.one_le_val_iff (inv_ne_zero hr0)).2 (by rwa [inv_inv])⟩)
      F z w hgen (fun f => (hbest f.1 (hS f).1 (hS f).2).1)
    rw [eqOrNeInvZeroEq z hMem_27 hOneLeValIff, map_inv₀] at hk
    have hpos : 0 < w (z.val (matrixDetUpdate D τ b x)) := w.pos h0
    refine ⟨N, inlInr, hNle hN, ?_⟩
    calc w (N : F) * w (z.val (matrixDetUpdate D τ b x))
        ≤ evalNeTop w (G (G^[7] g)) * (w (z.val (matrixDetUpdate D τ b x)))⁻¹ * w (z.val (matrixDetUpdate D τ b x)) :=
          mul_le_mul_of_nonneg_right hk hpos.le
      _ = evalNeTop w (G (G^[7] g)) := inv_mul_cancel_right₀ hpos.ne' _
      _ ≤ evalNeTop w (G^[12] g) := unfoldLeRflLe_2 w (hNle le_rfl)
  refine ⟨subringLeCard, fun hna hfac hx1 hτ1 => ?_⟩
  have hs1 : ∀ n : ℝ, evalNeTop w n = 1 := fun n => by simp [evalNeTop, hna]
  obtain ⟨N, inlInr, hNM, complexInProof_7⟩ := subringLeCard
  rw [hs1, oneIdentity_466 w hna hfac inlInr hNM, one_mul] at complexInProof_7
  refine lt_of_le_of_ne complexInProof_7 fun algebraMapInProof_148 => ?_
  have hNeInProof : matrixDetUpdate D τ b x ≠ 0 :=
    xNeZero_3 z fun h => by rw [h, map_zero] at algebraMapInProof_148; exact zero_ne_one algebraMapInProof_148
  have hxneImpl : x ≠ 0 := xNeZero_3 z fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hxA : x ∈ z.A := hA (i := 0) (by norm_num) hx
  have hxi : AlgOfSize (G g) E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hHstop : x⁻¹ ∈ z.A := hA (i := 1) (by norm_num) hxi
  have hfi : ∀ f : S, AlgOfSize (G^[2] g) E.y (f : E.K)⁻¹ := fun f =>
    (hL.1 E (G g) f f (hS f).2 (hS f).2).2.2.2.1
  let a : S ⊕ Unit ⊕ Unit ⊕ Unit → E.K := Sum.elim (fun f => matrixDetUpdate D τ b f)
    (Sum.elim (fun _ => x) (Sum.elim (fun _ => x⁻¹) fun _ => (matrixDetUpdate D τ b x)⁻¹))
  let small : S → E.K := fun f =>
    if w (z.val f) = 1 then matrixDetUpdate D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹
  have hFa : E.FamImpl (G^[7] g) a := by
    refine ⟨hCardLeG_2, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit]
      have h3 := hG.addLeMax 3 g
      have := hG.add_memInProof (i := 3) (x := card S) (y := 3) (hRootsIdentity.trans (hG.powLeSize (by norm_num) le_rfl))
        (by omega)
      have h4 : G^[3 + 1] g ≤ G^[7] g := h7 (by norm_num)
      omega
    · rintro (f | _ | _ | _)
      · exact infinitePlaceInProof_41 f
      · exact algOfSize (hG.bLePow 7 g) hx
      · exact algOfSize (h7 (i := 1) (by norm_num)) hxi
      · exact integrableInProof_22
  have modelInProof_49 : E.FamImpl (G^[7] g) small := by
    refine ⟨hCardLeG_2, hRootsIdentity.trans (h7 (by norm_num)), fun f => ?_⟩
    show AlgOfSize (G^[7] g) E.y
      (if w (z.val f) = 1 then matrixDetUpdate D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)
    split_ifs
    · exact infinitePlaceInProof_41 f
    · exact algOfSize (h7 (i := 1) (by norm_num)) (hS f).2
    · exact algOfSize (h7 (by norm_num)) (hfi f)
  have hAlgebraicClosureMembership : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (small k)) := by
    intro O hO ha
    by_contra hallImpl
    push Not at hallImpl
    have hmem : ∀ i, O.valuation (algebraMap E.K _ (a i)) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (ha i)
    have hxv : O.valuation (algebraMap E.K _ x) = 1 := by
      refine le_antisymm (hmem (.inr (.inl ()))) ((O.valuation.one_le_val_iff ((map_ne_zero _).2 hxneImpl)).2 ?_)
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inl ())))
    have valuationInProof_90 : 1 ≤ O.valuation (algebraMap E.K _ (matrixDetUpdate D τ b x)) := by
      refine (O.valuation.one_le_val_iff ((map_ne_zero _).2 hNeInProof)).2 ?_
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inr ())))
    have hunit : ∀ f : S, ValuationStrictCondition_2 O True (algebraMap E.K _ (matrixDetUpdate D τ b f)) (algebraMap E.K _ f) := by
      intro f
      refine ⟨hmem (.inl f), fun _ hf1 => ?_⟩
      have hk : O.valuation (algebraMap E.K _
          (if w (z.val f) = 1 then matrixDetUpdate D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)) < 1 :=
        hallImpl f
      split_ifs at hk
      · exact hk
      · exact absurd hf1 hk.ne
      · rw [map_inv₀, map_inv₀, hf1, inv_one] at hk; exact absurd hk (lt_irrefl 1)
    exact absurd valuationInProof_90 (not_le.2 ((hvalImpl O hO True hunit).2 trivial hxv))
  have hwa : ∀ i, w (z.val (a i)) ≤ 1 := by
    rintro (f | _ | _ | _)
    · exact (hbest f.1 (hS f).1 (hS f).2).1
    · exact hx1.le
    · show w (z.val x⁻¹) ≤ 1
      rw [eqOrNeInvZeroEq z hxA hHstop, map_inv₀, hx1, inv_one]
    · show w (z.val (matrixDetUpdate D τ b x)⁻¹) ≤ 1
      rw [eqOrNeInvZeroEq z hMem_27 hOneLeValIff, map_inv₀, algebraMapInProof_148, inv_one]
  obtain ⟨N', hN', hValueNonneg_61, k, hk⟩ := hNormLeT_2 E (G^[7] g) _ S a small hFa modelInProof_49 hAlgebraicClosureMembership F z w hgen hwa
  rw [hs1, oneIdentity_466 w hna hfac hValueNonneg_61 (hNle hN'), one_mul] at hk
  have hlt : w (z.val (small k)) < 1 := by
    show w (z.val
      (if w (z.val k) = 1 then matrixDetUpdate D τ b k else if w (z.val k) < 1 then k else (k : E.K)⁻¹)) < 1
    split_ifs with h1 h2
    · exact (hbest k.1 (hS k).1 (hS k).2).2 h1 hτ1
    · exact h2
    · rw [eqOrNeInvZeroEq z (hA (i := 1) (by norm_num) (hS k).2) (hA (by norm_num) (hfi k)), map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))
  exact absurd hk (not_le.2 hlt)

end Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
