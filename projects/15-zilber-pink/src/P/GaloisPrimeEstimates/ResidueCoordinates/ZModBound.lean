module

public import P.GaloisPrimeEstimates.ScaleParameters.Quantitative

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry SubLeftInjLtOfLtOfEqTheory

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem fEqG_7 {D a b x y : ℕ} (hD : 0 < D) (hx : x < D) (hy : y < D)
    (h : a * D + x = b * D + y) : a = b ∧ x = y := by
  have h1 : (a * D + x) / D = (b * D + y) / D := by rw [h]
  have h2 : (a * D + x) % D = (b * D + y) % D := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * D), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

theorem indicatorIdentityLtPow {D m a x : ℕ} (ha : a < m) (hx : x < D) : a * D + x < D * m := by
  have h1 : (a + 1) * D ≤ m * D := Nat.mul_le_mul_right D ha
  nlinarith

theorem aEqB_18 {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem zModGt_38 {h : ℕ} {D hLogBound_2 : σ → ℕ} [NeZero h] [∀ α, NeZero (D α)] [∀ α, NeZero (hLogBound_2 α)]
    [∀ α, NeZero (D α * h ^ 2)] {U : MixedSampleSpace → ∀ α, ZMod (hLogBound_2 α)} {V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (h ^ 2)}
    {ValuationMatrixCondition : MixedSampleSpace → ∀ _ : σ, ZMod h} {L : MixedSampleSpace → ∀ α, ZMod (D α)} (hG : IsUniformLocal (pairVariables U (pairVariables V₀ (pairVariables ValuationMatrixCondition L)))) :
    IsUniformLocal fun ω α => (((V₀ ω α + (((ValuationMatrixCondition ω α).val : ℕ) : ZMod (h ^ 2))).val * D α + (L ω α).val : ℕ) :
      ZMod (D α * h ^ 2)) := by
  let f : ((∀ α, ZMod (hLogBound_2 α)) × ((∀ _ : σ, ZMod (h ^ 2)) × ((∀ _ : σ, ZMod h) × (∀ α, ZMod (D α))))) →
      (∀ α, ZMod (D α * h ^ 2)) × ((∀ α, ZMod (hLogBound_2 α)) × (∀ _ : σ, ZMod h)) := fun p =>
    (fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (h ^ 2))).val * D α + (p.2.2.2 α).val : ℕ) :
      ZMod (D α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, permInProof_12⟩ := he
      subst hu permInProof_12
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have := aEqB_18 (indicatorIdentityLtPow (ZMod.val_lt _) (l α).val_lt)
          (indicatorIdentityLtPow (ZMod.val_lt _) (l' α).val_lt) e1
        obtain ⟨h1, h2⟩ := fEqG_7 hD (l α).val_lt (l' α).val_lt this
        exact ⟨add_right_cancel (ZMod.val_injective _ h1), ZMod.val_injective _ h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => (key α).1, trivial, funext fun α => (key α).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hG (Equiv.ofBijective f hf))
  exact this

theorem zModCardLe {n : ℕ} [NeZero n] {E : MixedSampleSpace → ZMod n} (hE : IsUniformLocal E) (c : ℕ) :
    eventProbability (fun ω => (E ω).val < c) ≤ (c : ℝ) / n := by
  classical
  rw [ExportDependsOnTheory.filterIdentityUnivGt hE (fun u => u.val < c), ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => u.val < c).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simpa using hu
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Finset.card_range] at hcard
  have h' : ((Finset.univ.filter fun u : ZMod n => u.val < c).card : ℝ) ≤ c := by exact_mod_cast hcard
  convert h'

theorem addBound_112 {n : ℕ} [NeZero n] {E : MixedSampleSpace → ZMod n} (hE : IsUniformLocal E) (c : ℕ) :
    eventProbability (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n := by
  classical
  rw [ExportDependsOnTheory.filterIdentityUnivGt hE (fun u => n ≤ u.val + c), ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card ≤ (Finset.Ico (n - c) n).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, u.val_lt⟩
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Nat.card_Ico] at hcard
  have : n - (n - c) ≤ c := by omega
  have h' : ((Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card : ℝ) ≤ c := by
    exact_mod_cast hcard.trans this
  convert h'

theorem zModLeAdd_3 {q hLogBound_2 N : ℕ} [NeZero q] [NeZero hLogBound_2] [NeZero N] {P : ℕ} {τ₁ τ₂ : ℝ}
    {Z X : MixedSampleSpace → ZMod q} {U : MixedSampleSpace → ZMod hLogBound_2} {Y : MixedSampleSpace → ZMod N} (hZImpl : IsUniformLocal Z) (hU : IsUniformLocal U)
    (hX : ∀ ω, X ω = Z ω + (((U ω).val : ℕ) : ZMod q) - ((P * (Y ω).val : ℕ) : ZMod q))
    (h1 : (P : ℝ) * N ≤ τ₁ * hLogBound_2) (h2 : (hLogBound_2 : ℝ) ≤ τ₂ * q) :
    eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod hLogBound_2)) ω) ≤ τ₁ + τ₂ := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hLogLeU : (0 : ℝ) < hLogBound_2 := Nat.cast_pos.mpr (NeZero.pos hLogBound_2)
  have hA := zModCardLe hU (P * N)
  have hB := addBound_112 hZImpl hLogBound_2
  have hmono : eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod hLogBound_2)) ω) ≤
      eventProbability (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + hLogBound_2) := by
    unfold eventProbability
    refine MeasureTheory.measureReal_mono (fun ω hUnivGtGood => ?_) (MeasureTheory.measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hUnivGtGood ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2Impl⟩ := hc
    apply hUnivGtGood
    have hy : P * (Y ω).val ≤ (U ω).val := le_trans (Nat.mul_le_mul_left P (Y ω).val_lt.le) hc1
    have hU0Impl : U ω - ((P * (Y ω).val : ℕ) : ZMod hLogBound_2) = (((U ω).val - P * (Y ω).val : ℕ) : ZMod hLogBound_2) := by
      rw [Nat.cast_sub hy, ZMod.natCast_zmod_val]
    have hdltImpl : (U ω).val - P * (Y ω).val < hLogBound_2 := lt_of_le_of_lt (Nat.sub_le _ _) (U ω).val_lt
    have hDetDistinct : (U ω - ((P * (Y ω).val : ℕ) : ZMod hLogBound_2)).val = (U ω).val - P * (Y ω).val := by
      rw [hU0Impl, ZMod.val_natCast, Nat.mod_eq_of_lt hdltImpl]
    have hX' : X ω = (((Z ω).val + ((U ω).val - P * (Y ω).val) : ℕ) : ZMod q) := by
      rw [hX ω, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val]
      ring
    have hlt : (Z ω).val + ((U ω).val - P * (Y ω).val) < q := by omega
    show ((X ω).val : ℤ) = ((Z ω).val : ℤ) + ((U ω - ((P * (Y ω).val : ℕ) : ZMod hLogBound_2)).val : ℤ)
    rw [hDetDistinct, hX', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have aMemB : eventProbability (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + hLogBound_2) ≤
      eventProbability (fun ω => (U ω).val < P * N) + eventProbability (fun ω => q ≤ (Z ω).val + hLogBound_2) := by
    unfold eventProbability
    rw [Set.ofPred_or]
    exact MeasureTheory.measureReal_union_le _ _
  have e1 : (((P * N : ℕ) : ℝ)) / hLogBound_2 ≤ τ₁ := by
    rw [div_le_iff₀ hLogLeU]
    push_cast
    linarith
  have e2 : (hLogBound_2 : ℝ) / q ≤ τ₂ := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem unfoldMeasureRealMonoLe_4 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem subBound_8 {N : ℕ} [NeZero N] {Y : MixedSampleSpace → ZMod N} (hY : IsUniformLocal Y) (t : ℕ) :
    eventProbability (fun ω => t ≤ (Y ω).val) ≤ ((N - t : ℕ) : ℝ) / N := by
  rw [ExportDependsOnTheory.filterIdentityUnivGt hY (fun y => t ≤ y.val)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card ≤ (Finset.Ico t N).card := by
    apply Finset.card_le_card_of_injOn (fun y : ZMod N => y.val)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hy, ZMod.val_lt y⟩
    · intro a _ b _ hab
      exact ZMod.val_injective N hab
  rw [Nat.card_Ico] at hc
  have hc' : ((Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
    exact_mod_cast hc
  convert hc'

theorem unfoldZModLe {h : ℕ} [NeZero h] {Y : MixedSampleSpace → ZMod h} (hY : IsUniformLocal Y) :
    eventProbability (fun ω => Y ω = 0) ≤ 1 / h := by
  rw [ExportDependsOnTheory.filterIdentityUnivGt hY (fun y => y = 0)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod h => y = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have hc' : ((Finset.univ.filter (fun y : ZMod h => y = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  convert hc'

theorem addBound_118 {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] {P : ℕ} {τ : ℝ}
    {X X' : MixedSampleSpace → ZMod q} {Y : MixedSampleSpace → ZMod N} {W : MixedSampleSpace → ZMod M} (hY : IsUniformLocal Y)
    (hX' : ∀ ω, X' ω = X ω + ((P * (Y ω).val : ℕ) : ZMod q) -
      ((P * (Y ω + (((W ω).val : ℕ) : ZMod N)).val : ℕ) : ZMod q))
    (hM : (M : ℝ) ≤ τ * N) :
    eventProbability (fun ω => X' ω ≠ mvPolynomialPolynomial_2 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω) ≤ τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ mvPolynomialPolynomial_2 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω → N - M ≤ (Y ω).val := by
    intro ω hNeInProof
    by_contra hlt'
    have hlt := not_le.mp hlt'
    apply hNeInProof
    have hW : (W ω).val < M := ZMod.val_lt _
    have hsum : (Y ω).val + (W ω).val < N := by omega
    have hWDvdN : (W ω).val < N := by omega
    have hvImpl : (Y ω + (((W ω).val : ℕ) : ZMod N)).val = (Y ω).val + (W ω).val := by
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt hWDvdN]
      exact hsum
    rw [hX' ω, hvImpl]
    simp only [mvPolynomialPolynomial_2]
    push_cast
    ring
  have hMN : N - (N - M) ≤ M := by omega
  calc eventProbability _ ≤ eventProbability (fun ω => N - M ≤ (Y ω).val) := unfoldMeasureRealMonoLe_4 key
    _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := subBound_8 hY _
    _ ≤ (M : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hMN
    _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM

theorem zModBound_13 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : MixedSampleSpace → ZMod (h ^ 2)} {ValuationMatrixCondition : MixedSampleSpace → ZMod h} {L Y₀ : MixedSampleSpace → ZMod D} (hH : IsUniformLocal ValuationMatrixCondition) :
    eventProbability (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((ValuationMatrixCondition ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((ValuationMatrixCondition ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  have key : ∀ ω, (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
        (((((((ValuationMatrixCondition ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
          ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((ValuationMatrixCondition ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2)) → ValuationMatrixCondition ω = 0 := by
    intro ω hNeInProof
    by_contra h0
    apply hNeInProof
    have hh1Impl : 1 ≤ (ValuationMatrixCondition ω).val := Nat.one_le_iff_ne_zero.mpr fun e => h0 ((ZMod.val_eq_zero _).mp e)
    have permInProof_12 : (ValuationMatrixCondition ω).val < h := ZMod.val_lt _
    have hy : (Y₀ ω).val < D := ZMod.val_lt _
    have hl : (L ω).val < D := ZMod.val_lt _
    have hD1 : D ≤ (ValuationMatrixCondition ω).val * D := Nat.le_mul_of_pos_left D hh1Impl
    have hle : (Y₀ ω).val ≤ (ValuationMatrixCondition ω).val * D + (L ω).val := by omega
    have hLogHeightEqBy_2 : ((ValuationMatrixCondition ω).val + 1) * D ≤ h * D := Nat.mul_le_mul_right D permInProof_12
    have hlt : (ValuationMatrixCondition ω).val * D + (L ω).val - (Y₀ ω).val < h * D := by
      have : (ValuationMatrixCondition ω).val * D + (L ω).val < ((ValuationMatrixCondition ω).val + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hW : ((((ValuationMatrixCondition ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val =
        (ValuationMatrixCondition ω).val * D + (L ω).val - (Y₀ ω).val := by
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hh2Impl : (ValuationMatrixCondition ω).val < h ^ 2 := lt_of_lt_of_le permInProof_12 (Nat.le_self_pow two_ne_zero h)
    have hV : (V₀ ω + (((ValuationMatrixCondition ω).val : ℕ) : ZMod (h ^ 2))).val = ((V₀ ω).val + (ValuationMatrixCondition ω).val) % h ^ 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hh2Impl]
    have hmodImpl : ((((V₀ ω).val + (ValuationMatrixCondition ω).val) % h ^ 2 * D : ℕ) : ZMod (D * h ^ 2)) =
        ((((V₀ ω).val + (ValuationMatrixCondition ω).val) * D : ℕ) : ZMod (D * h ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mul_comm D (h ^ 2), Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_mod]
    have hsum : (V₀ ω).val * D + (Y₀ ω).val + ((ValuationMatrixCondition ω).val * D + (L ω).val - (Y₀ ω).val) =
        ((V₀ ω).val + (ValuationMatrixCondition ω).val) * D + (L ω).val := by
      rw [add_assoc, Nat.add_sub_cancel' hle]
      ring
    rw [hW, hV, ← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_add, hmodImpl]
  calc eventProbability _ ≤ eventProbability (fun ω => ValuationMatrixCondition ω = 0) := unfoldMeasureRealMonoLe_4 key
    _ ≤ 1 / h := unfoldZModLe hH

end ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory
