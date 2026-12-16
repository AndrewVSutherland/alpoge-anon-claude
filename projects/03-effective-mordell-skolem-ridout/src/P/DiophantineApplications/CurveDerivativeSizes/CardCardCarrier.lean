module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition6
import P.DiophantineApplications.FunctionSizeBounds.InlConditionExpSym
import P.DiophantineApplications.CurveDerivativeSizes.TableDual

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Finset
open NatDegreeProdLeTotalWeightEqTheory

section Main
variable {F : Type} [Field F] [NumberField F]

private theorem powBoundInProof_1164 {g : ℕ} (hg : 1 ≤ g) {H : ℝ} (hH : 0 ≤ H) :
    logInProof_46 g H ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  unfold logInProof_46
  have hl2Impl := logBound_65
  rcases Nat.lt_or_ge g 3 with h | h
  · interval_cases g
    · have h4 : Real.log (2 * ((1 : ℕ) : ℝ) + 2) = 2 * Real.log 2 := by
        rw [show (2 * ((1 : ℕ) : ℝ) + 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      norm_num
      nlinarith
    · have h6Impl : Real.log (2 * ((2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      norm_num at h6Impl ⊢
      nlinarith
  · have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h
    have hL : Real.log (2 * (g : ℝ) + 2) ≤ 2 * g + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 2 by linarith)
      linarith
    have hL0Impl : 0 ≤ Real.log (2 * (g : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hpowImpl : ((g : ℝ) + 2) ^ 5 ≤ ((g : ℝ) + 2) ^ (g + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hA : (2 * (g : ℝ) ^ 3 + 2 * g ^ 2 + 2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hB : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hC : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2) ≤
        (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) := by gcongr
    have hpos : (0 : ℝ) ≤ ((g : ℝ) + 2) ^ 5 := by positivity
    nlinarith

private theorem coeffLeB_2 (c : F) (j : ℕ) : ht ((C c : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · simp [valueNonneg_2]

private theorem coeffBound_25 (c : F) (k j : ℕ) :
    ht ((C c * X ^ k : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact le_rfl
  · simp [valueNonneg_2]

private theorem coeffNonpos (k j : ℕ) : ht ((X ^ k : F[X]).coeff j) ≤ 0 := by
  rw [coeff_X_pow]
  split_ifs <;> simp

private theorem coeffBound_38 (v : F) (j : ℕ) : ht ((X - C v : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [valueNonneg_2]

private theorem coeffBound_45 (v : F) (j : ℕ) : ht ((C v - X : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [valueNonneg_2]

private theorem logBound_10 {e g : ℕ} (he : e ≤ g) : ht (e : F) ≤ Real.log (g + 1) := by
  have h := natAbsBound (F := F) (e : ℤ)
  push_cast at h
  rw [h]
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (e : ℝ) ≤ g := by exact_mod_cast he
  apply max_le <;> linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

end Main

section Cases
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem inlConditionAeval_2 {G : ℕ → ℕ} (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) {ι : Type} [Fintype ι]
    {t y : K} (htrImpl : Transcendental F t) {g : ℕ} (hg2 : 2 ≤ g) (hc : Fintype.card ι ≤ g)
    {H Hc : ℝ} (hH : 0 ≤ H) (hHcNonneg : 0 ≤ Hc)
    (hHcLePow : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1))
    (f : ι → K) (hf : ∀ l, InlCondition F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (houseInProof_7 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (hE0 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (idealSpan_49 : ∀ j, ht (E.coeff j) ≤ Hc) :
    InlCondition F t y (G g) (G g * (1 + H)) ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  have hFInProof : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have hPowIdentity_967 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast hFInProof
  refine inlCondition (inlConditionCard htrImpl (by omega) hH hHcNonneg f hf P hP houseInProof_7 E hE0 hE idealSpan_49) ?_ ?_
  · calc (Fintype.card ι + 2) * g + 1 ≤ (g + 2) * g + 1 := by gcongr
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hFInProof
  · calc _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := logLePow_81 hg2 hc hH hHcNonneg hHcLePow
      _ ≤ G g * (1 + H) := by gcongr

variable {G : ℕ → ℕ} {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
  {q : 𝓑.CardCarrier → pointsImpl F K}

private theorem hLeLog_2 (hg : 1 ≤ g) (hH : 0 ≤ H) :
    H ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hL0Impl : 0 ≤ Real.log ((g : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 3]

private theorem inlCondition_36 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (hS : SizedImpl 𝓑 P₀ y g H) (hg2 : 2 ≤ g)
    (a : 𝓑.CardCarrier) :
    InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.s a) := by
  have hH : 0 ≤ H := hNonneg hS
  have hk : (a.2 : ℕ) ≤ g := by
    have := a.2.isLt
    have := hS.cardBound_5 a.1
    omega
  have key := inlConditionAeval_2 hG (ι := Unit) 𝓑.transcendental hg2 (by simp; omega) hH le_rfl
    (le_trans hH (hLeLog_2 (by omega) hH)) (fun _ => 𝓑.dual a.1)
    (fun _ => (hS.basis a.1).2)
    (fun _ => X ^ (a.2 : ℕ)) (fun _ => (natDegree_X_pow_le _).trans hk)
    (fun _ j => coeffNonpos _ j) 1 one_ne_zero (by simp)
    (fun j => by rw [coeff_one]; split_ifs <;> simp)
  simpa [MatrixIsSymmHermiteHermiteData.s] using key

private theorem inlCondition_28 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (hS : SizedImpl 𝓑 P₀ y 1 H) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.CardCarrier) (a b : Fin (𝓑.m + 1)) :
    InlCondition F 𝓑.t y (G 1) (G 1 * (1 + H)) (dualAlgebraMap 𝓑 e a b) := by
  have hH : 0 ≤ H := hNonneg hS
  have hm0 : 𝓑.m = 0 := by have := addLeG_2 hS; omega
  have hn0Impl : Fintype.card 𝓑.CardCarrier = 0 := cardEqZero hS
  have he0 : e = 0 := by omega
  subst he0
  have hE0 : (C ((0 : ℕ) : F) - X : F[X]) ≠ 0 := by
    rw [Nat.cast_zero, map_zero, zero_sub, neg_ne_zero]
    exact X_ne_zero
  have hE1 : (C ((0 : ℕ) : F) - X : F[X]).natDegree ≤ 1 := by
    rw [Nat.cast_zero, map_zero, zero_sub, natDegree_neg, natDegree_X]
  have key := inlConditionExpSym 𝓑.transcendental hH le_rfl (hS.basis 0).2
    ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) (C ((0 : ℕ) : F) - X) hE0 hE1
    (fun j => (coeffBound_45 _ j).trans (by simp))
  have hsum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval ((0 : ℕ) : F))) =
      𝓑.dual 0 * algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) :=
    Finset.sum_eq_single 0
      (fun l _ hl => absurd (Fin.ext (by rw [Fin.val_zero]; have := l.isLt; omega)) hl)
      (by simp)
  have heq : dualAlgebraMap 𝓑 0 a b =
      algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) * 𝓑.dual 0 /
        aeval 𝓑.t (C ((0 : ℕ) : F) - X) := by
    simp only [dualAlgebraMap]
    rw [hsum, mul_comm]
    simp
  rw [heq]
  have hG1Impl : (1 + 2) ^ (1 + 2) ≤ G 1 := hG.2 1
  refine inlCondition key (by omega) ?_
  have realInProof_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have finiteIndexInProof_17 : ht ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) ≤ 3 * H + 2 := by
    have := tableLeLog hS 0 b a 0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, Nat.cast_one] at this ⊢
    norm_num at this
    linarith
  have hl2Impl := logBound_65
  have hPowEqPowLePowRight_113 : (27 : ℝ) ≤ G 1 := by exact_mod_cast hG1Impl
  nlinarith

private theorem inlCondition_34 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (hS : SizedImpl 𝓑 P₀ y g H) (hg2 : 2 ≤ g) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.CardCarrier) (a b : Fin (𝓑.m + 1)) :
    InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (dualAlgebraMap 𝓑 e a b) := by
  have hH : 0 ≤ H := hNonneg hS
  have hm : 𝓑.m + 1 ≤ g := addLeG_2 hS
  have hn : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  set L := Real.log ((g : ℝ) + 1) with hL
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hLogEqBy_199 : Real.log e ≤ L := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0, Nat.cast_zero, Real.log_zero]
      exact hL0Impl
    · exact Real.log_le_log (by exact_mod_cast he0)
        (by have : (e : ℝ) ≤ g := by exact_mod_cast he.trans hn
            linarith)
  have hLogIdentity_3 : Real.log (2 * g + 1) ≤ 2 * L := by
    have hp : Real.log (((g : ℝ) + 1) ^ 2) = 2 * Real.log ((g : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [hL, ← hp]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_12 : L ≤ Real.log (2 * g + 1) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hLogEqLogNatCastNonneg_12 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  set Hc : ℝ := (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) with hHc
  have t1 : 0 ≤ (2 * (g : ℝ) + 1) * H := mul_nonneg (by positivity) hH
  have t2 : 0 ≤ (g : ℝ) * (2 * g + 1) * Real.log e := mul_nonneg (by positivity) hLogEqLogNatCastNonneg_12
  have hHcNonneg : 0 ≤ Hc := by rw [hHc]; linarith
  have hHcLePow : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L := by
    have hDiffs : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    have h1 : (2 * (g : ℝ) + 1) * H ≤ 2 * g ^ 3 * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g) h4]
    have h2 : (g : ℝ) * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
      gcongr
    nlinarith
  have idealSpan_49 : ∀ j, ht ((C (e : F) - X : F[X]).coeff j) ≤ Hc := fun j =>
    (coeffBound_45 _ j).trans ((logBound_10 (he.trans hn)).trans (by rw [hHc]; linarith))
  have hE0 : (C (e : F) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : F[X] => p.coeff 1) h
    simp at this
  have hE1 : (C (e : F) - X : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have key := inlConditionAeval_2 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega)
    hH hHcNonneg hHcLePow (fun l => 𝓑.dual l) (fun l => (hS.basis l).2)
    (fun l => C ((𝓑.table l b a).eval (e : F))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l j => (coeffLeB_2 _ j).trans (tableLeLog hS l b a e)) (C (e : F) - X) hE0 hE1 idealSpan_49
  have heq : dualAlgebraMap 𝓑 e a b =
      (∑ l, aeval 𝓑.t (C ((𝓑.table l b a).eval (e : F))) * 𝓑.dual l) /
        aeval 𝓑.t (C (e : F) - X) := by
    simp [dualAlgebraMap, aeval_C, mul_comm]
  rw [heq]
  exact key

private theorem inlConditionAlgebraMap_4 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (hS : SizedImpl 𝓑 P₀ y g H)
    (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.CardCarrier) : InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (algebraMapInProof_30 𝓑 q j) := by
  have hH : 0 ≤ H := hNonneg hS
  have hn : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  have hL0Impl : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hHcNonneg : 0 ≤ 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) := by positivity
  have hX : 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) ≤
      2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
    have : (2 * (g : ℝ)) * Real.log (g + 1) ≤ (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
      apply mul_le_mul_of_nonneg_right _ hL0Impl
      nlinarith
    nlinarith
  have key := inlConditionAeval_2 hG (ι := 𝓑.CardCarrier) 𝓑.transcendental hg2 hn hH hHcNonneg hX
    (fun a => 𝓑.dual a.1) (fun a => (hS.basis a.1).2)
    (fun a => C (matrixCardCarrier 𝓑 q a j) * X ^ (a.2 : ℕ))
    (fun a => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := a.2.isLt
      have := hS.cardBound_5 a.1
      omega))
    (fun a i => (coeffBound_25 _ _ _).trans (logBound_441 hS hq a j))
    1 one_ne_zero (by simp)
    (fun i => by rw [coeff_one]; split_ifs <;> simpa using hHcNonneg)
  have heq : algebraMapInProof_30 𝓑 q j = (∑ a, aeval 𝓑.t (C (matrixCardCarrier 𝓑 q a j) *
      X ^ (a.2 : ℕ)) * 𝓑.dual a.1) / aeval 𝓑.t (1 : F[X]) := by
    simp [algebraMapInProof_30, MatrixIsSymmHermiteHermiteData.s, aeval_C, mul_assoc]
  rw [heq]
  exact key

private theorem inlCondition_26 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (hS : SizedImpl 𝓑 P₀ y g H)
    (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.CardCarrier) : InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (algebraMapValue 𝓑 q j) := by
  have hH : 0 ≤ H := hNonneg hS
  have hm : 𝓑.m + 1 ≤ g := addLeG_2 hS
  have hvImpl : ∀ f, (f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual) →
      ht (valueImpl (q j) f) ≤ H := fun f hf => ((hq j).2.2 f hf).2
  have key := inlConditionAeval_2 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega) hH
    hH (hLeLog_2 (by omega) hH) (fun l => 𝓑.ω l) (fun l => (hS.basis l).1)
    (fun l => C (valueImpl (q j) (𝓑.dual l))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l i => (coeffLeB_2 _ i).trans (hvImpl _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))
    (X - C (valueImpl (q j) 𝓑.t)) (X_sub_C_ne_zero _) (natDegree_X_sub_C _).le
    (fun i => (coeffBound_38 _ i).trans (hvImpl _ (Or.inl rfl)))
  have heq : algebraMapValue 𝓑 q j = (∑ l, aeval 𝓑.t (C (valueImpl (q j) (𝓑.dual l))) * 𝓑.ω l) /
      aeval 𝓑.t (X - C (valueImpl (q j) 𝓑.t)) := by
    simp [algebraMapValue, aeval_C]
  rw [heq]
  exact key

private theorem addLePow_246 {n M g : ℕ} (hn : n ≤ g) (hM : M ≤ g) (hg : 1 ≤ g) :
    (1 + 2 * M + n + (n + 1) * (M * M)) + n * (1 + 2 * M + n + (n + 1) * (M * M)) + 2 * n +
      n * n + (n + 1) * n + 2 * (n + 1) ≤ (g + 2) ^ (g + 2) :=
  calc _ ≤ (1 + 2 * g + g + (g + 1) * (g * g)) + g * (1 + 2 * g + g + (g + 1) * (g * g)) + 2 * g +
        g * g + (g + 1) * g + 2 * (g + 1) := by gcongr
    _ = g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 := by ring
    _ ≤ (g + 2) ^ (g + 2) := cardNonneg_2 hg

end Cases

theorem cardCardCarrier_2 : ValuationConditionNumberField_3 := by
  classical
  intro G hG F K _ _ _ _ 𝓑 P₀ y g H q hS hq hN
  have hm : 𝓑.m + 1 ≤ g := addLeG_2 hS
  have hH : 0 ≤ H := hNonneg hS
  have hg1 : 1 ≤ g := by omega
  have hn : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  have hFInProof : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have hPowIdentity_967 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast hFInProof
  have hDerivativeIdentity_2 : g + 1 ≤ G g := by
    calc g + 1 ≤ (g + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hFInProof
  have hMemFilterIdentity : (0 : ℝ) ≤ 1 + H := by linarith
  set n := Fintype.card 𝓑.CardCarrier with denInProof_13
  set L := Real.log ((g : ℝ) + 1) with hL
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  let finiteSet_18 : Finset K := {𝓑.t}
  let univImage_43 : Finset K := univ.image 𝓑.ω
  let univImage_47 : Finset K := univ.image 𝓑.dual
  let univImage_45 : Finset K := univ.image 𝓑.s
  let rangeUniv : Finset K := ((range (n + 1)) ×ˢ (univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1)))).image
      (fun p => dualAlgebraMap 𝓑 p.1 p.2.1 p.2.2)
  let fs : Finset K := finiteSet_18 ∪ univImage_43 ∪ univImage_47 ∪ univImage_45 ∪ rangeUniv
  let valuationBound_9 : Finset F := ((univ : Finset 𝓑.CardCarrier) ×ˢ fs).image (fun p => valueImpl (q p.1) p.2)
  let mulIdentity_299 : Finset F :=
    (univ : Finset (𝓑.CardCarrier × 𝓑.CardCarrier)).image (fun p => matrixCardCarrier 𝓑 q p.1 p.2)
  let diffs : Finset F := (range (n + 1) ×ˢ (univ : Finset 𝓑.CardCarrier)).image
    (fun p : ℕ × 𝓑.CardCarrier => ((p.1 : F) - valueImpl (q p.2) 𝓑.t)⁻¹)
  let prods : Finset F := (range (n + 1)).image (fun e : ℕ => ∏ j, ((e : F) - valueImpl (q j) 𝓑.t))
  let finiteSet_20 : Finset F :=
    (range (n + 1)).image (fun e : ℕ => (∏ j, ((e : F) - valueImpl (q j) 𝓑.t))⁻¹)
  let cs : Finset F := valuationBound_9 ∪ mulIdentity_299 ∪ diffs ∪ prods ∪ finiteSet_20
  let univImage_46 : Finset K := univ.image (algebraMapInProof_30 𝓑 q)
  let univImage_42 : Finset K := univ.image (algebraMapValue 𝓑 q)
  let Γ : Finset K := fs ∪ univImage_46 ∪ univImage_42 ∪ cs.image (algebraMap F K)
  have hFEqDual : ∀ f ∈ fs, f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = dualAlgebraMap 𝓑 e a b := by
    intro f hf
    rcases mem_union.1 hf with hf | hF
    · rcases mem_union.1 hf with hf | hS'
      · rcases mem_union.1 hf with hf | hD
        · rcases mem_union.1 hf with hT | hW
          · exact Or.inl (mem_singleton.1 hT)
          · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
            exact Or.inr (Or.inl ⟨l, Or.inl rfl⟩)
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
          exact Or.inr (Or.inl ⟨l, Or.inr rfl⟩)
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
        exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
      have he := mem_range.1 (mem_product.1 hp).1
      exact Or.inr (Or.inr (Or.inr ⟨e, by omega, a, b, rfl⟩))
  have hcs : ∀ c ∈ cs, DualCardCondition 𝓑 q c := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · rcases mem_union.1 hc with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · rcases mem_union.1 hc with hc | hc
          · obtain ⟨⟨j, f⟩, hp, rfl⟩ := mem_image.1 hc
            exact Or.inl ⟨j, f, hFEqDual f (mem_product.1 hp).2, rfl⟩
          · obtain ⟨⟨a, j⟩, -, rfl⟩ := mem_image.1 hc
            exact Or.inr (Or.inl ⟨a, j, rfl⟩)
        · obtain ⟨⟨e, j⟩, hp, rfl⟩ := mem_image.1 hc
          have he := mem_range.1 (mem_product.1 hp).1
          exact Or.inr (Or.inr ⟨e, by omega, Or.inl ⟨j, rfl⟩⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
        have he := mem_range.1 he
        exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inl rfl)⟩)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have he := mem_range.1 he
      exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inr rfl)⟩)
  have hconst : ∀ c ∈ cs, InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (algebraMap F K c) := by
    intro c hc
    refine inlCondition (inlConditionAlgebraMap 𝓑.t y c) (Nat.zero_le _) ?_
    calc ht c ≤ logInProof_46 g H := logBound_426 hS hq hN (hcs c hc)
      _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := powBoundInProof_1164 hg1 hH
      _ ≤ G g * (1 + H) := by gcongr
  have hbasis : ∀ f, InlCondition F 𝓑.t y g H f → InlCondition F 𝓑.t y (G g) (G g * (1 + H)) f := by
    intro f hf
    refine inlCondition hf (by omega) ?_
    have : (g : ℝ) + 1 ≤ G g := by exact_mod_cast hDerivativeIdentity_2
    nlinarith
  have hempty : g = 1 → IsEmpty 𝓑.CardCarrier := by
    intro h1
    subst h1
    exact Fintype.card_eq_zero_iff.1 (cardEqZero hS)
  have hDualIdentity_5 : ∀ f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = dualAlgebraMap 𝓑 e a b) → f ∈ fs := by
    rintro f (rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_singleton_self _))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
    · exact mem_union_right _ (mem_image.2 ⟨(e, a, b), mem_product.2 ⟨mem_range.2 (by omega),
        mem_univ _⟩, rfl⟩)
  have hcs' : ∀ c, DualCardCondition 𝓑 q c → c ∈ cs := by
    rintro c (⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, ⟨j, rfl⟩ | rfl | rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(j, f), mem_product.2 ⟨mem_univ _, hDualIdentity_5 f hf⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, j), mem_univ _, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩)
  refine ⟨Γ, ?_, ?_, ?_, by omega⟩
  ·
    have c1 : Γ.card ≤ (fs ∪ univImage_46 ∪ univImage_42).card + (cs.image (algebraMap F K)).card := card_union_le _ _
    have c2 : (fs ∪ univImage_46 ∪ univImage_42).card ≤ (fs ∪ univImage_46).card + univImage_42.card := card_union_le _ _
    have c3Impl : (fs ∪ univImage_46).card ≤ fs.card + univImage_46.card := card_union_le _ _
    have ofNatCond : fs.card ≤ (finiteSet_18 ∪ univImage_43 ∪ univImage_47 ∪ univImage_45).card + rangeUniv.card := card_union_le _ _
    have ofNatCond_2 : (finiteSet_18 ∪ univImage_43 ∪ univImage_47 ∪ univImage_45).card ≤ (finiteSet_18 ∪ univImage_43 ∪ univImage_47).card + univImage_45.card := card_union_le _ _
    have dvdRflAlg : (finiteSet_18 ∪ univImage_43 ∪ univImage_47).card ≤ (finiteSet_18 ∪ univImage_43).card + univImage_47.card := card_union_le _ _
    have dvdRflMk : (finiteSet_18 ∪ univImage_43).card ≤ finiteSet_18.card + univImage_43.card := card_union_le _ _
    have htFinrankBound : finiteSet_18.card = 1 := card_singleton _
    have mkHu : univImage_43.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have valuePosOneNeZero : univImage_47.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have arithmeticConstantTuple_3 : univImage_45.card ≤ n := card_image_le.trans (by simp [denInProof_13])
    have hAddCommIdentity : rangeUniv.card ≤ (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) :=
      card_image_le.trans (by simp [card_product])
    have hAddCommIdentity_2 : univImage_46.card ≤ n := card_image_le.trans (by simp [denInProof_13])
    have hCardEqCardImageLe_5 : univImage_42.card ≤ n := card_image_le.trans (by simp [denInProof_13])
    have hImageEqCardImageLe : (cs.image (algebraMap F K)).card ≤ cs.card := card_image_le
    have hCardEqCardUnionLe : cs.card ≤ (valuationBound_9 ∪ mulIdentity_299 ∪ diffs ∪ prods).card + finiteSet_20.card := card_union_le _ _
    have hValuationBoundIdentity_2 : (valuationBound_9 ∪ mulIdentity_299 ∪ diffs ∪ prods).card ≤ (valuationBound_9 ∪ mulIdentity_299 ∪ diffs).card + prods.card :=
      card_union_le _ _
    have hValuationBoundEqCardUnionLe : (valuationBound_9 ∪ mulIdentity_299 ∪ diffs).card ≤ (valuationBound_9 ∪ mulIdentity_299).card + diffs.card := card_union_le _ _
    have hValuationBoundEqCardUnionLe_2 : (valuationBound_9 ∪ mulIdentity_299).card ≤ valuationBound_9.card + mulIdentity_299.card := card_union_le _ _
    have hValuationBoundEqCardImageLe : valuationBound_9.card ≤ n * fs.card := card_image_le.trans (by simp [card_product, denInProof_13])
    have hCardEqCardImageLe_4 : mulIdentity_299.card ≤ n * n := card_image_le.trans (by simp [denInProof_13])
    have hDiffsEqCardImageLe : diffs.card ≤ (n + 1) * n := card_image_le.trans (by simp [card_product, denInProof_13])
    have hProdsEqCardImageLe : prods.card ≤ n + 1 := card_image_le.trans (by simp)
    have hLogEqBy_32 : finiteSet_20.card ≤ n + 1 := card_image_le.trans (by simp)
    have hC2Nonneg : valuationBound_9.card ≤ n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) :=
      hValuationBoundEqCardImageLe.trans (Nat.mul_le_mul_left _ (by omega))
    calc Γ.card ≤ (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) +
          n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) + 2 * n + n * n +
          (n + 1) * n + 2 * (n + 1) := by omega
      _ ≤ (g + 2) ^ (g + 2) := addLePow_246 hn hm hg1
      _ ≤ G g := hFInProof
  ·
    intro f hf
    have hHvalid : G g ≤ G (G g) := hG.1 (by omega)
    suffices h : InlCondition F 𝓑.t y (G g) (G g * (1 + H)) f from
      inlCondition h hHvalid (by gcongr)
    have hGH : (0 : ℝ) ≤ G g * (1 + H) := mul_nonneg (Nat.cast_nonneg _) hMemFilterIdentity
    rcases mem_union.1 hf with hf | hc
    · rcases mem_union.1 hf with hf | hk
      · rcases mem_union.1 hf with hf | hp
        · rcases mem_union.1 hf with hf | hF
          · rcases mem_union.1 hf with hf | hS'
            · rcases mem_union.1 hf with hf | hD
              · rcases mem_union.1 hf with hT | hW
                · rw [mem_singleton.1 hT]
                  exact inlCondition (existsInlCondition 𝓑.t y) (by omega) hGH
                · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
                  exact hbasis _ (hS.basis l).1
              · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
                exact hbasis _ (hS.basis l).2
            · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
              rcases Nat.lt_or_ge g 2 with hg2 | hg2
              · exact ((hempty (by omega)).false a).elim
              · exact inlCondition_36 hG hS hg2 a
          · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
            have he : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
            rcases Nat.lt_or_ge g 2 with hg2 | hg2
            · have hCardEqBy_11 : g = 1 := by omega
              subst hCardEqBy_11
              exact inlCondition_28 hG hS         he a b
            · exact inlCondition_34 hG hS hg2 he a b
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
          rcases Nat.lt_or_ge g 2 with hg2 | hg2
          · exact ((hempty (by omega)).false j).elim
          · exact inlConditionAlgebraMap_4 hG hS hq hg2 j
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hk
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · exact ((hempty (by omega)).false j).elim
        · exact inlCondition_26 hG hS hq hg2 j
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact hconst c hc'
  ·
    have hDiffs_2 : ∀ f ∈ fs, f ∈ Γ := fun f h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    refine ⟨hDiffs_2 _ (hDualIdentity_5 _ (Or.inl rfl)),
      fun l => ⟨hDiffs_2 _ (hDualIdentity_5 _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))),
      hDiffs_2 _ (hDualIdentity_5 _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩)))⟩,
      fun a => hDiffs_2 _ (hDualIdentity_5 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))), fun j => ⟨?_, ?_⟩,
      fun e he a b => hDiffs_2 _ (hDualIdentity_5 _ (Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)))),
      fun c hc => mem_union_right _ (mem_image_of_mem _ (hcs' c hc))⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ j))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end Corollaries.Curves
