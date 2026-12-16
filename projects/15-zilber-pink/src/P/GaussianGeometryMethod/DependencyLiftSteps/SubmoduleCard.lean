import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)

namespace SubmoduleCardCondition_5

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

theorem famInProof_5 {S : SubReadSurjReadData A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → submoduleInProof_16}
    {p p' : ℝ} (h : S.FamImpl Z p) (hp : p ≤ p') : S.FamImpl Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem valueNonneg_230 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ cardInProof_18 x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold cardInProof_18
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem cardEqMul_2 {r : ℕ} (x : ℝ) : cardInProof_18 x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [cardInProof_18]

theorem cardIdentity_58 (K : RealDepData A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem expBound_78 {K : RealDepData A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.memOfValuationLeOne - K.realInProof_2)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 60) (j := 80) (by norm_num), h.powStrictBound_2 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) * 4 = 8 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2

theorem expLePow_6 {K : RealDepData A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.realInProof_2) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.memOfValuationLeOne := mul_nonneg (Nat.cast_nonneg n) h.logDetEqMax.2.1
  have he : Real.exp (-K.realInProof_2) ≤ Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.realInProof_2)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 35) (j := 80) (by norm_num), h.powStrictBound_2 35]
  rw [le_div_iff₀ (h.powStrictBound_2 20)]
  calc 2 * c * Real.exp (-K.realInProof_2) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) * (K.Q : ℝ) ^ 20 := by
          have := h.powStrictBound_2 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2

theorem powBoundInProof_370 {K : RealDepData A n} (h : K.LamLowDepData) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num)
    (by linarith [h.powLeF (i := 0) (j := 20) (by norm_num)])

end SubmoduleCardCondition_5

open SubmoduleCardCondition_5 in
theorem submoduleCard_6 : ArithmeticConditionTypCondition_2 := by
  intro hB A n K hK
  have hfam : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → submoduleInProof_16) (z : 𝒜 → ℝ) (i : ℕ),
      LocMeasureCondition Z z 0 → (∀ α, K.realInProof_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.FamImpl Z (i * K.π) ∧ K.S.FamImpl Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hZImpl hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := famInProof_5 ((hB Z z K.realInProof_2 hZImpl).1 K.S hz) (expBound_78 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨famInProof_5 h4 ?_, h4⟩
    nlinarith [hK.arithmeticOrder.1]
  refine ⟨hfam, ?_⟩
  intro σ _ _ Z z hZImpl hσ
  have hx := hK.logDetEqMax.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [cardIdentity_58]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (hfam Z (K.filterInProof_4 z) i hZImpl (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (valueNonneg_230 hx l.2))
  · rw [cardIdentity_58]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)))
  · intro α γ u hαγ hu
    have hDepPos_3 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have hzeroImpl : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have hbdImpl : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterInProof_4 z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
      intro v hvImpl l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := hvImpl (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.filterInProof_4 z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.realInProof_2) * Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [RealDepData.filterInProof_4]; ring
          _ ≤ Real.exp (z α) * Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by gcongr
          _ = Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDepData.filterInProof_4, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterInProof_4 z) K.realInProof_2 hZImpl).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) hDepPos_3 hzeroImpl hbdImpl
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        powNeZero (updateTop α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [powNeZero, updateTop]
      · simp [powNeZero, updateTop, hl]
    rw [he] at hg
    exact hg.trans (expLePow_6 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hDepPos_3 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hbdImpl : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterInProof_4 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
      intro v hvImpl l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hvImpl (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : cardInProof_18 K.x (∅ : K.C) ≤ 2 * K.x * K.r + cardInProof_18 K.x l.2 := by
          rw [cardEqMul_2]; linarith [valueNonneg_230 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.filterInProof_4 z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realInProof_2 +
                (cardInProof_18 K.x l.2 - K.realInProof_2)) := by
              gcongr; simp only [RealDepData.filterInProof_4]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realInProof_2) *
                Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by gcongr
          _ = Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDepData.filterInProof_4, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterInProof_4 z) K.realInProof_2 hZImpl).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hDepPos_3
      (fun v l hl => hnone v l hl) hbdImpl
    exact ⟨g, hg.trans ((expLePow_6 hK hcard).trans (powBoundInProof_370 hK))⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
