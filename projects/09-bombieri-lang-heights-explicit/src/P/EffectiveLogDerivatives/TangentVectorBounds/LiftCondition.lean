module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
open Fintype (card)

private theorem boundedDegree {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : Bounded e H) :
    Bounded e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, boundedDegree h hb, hz⟩

private theorem bBound_8 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem powLeSize {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (bBound_8 hG) hij b

private theorem logBound_5 {G G' : ℕ → ℕ} (hL : Lift G G') {g d : ℕ} (torsionPoints : d ≤ g) :
    (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have encodeInProof_10 : G g ≤ A := bBound_8 hG _
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans encodeInProof_10
  have hd : d ≤ A := by
    have : g ≤ (g + 2) ^ (g + 2) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
    exact le_trans torsionPoints (this.trans (hg2.trans encodeInProof_10))
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprodImpl : (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := by
    calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := hprodImpl
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := powLeSize hG (by norm_num) g
    _ ≤ G' g := hG' g

private theorem logNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact Real.log_nonneg h

theorem liftCondition_61 : LiftCondition_115 := by
  intro hle G G' hL hq cardLeOfAddLeRight hValuationLeOne g σ ν _ _ _ _ ρ hcard hρ F _ _ hdegImpl x v htan
  have hGG' : G g ≤ G' g := (powLeSize hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  have hD := logNonneg_2 F
  set d := finrank ℚ F with hd
  have hd0Impl : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set S : ℝ := ∑ l, ht (x l)
  have hRangeEqSumNonneg : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  by_cases hbig : (G g : ℝ) ≤ S
  · by_cases hvImpl : ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) ∧ (∀ w, matrixDet_3 x v (b w) ≠ 0) ∧
        (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b
    · obtain ⟨a, b, ha, hb, hlt⟩ := hvImpl
      exact .inl (exceptionalInProof hGG' (hValuationLeOne g σ ν ρ hcard hρ F hdegImpl x v a b htan hbig ha hb hlt))
    · right
      intro a b ha hb
      have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b) := fun h => hvImpl ⟨a, b, ha, hb, h⟩
      push Not at hnot
      have : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith
  · right
    intro a b _ _
    push Not at hbig
    have hquot := (cardLeOfAddLeRight g σ ν F ρ x v hcard hρ htan).2.2
    have hJImpl : ∀ I : σ → σ ⊕ ν, logHeight₁ (matrixDet_3 x v I) ≤ d * (G (G g) * (1 + S)) := by
      intro I
      have h := hq (G g) F (σ ⊕ ν) x (matrixDet_3 x v I) (hquot I)
      have : logHeight₁ (matrixDet_3 x v I) = d * ht (matrixDet_3 x v I) := by
        simp only [ht, ← hd]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h hd0Impl.le
    have hfsImpl := hle F (σ → σ ⊕ ν) σ (matrixDet_3 x v) (fun I s => x (I s)) a b
    have hcardB : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
      rw [Fintype.card_fun]
      have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
      have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
      exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
    have hc := logBound_5 hL hdegImpl
    calc infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b
        ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDet_3 x v I) := hfsImpl
      _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => hJImpl I
      _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (1 + G g))) := by
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hd0Impl.le
        gcongr
      _ = (((g + 1) ^ g * d * G (G g) * (1 + G g) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hc
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + G' g := by linarith

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
