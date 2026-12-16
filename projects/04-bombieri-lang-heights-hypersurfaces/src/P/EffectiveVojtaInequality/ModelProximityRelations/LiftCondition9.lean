module

public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds

open AbcStatement NumberField Height MvPolynomial Module

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hdegImpl.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem bStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) (n : ℕ) : n < G n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (n + 2))) (hG.2 n)

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun n => (bStrictBound hG n).le) hij b

private theorem addBound_223 {G G' : ℕ → ℕ} (hL : Lift G G') {g d N : ℕ} (hN : N ≤ (g + 1) ^ g) :
    N * d * G (G g) * (1 + G (g + d)) ≤ G' (g + d) := by
  obtain ⟨hG, hG'⟩ := hL
  set b := g + d
  have hb := bStrictBound hG b
  have hBaseMembership := bStrictBound hG (G b)
  have hN' : N ≤ G (G b) := hN.trans <| (Nat.pow_le_pow_left (by omega) g).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega)).trans <| (hG.2 b).trans hBaseMembership.le
  have hFInProof : G (G g) ≤ G (G b) := hG.1 (hG.1 (by omega))
  set c := G (G b)
  calc N * d * G (G g) * (1 + G b) ≤ c * c * c * c := by gcongr <;> omega
    _ ≤ (c + 2) ^ (c + 2) := by
      rw [show c * c * c * c = c ^ 4 by ring]
      exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G^[3] b := hG.2 c
    _ ≤ G' b := (powBoundInProof_6 hG (by norm_num) b).trans        (hG' b)

theorem liftCondition_9 : LiftCondition_13 := by
  intro flatAlgebraMap G G' hL hQ hT hN g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hvImpl
  set D := 1 + Real.log |(discr F : ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this))
  have hsum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  rcases le_or_gt ((G (g + finrank ℚ F) : ℝ) * D) (∑ l, ht (x l)) with hbig | finsuppSingle_53
  · by_cases hContradiction : LogDiscrCondition g x v
    · have liftInProof_38 : G g ≤ G' g := (powBoundInProof_6 hL.1 (i := 1) (by norm_num) g).trans (hL.2 g)
      exact .inl (exceptionalInProof liftInProof_38 (hN g σ ν ρ hcard hρ F x v hvImpl hContradiction hbig))
    refine .inr fun a b ha hb => ?_
    have := not_lt.1 fun h => hContradiction ⟨a, b, ha, hb, h⟩
    have : (0 : ℝ) ≤ atSum G' g (finrank ℚ F) * D := by positivity
    linarith
  refine .inr fun a b ha hb => ?_
  set d := finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have hjacImpl (I : σ → σ ⊕ ν) :
      logHeight₁ (matrixDet_3 x v I) ≤ d * (G (G g) * (1 + ∑ l, ht (x l))) := by
    have := hQ (G g) F (σ ⊕ ν) x _ ((hT g σ ν F ρ x v hcard hρ hvImpl).2.2 I)
    rwa [ht, div_le_iff₀ hd, mul_comm] at this
  have hcountImpl : Fintype.card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Fintype.card_le_of_embedding (Function.Embedding.inl)).trans hcard))
  have hnatImpl : ((Fintype.card (σ → σ ⊕ ν) * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) ≤
      atSum G' g d := by exact_mod_cast addBound_223 hL hcountImpl
  push_cast at hnatImpl
  have hptImpl : 1 + ∑ l, ht (x l) ≤ (1 + G (g + d)) * D := by nlinarith
  calc infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b
      ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDet_3 x v I) := flatAlgebraMap F _ σ _ _ a b
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + ∑ l, ht (x l)))) := by
      refine (Finset.sum_le_sum fun I _ => hjacImpl I).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * ((1 + G (g + d)) * D))) := by gcongr
    _ ≤ atSum G' g d * D := by nlinarith
    _ ≤ _ := by linarith

end Arithmetic.V.EffectiveForm.HeightBounds
