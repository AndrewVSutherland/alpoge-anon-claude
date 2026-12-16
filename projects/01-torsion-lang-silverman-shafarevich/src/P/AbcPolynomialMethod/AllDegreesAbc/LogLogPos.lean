import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (inrInProof mvPolynomialSupport_3 zilberPinkHeightsIdentity mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup logMvPolynomial mvPolynomialSupport supportSup)

private lemma powLeHouse (hH : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ eeInProof q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (eeInProof q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold eeInProof
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma powEqLog_5 (hH : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    varLocalHeight ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [varLocalHeight, hh, max_eq_right h1, Real.log_pow]

private lemma mvPolynomialIdentity_279 {ι : Type} (w : ι → ℕ) (l : ι) : supportSup w (X l : MvPolynomial ι ℤ) = w l := by
  simp [supportSup, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem logLogPos_3 : NumberFieldPrimeCondition_14 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJImpl hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < mvPolynomialSupport_2 k := by simp only [mvPolynomialSupport_2]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := powLeHouse hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have hLogIdentity_144 : varLocalHeight (z (u j)) = Real.log (house (z (u j) : F)) := by rw [varLocalHeight, max_eq_right h1]
  have hLogEqBy_125 : (eeInProof q (z (u j)) : ℝ) * Real.log q ≤ varLocalHeight (z (u j)) := by
    rw [hLogIdentity_144, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : varLocalHeight (z (u j)) - eeInProof q (z (u j)) * Real.log q < Real.log q := by
    rw [hLogIdentity_144]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨hzlImpl, inlInProof_57, hLe_55⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [inlInr_20, mvPolynomialInProof_70, inlSubgroup, inlInr_19, inrInProof, mvPolynomialInProof_138, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (mvPolynomialSupport_2 k : ℝ)) * (mvPolynomialSupport_2 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (varLocalHeight (z (u j)) - eeInProof q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ mvPolynomialSupport_2 k * J := hQ
  · simp only [inlInr_20, mvPolynomialInProof_70, inlSubgroup, inlInr_19, inrInProof, mvPolynomialInProof_138, Matrix.cons_val_one, Matrix.cons_val_zero, mvPolynomialIdentity_279]
    have hR : (0 : ℝ) < mvPolynomialSupport n k := by simp only [mvPolynomialSupport]; push_cast; positivity
    have hCircleIntegrableEqContinuousOn : J / (mvPolynomialSupport n k * Real.log q) ≤ logMvPolynomial n k q J := Nat.le_ceil _
    have hLogEqCeilLtAddOne_2 : (logMvPolynomial n k q J : ℝ) < J / (mvPolynomialSupport n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have realInProof_51 : (mvPolynomialSupport n k : ℝ) * τ (u j) ≤ zilberPinkHeightsIdentity n k τ (u j) := Nat.le_ceil _
    have hdivImpl : J / (mvPolynomialSupport n k * Real.log q) * Real.log q = J / mvPolynomialSupport n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (zilberPinkHeightsIdentity n k τ (u j) : ℝ) * subgroupInProof_14 n k * (mvPolynomialSupport_2 k * J) =
          zilberPinkHeightsIdentity n k τ (u j) * (J / mvPolynomialSupport n k + mvPolynomialSupport_3 k * J) := by
        unfold subgroupInProof_14; field_simp
      have hb : (logMvPolynomial n k q J : ℝ) * Real.log q ≤ J / mvPolynomialSupport n k + mvPolynomialSupport_3 k * J := by
        have := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_2 hlq
        rw [add_mul, hdivImpl, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (logMvPolynomial n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [powEqLog_5 hH hq.one_lt.le]
      have hMulEqDivMulCancel : τ (u j) * J ≤ zilberPinkHeightsIdentity n k τ (u j) * (logMvPolynomial n k q J * Real.log q) := by
        have h3 : J / mvPolynomialSupport n k ≤ logMvPolynomial n k q J * Real.log q := by
          rw [← hdivImpl]; exact mul_le_mul_of_nonneg_right hCircleIntegrableEqContinuousOn hlq.le
        have h4 : τ (u j) * J = (mvPolynomialSupport n k * τ (u j)) * (J / mvPolynomialSupport n k) := by field_simp
        rw [h4]
        exact mul_le_mul realInProof_51 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (eeInProof q (z (u j)) : ℝ) * Real.log q - ((logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ (u j) : ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((eeInProof q (z (u j)) : ℝ) * Real.log q - ((logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ mvPolynomialSupport_2 k * J := by positivity

end Arithmetic.AllDegreesForm.WeightedHomogenization
