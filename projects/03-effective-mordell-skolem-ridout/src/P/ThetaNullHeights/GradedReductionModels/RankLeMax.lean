module
public import P.ThetaNullHeights.GradedReductionModels.Range

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat TensorProduct

private lemma powBoundInProof_907 {G : ℕ → ℕ} (hG : ValuationCondition G) {x k : ℕ} (hk : k ≤ x + 2) : (x + 2) ^ k ≤ G x :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 x)

private lemma addBound_475 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  le_trans (by nlinarith) (powBoundInProof_907 hG (x := x) (k := 2) (by omega))

private lemma powBoundInProof_1402 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 2 * x ^ 2 ≤ G x ∧ x ^ 3 ≤ G x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := powBoundInProof_907 hG (x := x) (k := 3) (by omega)
    exact ⟨le_trans (by nlinarith) h, le_trans (Nat.pow_le_pow_left (by omega) 3) h⟩

private lemma factorialLePowPowLePowLeftLe {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : x ! ≤ G x :=
  (Nat.factorial_le_pow x).trans <| (Nat.pow_le_pow_left (by omega) x).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans (hG.2 x)

theorem rankLeMax {G G' : ℕ → ℕ} (liftInProof_38 : Lift G G') {g s N supportLeLog rank monicConditionFactorial N₀ : ℕ} (hgs : g ≤ s)
    (hN : N ∣ (G s)!) (hUnivGtGood : supportLeLog ∣ (G s)!) (hrank : rank ≤ G s) (hform : monicConditionFactorial ≤ G s) (hN₀ : N₀ ∣ N) :
    (g + rank) * (monicConditionFactorial + 2 + (g - 1)) ≤ G' s ∧
      max (max (rangeInProof_13 G s N supportLeLog) (max N₀ N)) ((g + rank) * (monicConditionFactorial + 2 + (g - 1)) + s * s) ≤ G' s := by
  obtain ⟨hG, hPowEqLeTrans_5⟩ := liftInProof_38
  have hle : ∀ x, x ≤ G x := fun x => by have := addBound_475 hG x; omega
  have hitImpl : ∀ {m n : ℕ}, m ≤ n → G^[m] s ≤ G^[n] s := fun h =>
    Function.monotone_iterate_of_id_le (fun x => hle x) h s
  have h8Impl : G^[8] s ≤ G' s := (hitImpl (by norm_num)).trans (hPowEqLeTrans_5 s)
  have hvImpl : 2 * G s + 2 ≤ G^[2] s := addBound_475 hG (G s)
  have hs : s ≤ G s := hle s
  have hW : (g + rank) * (monicConditionFactorial + 2 + (g - 1)) ≤ G^[2] s * G^[2] s :=
    Nat.mul_le_mul (by omega) (by omega)
  have hss : s * s ≤ G^[2] s * G^[2] s := Nat.mul_le_mul (by omega) (by omega)
  have hWs : (g + rank) * (monicConditionFactorial + 2 + (g - 1)) + s * s ≤ G^[8] s := by
    have h3 : 2 * G^[2] s ^ 2 ≤ G^[3] s := (powBoundInProof_1402 hG (G^[2] s)).1
    calc _ ≤ G^[2] s * G^[2] s + G^[2] s * G^[2] s := Nat.add_le_add hW hss
      _ = 2 * G^[2] s ^ 2 := by ring
      _ ≤ G^[3] s := h3
      _ ≤ G^[8] s := hitImpl (by norm_num)
  have hfac : 0 < (G s)! := Nat.factorial_pos _
  have hNle : N ≤ (G s)! := Nat.le_of_dvd hfac hN
  have hLeOfDvdIdentity_4 : supportLeLog ≤ (G s)! := Nat.le_of_dvd hfac hUnivGtGood
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h; exact hfac.ne' (zero_dvd_iff.1 hN)
  have hLeOfDvdIdentity_2 : N₀ ≤ N := Nat.le_of_dvd hNpos hN₀
  have hfaImpl : (G s)! ≤ G^[7] s := (factorialLePowPowLePowLeftLe hG (G s)).trans (hitImpl (by norm_num : 2 ≤ 7))
  have hc : G (2 * G (G (2 * G s ^ 2))) ≤ G^[6] s := by
    have h1 : 2 * G s ^ 2 ≤ G^[2] s := (powBoundInProof_1402 hG (G s)).1
    have h2 : G (G (2 * G s ^ 2)) ≤ G^[4] s := hG.1 (hG.1 h1)
    have h5 : 2 * G^[4] s ≤ G^[5] s := le_trans (by omega) (addBound_475 hG (G^[4] s))
    exact hG.1 ((Nat.mul_le_mul_left 2 h2).trans h5)
  have hcf : (G (2 * G (G (2 * G s ^ 2))))! ≤ G^[7] s := (factorialLePowPowLePowLeftLe hG _).trans (hG.1 hc)
  have hred : rangeInProof_13 G s N supportLeLog ≤ G^[8] s := by
    have hy : G^[7] s ^ 3 ≤ G^[8] s := (powBoundInProof_1402 hG (G^[7] s)).2
    calc rangeInProof_13 G s N supportLeLog ≤ G^[7] s * G^[7] s * G^[7] s := by
          unfold rangeInProof_13
          exact Nat.mul_le_mul (Nat.mul_le_mul (hNle.trans hfaImpl) (hLeOfDvdIdentity_4.trans hfaImpl)) hcf
      _ = G^[7] s ^ 3 := by ring
      _ ≤ G^[8] s := hy
  have hPowIdentity_833 : (G s)! ≤ G^[8] s := hfaImpl.trans (hitImpl (by norm_num))
  refine ⟨(le_trans (Nat.le_add_right _ _) hWs).trans h8Impl, ?_⟩
  exact (max_le (max_le hred (max_le (hLeOfDvdIdentity_2.trans (hNle.trans hPowIdentity_833)) (hNle.trans hPowIdentity_833))) hWs).trans h8Impl

end Arithmetic.AbelianHeights.SizedThetaPresentations
