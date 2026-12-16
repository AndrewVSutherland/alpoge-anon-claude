module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.PowMulHTTheory

theorem xLePow_18 {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {infinitePlaceInProof a m ℓ β T η K z lq d ce algebraMapInProof DA basisDerivation_2 lamIdentity X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (hMem_24 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ infinitePlaceInProof) (ha : 0 < a) (hβ : 0 < β) (hABound_5 : β ≤ a)
    (hMulLeT : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinitePlaceInProof + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (hsh : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (hMulLeOne_4 : η * m ≤ 1) (hK : 0 ≤ K) (expInProof_150 : K * η ≤ 2 * ℓ) (hz0Impl : 0 ≤ z) (hzmImpl : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (hLqNonneg : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (hAlgebraMapNonneg : 0 ≤ algebraMapInProof) (hAlgebraMapLeT : algebraMapInProof ≤ ℓ)
    (hLamIdentityNonneg : 0 ≤ lamIdentity) (hGLeLamIdentity : lamIdentity ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : DA ≤ ∑ α, r α * a * (lamIdentity + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (hbal : basisDerivation_2 ≤ k * a * ℓ ^ c)
    (hkeyImpl : (∑ α, r α) * infinitePlaceInProof * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      DA + basisDerivation_2 - (1 - η) * lamIdentity * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lamIdentity + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := by
  have hm : 2 ≤ m := hℓ.trans hMem_24
  have hm0 : 0 < m := by linarith only [hm]
  have hm' : m ≠ 0 := hm0.ne'
  have hT0Impl : 0 < T := by linarith only [hm, hMulLeT]
  have hT' : T ≠ 0 := hT0Impl.ne'
  have hValueNonneg_25 : 0 < ℓ := by linarith only [hℓ]
  have hSqrt_13 : 0 ≤ ℓ := hValueNonneg_25.le
  have hLogEqLeTrans : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have hLogLePow_12 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hw : ∀ Q : Nat.Primes, 0 ≤ sh Q * Real.log ((Q : ℕ) : ℝ) := fun Q =>
    mul_nonneg (hsh Q).1 (hLogLePow_12 Q)
  have hpowImpl : ℓ ^ (2 * c + 8) = (ℓ ^ c) ^ 2 * ℓ ^ 8 := by rw [pow_add, pow_mul']
  rw [hpowImpl]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ hLogEqLeTrans (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hu1 : 1 ≤ u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have hSqrtEqSqSqrt : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hHiNonneg : 0 ≤ ∑ α, hi α := Finset.sum_nonneg fun α _ => (hhi α).1
  have hLeTransIdentity_25 : ∑ α, hi α ≤ k * (c * a / m) := by
    calc ∑ α, hi α ≤ ∑ _α : Fin k, (c * a / m : ℝ) := Finset.sum_le_sum fun α _ => (hhi α).2
      _ = k * (c * a / m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLamIdentityIdentity_3 : ∑ α, r α * a * (lamIdentity + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) =
      a * lamIdentity * ∑ α, r α + a * (lq / d) * ∑ α, r α * n α + a * (lq / d) * ∑ α, r α +
        a * (2 * ce + 3) * ℓ * ∑ α, r α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hSumIdentity_80 : ∑ α, (r α * a - hi α) = (∑ α, r α) * a - ∑ α, hi α := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  set SubmoduleSystemMatrixCondition := ∑ α, r α with hMatrixZModEqZMod
  set sqrtInProof_45 := ∑ α, r α * n α with sqrtInProof_35
  set sqrtInProof_72 := ∑ α, hi α with sqrtInProof_46
  set Sf := ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q with logInProof_201
  have hSqrtEqSqrtNonneg_4 : 0 < SubmoduleSystemMatrixCondition := by linarith only [hsr, hkInProof]
  have hValueNonneg_22 : 0 < infinitePlaceInProof := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  have hA0Impl : 0 < SubmoduleSystemMatrixCondition * infinitePlaceInProof * a := mul_pos (mul_pos hSqrtEqSqrtNonneg_4 hValueNonneg_22) ha
  have hka : (k : ℝ) * a * m ≤ 2 * u * (SubmoduleSystemMatrixCondition * infinitePlaceInProof * a) := by
    have h1 : m ≤ u * infinitePlaceInProof := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 hkInProof.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * SubmoduleSystemMatrixCondition)
      (mul_pos hu0 hValueNonneg_22).le
    have e3Impl : (k : ℝ) * m ≤ 2 * SubmoduleSystemMatrixCondition * (u * infinitePlaceInProof) := by linarith only [e1, e2]
    have e4 := mul_le_mul_of_nonneg_right e3Impl ha.le
    linarith only [e4]
  have hα : ∀ α (Q : Nat.Primes), 4 * n α * E α / ((Q : ℕ) : ℝ) + β / T * Real.log (r α * a / β) +
      4 * η * s α Q * (K * η) ≤ a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) + 2 * a / T := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hn0Impl, hn1⟩ := hn α
    obtain ⟨hE0, hE1⟩ := hE α
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hr1, hr2Impl⟩ := hr α
    have t1 : 4 * n α * E α ≤ 8 * c * a := by
      have h := mul_le_mul hn1 hE1 hE0 (by linarith only [hm0])
      have e : 2 * m * (c * a / m) = 2 * c * a := by field_simp
      linarith only [h, e]
    have hBLeMax : 4 * n α * E α / ((Q : ℕ) : ℝ) ≤ 8 * c * a / ((Q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right t1 hq.le
    have t2 : β / T * Real.log (r α * a / β) ≤ 2 * a / T := by
      have hr0 : 0 < r α := by linarith only [hr1]
      have hx : 0 < r α * a / β := div_pos (mul_pos hr0 ha) hβ
      have hl : Real.log (r α * a / β) ≤ r α * a / β := by
        have := Real.log_le_sub_one_of_pos hx; linarith only [this]
      have h := mul_le_mul_of_nonneg_left hl (div_nonneg hβ.le hT0Impl.le)
      have e : β / T * (r α * a / β) = r α * a / T := by field_simp
      have e2 : r α * a / T ≤ 2 * a / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr2Impl ha.le) hT0Impl.le
      linarith only [h, e, e2]
    have t3Impl : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have hSubIdentity_5 : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg hSubIdentity_5 (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 hSubIdentity_5) expInProof_150 (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos hValueNonneg_25 ha; linarith only [this]) hq.le) hMulLeOne_4
      linarith only [h1, e, h2]
    have e3Impl : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [hBLeMax, t2, t3Impl, e3Impl]
  have gInProof_3 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (hw Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have hMulEqMulPos_5 : 0 ≤ (k : ℝ) * a := (mul_pos hkInProof ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg hMulEqMulPos_5 (by linarith only [hc0, hValueNonneg_25, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [hMulEqMulPos_5]) hT0Impl.le))
      _ = _ := by field_simp <;> ring
  have hsq : Real.sqrt z ≤ m * ℓ ^ 2 := by
    have h4 : 4 ≤ m * ℓ := by nlinarith only [hm, hℓ]
    have e : 0 ≤ m * ℓ ^ 3 * (m * ℓ - 1) :=
      mul_nonneg (mul_nonneg hm0.le (pow_nonneg hSqrt_13 3)) (by linarith only [h4])
    have h : z ≤ (m * ℓ ^ 2) ^ 2 := by nlinarith only [hzmImpl, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ ^ 2 := Real.sqrt_sq (mul_pos hm0 (pow_pos hValueNonneg_25 2)).le
  have hcl2 : algebraMapInProof ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hAlgebraMapNonneg hAlgebraMapLeT 2
  have hB0 : 0 ≤ 2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ := by
    have h1 := mul_nonneg (mul_nonneg hc0 hce) hSqrt_13
    have h2 := pow_nonneg hSqrt_13 4
    linarith only [h1, h2]
  have hβ' : ∀ α (Q : Nat.Primes), 3 * β / T +
      10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
      ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤
      3 * β / T + a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hSqrt_41, hSqrt_38⟩ := hhi α
    have hY0Impl : 0 ≤ (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg m))
        (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
    have t1 : 10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by
      have h1 : 10 ^ 4 * algebraMapInProof ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z ≤
          10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hcl2]) hY0Impl) hsq (Real.sqrt_nonneg z)
          (mul_nonneg (by positivity) hY0Impl)
      have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) =
          2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by field_simp <;> ring
      calc _ = 10 ^ 4 * algebraMapInProof ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z := by ring
        _ ≤ _ := h1
        _ = _ := e
    have t2 : 3 * η * s α Q ≤ 6 * a / ((Q : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs1 (by linarith only [hη] : (0 : ℝ) ≤ 3 * η)
      have e : 3 * η * (2 * m * a / ((Q : ℕ) : ℝ)) = 6 * a / ((Q : ℕ) : ℝ) * (η * m) := by ring
      have h2 : 6 * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 6 * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) hMulLeOne_4
      linarith only [h, e, h2]
    have t3Impl : ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤ 2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h0 : 0 ≤ ce * (2 * m) * ℓ := mul_nonneg (mul_nonneg hce (by linarith only [hm0])) hSqrt_13
      have h := mul_le_mul_of_nonneg_left hSqrt_38 h0
      have e : ce * (2 * m) * ℓ * (c * a / m) = 2 * c * ce * ℓ * a := by field_simp <;> ring
      exact div_le_div_of_nonneg_right (by linarith only [h, e]) hq.le
    have e3Impl : a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) =
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) + 6 * a / ((Q : ℕ) : ℝ) +
          2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by ring
    linarith only [t1, t2, t3Impl, e3Impl]
  have realInProof_64 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
      6 * k * β + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
        3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hβ' α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left hsum (hw Q)) (le_of_eq ?_)
      ring
    calc _ ≤ ∑ Q ∈ Ps, (3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = 3 * k * β / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * k * β / T * (2 * T) + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0
            (div_nonneg (by have := mul_pos hkInProof hβ; linarith only [this]) hT0Impl.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_pos hkInProof ha).le hB0))
      _ = _ := by field_simp <;> ring
  have hRootInProof_9 : (k : ℝ) * (10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lamIdentity + 2 * a + 10 * β) ≤
      k * a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by
    have hZ0 : 0 ≤ (m ^ 2)⁻¹ * (2 * a) := mul_nonneg (inv_nonneg.2 (sq_nonneg m)) (by linarith only [ha])
    have h1 : 10 ^ 4 * algebraMapInProof ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z ≤
        10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hcl2]) hZ0) hsq (Real.sqrt_nonneg z)
        (mul_nonneg (by positivity) hZ0)
    have h2 := mul_le_mul h1 hGLeLamIdentity hLamIdentityNonneg
      (mul_nonneg (mul_nonneg (by positivity) hZ0) (mul_nonneg hm0.le (sq_nonneg ℓ)))
    have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) * (m * ℓ ^ 2) = 2 * 10 ^ 4 * a * ℓ ^ 6 := by
      field_simp <;> ring
    have e2 : 10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lamIdentity =
        10 ^ 4 * algebraMapInProof ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z * lamIdentity := by ring
    have h3 : 10 ^ 4 * algebraMapInProof ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lamIdentity + 2 * a + 10 * β ≤
        a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by linarith only [h2, e, e2, hABound_5]
    have := mul_le_mul_of_nonneg_left h3 hkInProof.le
    linarith only [this]
  have hSupportHouseLeDegree : DA + basisDerivation_2 - (1 - η) * lamIdentity * ∑ α, (r α * a - hi α) ≤
      4 * (SubmoduleSystemMatrixCondition * infinitePlaceInProof * a) * (lq / d) +
        k * a * (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := by
    rw [hSumIdentity_80]
    have hLamEqLeMaxOfLeRight : η * lamIdentity ≤ ℓ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hGLeLamIdentity hη
      have h2 := mul_le_mul_of_nonneg_right hMulLeOne_4 (sq_nonneg ℓ)
      linarith only [h, h2]
    have hMulEqBy_262 : a * SubmoduleSystemMatrixCondition ≤ 2 * k * a := by
      have := mul_le_mul_of_nonneg_left hSqrtEqSqSqrt ha.le; linarith only [this]
    have i1Impl : η * lamIdentity * (a * SubmoduleSystemMatrixCondition) ≤ ℓ ^ 2 * (2 * k * a) :=
      mul_le_mul hLamEqLeMaxOfLeRight hMulEqBy_262 (mul_nonneg ha.le hSqrtEqSqrtNonneg_4.le) (sq_nonneg ℓ)
    have i2Impl : (1 - η) * lamIdentity * sqrtInProof_72 ≤ k * c * a * ℓ ^ 2 := by
      have h := mul_le_mul hGLeLamIdentity hLeTransIdentity_25 hHiNonneg (mul_nonneg hm0.le (sq_nonneg ℓ))
      have e : m * ℓ ^ 2 * (k * (c * a / m)) = k * c * a * ℓ ^ 2 := by field_simp <;> ring
      have h3 : 0 ≤ η * (lamIdentity * sqrtInProof_72) := mul_nonneg hη (mul_nonneg hLamIdentityNonneg hHiNonneg)
      linarith only [h, e, h3]
    have hqd0 : 0 ≤ lq / d := div_nonneg hLqNonneg (by linarith only [hd])
    have hNatDegreeStrictBound : lq / d ≤ 2 * ℓ := (div_le_self hLqNonneg hd).trans hlq
    have i3Impl : a * (lq / d) * sqrtInProof_45 + a * (lq / d) * SubmoduleSystemMatrixCondition ≤
        4 * (SubmoduleSystemMatrixCondition * infinitePlaceInProof * a) * (lq / d) + 2 * ℓ * (k * a * (u + 2)) := by
      have h0 : 0 ≤ a * (lq / d) := mul_nonneg ha.le hqd0
      have hs' : sqrtInProof_45 + SubmoduleSystemMatrixCondition ≤ 4 * SubmoduleSystemMatrixCondition * infinitePlaceInProof + k * u + 2 * k := by linarith only [hnr, hSqrtEqSqSqrt]
      have h := mul_le_mul_of_nonneg_left hs' h0
      have h2 : lq / d * (k * a * (u + 2)) ≤ 2 * ℓ * (k * a * (u + 2)) :=
        mul_le_mul_of_nonneg_right hNatDegreeStrictBound (mul_nonneg (mul_pos hkInProof ha).le (by linarith only [hu0]))
      linarith only [h, h2]
    have i4Impl : a * (2 * ce + 3) * ℓ * SubmoduleSystemMatrixCondition ≤ a * (2 * ce + 3) * ℓ * (2 * k) :=
      mul_le_mul_of_nonneg_left hSqrtEqSqSqrt (mul_nonneg (mul_nonneg ha.le (by linarith only [hce])) hSqrt_13)
    linarith only [hDA, hLamIdentityIdentity_3, hbal, i1Impl, i2Impl, i3Impl, i4Impl]
  have hcomapImpl : 1 ≤ (c : ℝ) + ce + 1 := by linarith only [hc0, hce]
  obtain ⟨C2Impl, submoduleMatrix_8⟩ : ∃ C2Impl : ℝ, C2Impl = ((c : ℝ) + ce + 1) ^ 2 := ⟨_, rfl⟩
  rw [← submoduleMatrix_8]
  have hIntegrableGtMul : (c : ℝ) + ce + 1 ≤ C2Impl := by rw [submoduleMatrix_8]; nlinarith only [hcomapImpl]
  have hSqrt_30 : (c : ℝ) ≤ C2Impl := by linarith only [hIntegrableGtMul, hce]
  have hSqrt_14 : ce ≤ C2Impl := by linarith only [hIntegrableGtMul, hc0]
  have hSqrt_12 : (1 : ℝ) ≤ C2Impl := by linarith only [hIntegrableGtMul, hc0, hce]
  have hMulEqBy_228 : (c : ℝ) * ce ≤ C2Impl := by
    rw [submoduleMatrix_8, sq]
    exact mul_le_mul (by linarith only [hce]) (by linarith only [hc0]) hce (by linarith only [hcomapImpl])
  have p1 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ hLogEqLeTrans (by norm_num)
  have p2 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ hLogEqLeTrans (by norm_num)
  have primrecGtPair : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ hLogEqLeTrans (by norm_num)
  have primrecGt : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ hLogEqLeTrans (by norm_num)
  have p0 : 1 ≤ ℓ ^ 6 := one_le_pow₀ hLogEqLeTrans
  have key : ∀ x y w : ℝ, 0 ≤ x → x ≤ C2Impl → 0 ≤ y → y ≤ u → 0 ≤ w → w ≤ ℓ ^ 6 →
      0 ≤ x * y * w ∧ x * y * w ≤ C2Impl * u * ℓ ^ 6 := fun x y w hx hX hy hY hw' hW =>
    ⟨mul_nonneg (mul_nonneg hx hy) hw',
      mul_le_mul (mul_le_mul hX hY hy (by linarith only [hSqrt_12])) hW hw'
        (mul_nonneg (by linarith only [hSqrt_12]) hu0.le)⟩
  have l2Impl := pow_nonneg hSqrt_13 2
  obtain ⟨coreInProof_42, coreInProof_46⟩ := key 1 1 1 zero_le_one hSqrt_12 zero_le_one hu1 zero_le_one p0
  obtain ⟨hKeyZeroLeOne_10, hKeyZeroLeOne_2⟩ := key c 1 1 hc0 hSqrt_30 zero_le_one hu1 zero_le_one p0
  obtain ⟨hKeyZeroLeOne_18, hKeyZeroLeOne_8⟩ := key ce 1 ℓ hce hSqrt_14 zero_le_one hu1 hSqrt_13 p1
  obtain ⟨hKeyZeroLeOne_5, hKeyZeroLeOne_6⟩ := key c 1 ℓ hc0 hSqrt_30 zero_le_one hu1 hSqrt_13 p1
  obtain ⟨hKeyZeroLeOne_17, hKeyZeroLeOne_4⟩ := key 1 1 ℓ zero_le_one hSqrt_12 zero_le_one hu1 hSqrt_13 p1
  obtain ⟨hKeyZeroLeOne_7, hKeyZeroLeOne_22⟩ := key 1 1 (ℓ ^ 2) zero_le_one hSqrt_12 zero_le_one hu1 l2Impl p2
  obtain ⟨hKeyZeroLeOne_14, hKeyZeroLeOne_9⟩ := key 1 u ℓ zero_le_one hSqrt_12 hu0.le le_rfl hSqrt_13 p1
  obtain ⟨hKeyZeroLeOne_16, hKeyZeroLeOne_12⟩ := key 1 u 1 zero_le_one hSqrt_12 hu0.le le_rfl zero_le_one p0
  obtain ⟨hKeyZeroLeOne_13, hKeyZeroLeOne_15⟩ := key 1 1 (ℓ ^ 4) zero_le_one hSqrt_12 zero_le_one hu1 (pow_nonneg hSqrt_13 4) primrecGtPair
  obtain ⟨hKeyZeroLeOne_11, hKeyZeroLeOne⟩ := key 1 1 (ℓ ^ 5) zero_le_one hSqrt_12 zero_le_one hu1 (pow_nonneg hSqrt_13 5) primrecGt
  obtain ⟨hKeyZeroLeOne_20, hKeyZeroLeOne_21⟩ := key 1 1 (ℓ ^ 6) zero_le_one hSqrt_12 zero_le_one hu1 (pow_nonneg hSqrt_13 6) le_rfl
  obtain ⟨hKeyMulNonneg, hKeyMulNonneg_2⟩ := key (c * ce) 1 (ℓ ^ 2) (mul_nonneg hc0 hce) hMulEqBy_228 zero_le_one hu1 l2Impl p2
  obtain ⟨hKeyMulNonneg_4, hKeyMulNonneg_3⟩ := key (c * ce) 1 ℓ (mul_nonneg hc0 hce) hMulEqBy_228 zero_le_one hu1 hSqrt_13 p1
  obtain ⟨hKeyZeroLeOne_19, hKeyZeroLeOne_3⟩ := key c 1 (ℓ ^ 2) hc0 hSqrt_30 zero_le_one hu1 l2Impl p2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      (6 + (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2)) + (2 * 10 ^ 4 * ℓ ^ 6 + 12) +
      (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    linarith only [coreInProof_42, hKeyZeroLeOne_10, hKeyZeroLeOne_18, hKeyZeroLeOne_5, hKeyZeroLeOne_17, hKeyZeroLeOne_7, hKeyZeroLeOne_14, hKeyZeroLeOne_16, hKeyZeroLeOne_13, hKeyZeroLeOne_11, hKeyZeroLeOne_20, hKeyMulNonneg, hKeyMulNonneg_4, hKeyZeroLeOne_19]
  have hPW : P ≤ 2 * 10 ^ 5 * (C2Impl * u * ℓ ^ 6) := by
    rw [hP]
    linarith only [coreInProof_42, hKeyZeroLeOne_10, hKeyZeroLeOne_18, hKeyZeroLeOne_5, hKeyZeroLeOne_17, hKeyZeroLeOne_7, hKeyZeroLeOne_14, hKeyZeroLeOne_16, hKeyZeroLeOne_13, hKeyZeroLeOne_11, hKeyZeroLeOne_20, hKeyMulNonneg, hKeyMulNonneg_4, hKeyZeroLeOne_19,
      coreInProof_46, hKeyZeroLeOne_2, hKeyZeroLeOne_8, hKeyZeroLeOne_6, hKeyZeroLeOne_4, hKeyZeroLeOne_22, hKeyZeroLeOne_9, hKeyZeroLeOne_12, hKeyZeroLeOne_15, hKeyZeroLeOne, hKeyZeroLeOne_21, hKeyMulNonneg_2, hKeyMulNonneg_3, hKeyZeroLeOne_3]
  have hSfLeMul : SubmoduleSystemMatrixCondition * infinitePlaceInProof * a * Sf ≤ 4 * (SubmoduleSystemMatrixCondition * infinitePlaceInProof * a) * (lq / d) + k * a * P := by
    have hkbImpl : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left hABound_5 hkInProof.le
    rw [hP]
    linarith only [hkeyImpl, gInProof_3, realInProof_64, hRootInProof_9, hSupportHouseLeDegree, hkbImpl]
  have hAddEqBy_174 : Sf ≤ 4 * (lq / d) + 2 * u * P / m := by
    have h1 : (k : ℝ) * a * P ≤ SubmoduleSystemMatrixCondition * infinitePlaceInProof * a * (2 * u * P / m) := by
      rw [show SubmoduleSystemMatrixCondition * infinitePlaceInProof * a * (2 * u * P / m) = 2 * u * (SubmoduleSystemMatrixCondition * infinitePlaceInProof * a) * P / m by ring, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right hka hP0
      linarith only [this]
    have h2 : SubmoduleSystemMatrixCondition * infinitePlaceInProof * a * Sf ≤ SubmoduleSystemMatrixCondition * infinitePlaceInProof * a * (4 * (lq / d) + 2 * u * P / m) := by
      linarith only [hSfLeMul, h1]
    exact le_of_mul_le_mul_left h2 hA0Impl
  have hnum : 2 * u * P + 200 * c * ℓ ≤ 10 ^ 7 * C2Impl * (u ^ 2 * ℓ ^ 8) := by
    have hPolynomialGtAlgebraMap : 0 ≤ C2Impl * u * ℓ ^ 6 := mul_nonneg (mul_nonneg (by linarith only [hSqrt_12]) hu0.le) (pow_nonneg hSqrt_13 6)
    have hIsUnitEqBy : C2Impl * u * ℓ ^ 6 ≤ C2Impl * u * ℓ ^ 6 * u := le_mul_of_one_le_right hPolynomialGtAlgebraMap hu1
    have hPowEqPowLePowLeft_4 : C2Impl * u * ℓ ^ 6 * u ≤ C2Impl * u * ℓ ^ 6 * u * ℓ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg hPolynomialGtAlgebraMap hu0.le) (one_le_pow₀ hLogEqLeTrans)
    have hupImpl : 2 * u * P ≤ 2 * u * (2 * 10 ^ 5 * (C2Impl * u * ℓ ^ 6)) :=
      mul_le_mul_of_nonneg_left hPW (by linarith only [hu0])
    linarith only [hupImpl, hIsUnitEqBy, hPowEqPowLePowLeft_4, hKeyZeroLeOne_6, hPolynomialGtAlgebraMap]
  have e1 : 4 * lq / d = 4 * (lq / d) := by ring
  have e2 : 2 * u * P / m + 200 * c * ℓ / m = (2 * u * P + 200 * c * ℓ) / m := by ring
  have h3 : (2 * u * P + 200 * c * ℓ) / m ≤ 10 ^ 7 * C2Impl * (u ^ 2 * ℓ ^ 8) / m :=
    div_le_div_of_nonneg_right hnum hm0.le
  linarith only [hX, hY, hAddEqBy_174, e1, e2, h3]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.PowMulHTTheory
