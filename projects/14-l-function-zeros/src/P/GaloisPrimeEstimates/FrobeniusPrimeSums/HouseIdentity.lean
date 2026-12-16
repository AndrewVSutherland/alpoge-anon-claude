module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.IdealIdentity
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ElimInrDep

@[expose] public section

namespace ZeroFreeHalfPlane.ValFrameCondition

open NumberField

variable {L : Type*} [Field L] [NumberField L]

theorem idealSpanMem {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (h : Ideal.span {π} = 𝔓 * 𝔪) :
    π ∈ 𝔓 := by
  have hle : Ideal.span {π} ≤ 𝔓 := h ▸ (Ideal.mul_le_left : 𝔓 * 𝔪 ≤ 𝔓)
  exact (Ideal.span_singleton_le_iff_mem 𝔓).mp hle

theorem powNotMem_3 {P m₀ : ℕ} (hP : P.Prime) (hm : 0 < m₀) (hMStrictBound_2 : m₀ < P)
    {𝔓 𝔪 : Ideal (𝓞 L)} {π : 𝓞 L} (hIdealMembership : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L))
    (h : Ideal.span {π} = 𝔓 * 𝔪) (hIdealDivisibility : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : π ∉ 𝔓 ^ 2 := by
  intro hπ
  have hNeInProof : 𝔓 ≠ ⊥ := pNeBot hP hIdealMembership
  have h1 : 𝔓 ^ 2 ∣ 𝔓 * 𝔪 := by
    rw [Ideal.dvd_iff_le, ← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hπ
  rw [pow_two, mul_dvd_mul_iff_left hNeInProof] at h1
  exact idealOverDefNotMem hP hIdealMembership hm hMStrictBound_2 (Ideal.le_of_dvd h1 (idealLeOfDvdMem hIdealDivisibility))

theorem hNotMem {P Q m₀ : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hm : 0 < m₀)
    (hMStrictBound_2 : m₀ < P) (hPQ : P ≠ Q) {𝔓 𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (hIdealMembership : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) (hIdealEqP : Ideal.absNorm 𝔓 = P)
    (isPrimeInProof_26 : 𝔔.IsPrime) (hIdealEqQ : Ideal.absNorm 𝔔 = Q) (h : Ideal.span {H} = 𝔔 * 𝔪)
    (hIdealDivisibility : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) : H ∉ 𝔓 := by
  intro hH
  have hp : 𝔓.IsPrime := hIdealMembership.1
  have hle : 𝔔 * 𝔪 ≤ 𝔓 := by
    rw [← h, Ideal.span_le, Set.singleton_subset_iff]
    exact hH
  rcases hp.mul_le.mp hle with h1 | h1
  · have hAevalGtElim : 𝔔 ≠ ⊥ := by
      rintro rfl
      rw [Ideal.absNorm_bot] at hIdealEqQ
      exact hQ.ne_zero hIdealEqQ.symm
    have heq : 𝔔 = 𝔓 := (isPrimeInProof_26.isMaximal hAevalGtElim).eq_of_le hp.ne_top h1
    rw [heq, hIdealEqP] at hIdealEqQ
    exact hPQ hIdealEqQ
  · exact idealOverDefNotMem hP hIdealMembership hm hMStrictBound_2 (h1 (idealLeOfDvdMem hIdealDivisibility))

theorem hDvdMul {m₀ : ℕ} {𝔔 𝔪 : Ideal (𝓞 L)} {H : 𝓞 L}
    (h : Ideal.span {H} = 𝔔 * 𝔪) (hIdealDivisibility : 𝔪 ∣ Ideal.span {(m₀ : 𝓞 L)}) :
    ∀ x ∈ 𝔔, H ∣ (m₀ : 𝓞 L) * x := by
  intro x hx
  rw [← Ideal.mem_span_singleton, h, mul_comm 𝔔 𝔪]
  exact Ideal.mul_mem_mul (idealLeOfDvdMem hIdealDivisibility) hx

theorem houseIdentity_9 {m₀ : ℕ} (hm : 0 < m₀) {π H : 𝓞 L} {t : ℝ}
    (hq : Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) π =
      Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) H)
    (hh : house ((π - H : 𝓞 L) : L) ≤ m₀ * t) :
    ∃ w : 𝓞 L, π = H + m₀ * w ∧ house (w : L) ≤ t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, by rw [← hw]; ring, ?_⟩
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left hm').mp ((house_nonneg _).trans hh)
  rw [ZeroFreeHalfPlane.houseIffNorm ht]
  intro φ
  have h2 := (ZeroFreeHalfPlane.houseIffNorm (by positivity)).mp hh φ
  rw [hw] at h2
  push_cast at h2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 hm'

end ZeroFreeHalfPlane.ValFrameCondition
