module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PrimeDiscrEqCard
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.IdealDistinct

@[expose] public section

namespace ZeroFreeHalfPlane

open NumberField

variable {L : Type*} [Field L] [NumberField L]

omit [NumberField L] in
theorem idealLeOfDvdMem {𝔪 : Ideal (𝓞 L)} {m : ℕ}
    (h : 𝔪 ∣ Ideal.span {(m : 𝓞 L)}) : (m : 𝓞 L) ∈ 𝔪 :=
  Ideal.le_of_dvd h (Ideal.subset_span rfl)

theorem idealOverDefNotMem {Q m : ℕ} (hQ : Q.Prime) {𝔓 : Ideal (𝓞 L)}
    (hIdealMembership : 𝔓 ∈ (Ideal.span {(Q : ℤ)}).primesOver (𝓞 L)) (hm : 0 < m) (hMLeIntermediateField : m < Q) :
    (m : 𝓞 L) ∉ 𝔓 := by
  intro hmem
  have := hIdealMembership.2
  have h := Ideal.over_def 𝔓 (Ideal.span {(Q : ℤ)})
  have hu : (m : ℤ) ∈ 𝔓.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]
    exact hmem
  rw [← h, Ideal.mem_span_singleton] at hu
  have := Int.le_of_dvd (by exact_mod_cast hm) hu
  omega

variable (L) in
theorem idealIdentity_57 [IsGalois ℚ L] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ identityFrobeniusPrimes L, ∃ (𝔓 𝔪 : Ideal (𝓞 L)) (π : 𝓞 L),
      𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ Ideal.absNorm 𝔓 = P ∧
      Ideal.span {π} = 𝔓 * 𝔪 ∧ Ideal.absNorm 𝔪 ≤ ⌊C⌋₊ ∧
      𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} ∧
      ∀ σ : L →+* ℂ, c * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
        ‖σ (π : L)‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, C, hc, hC, h⟩ := ZeroFreeHalfPlane.Field.idealDistinct_2 L
  refine ⟨c, C, hc, hC, fun P hP => ?_⟩
  have hPp : P.Prime := hP.1
  have := spanIsMaximal hPp
  obtain ⟨𝔓, hIdealMembership⟩ : ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have hn := (idealEqDiscr hP hIdealMembership).1
  obtain ⟨π, -, -, hσ, 𝔪, hspanImpl, hnorm, hdvd⟩ := h 𝔓 (pNeBot hPp hIdealMembership)
  refine ⟨𝔓, 𝔪, π, hIdealMembership, hn, hspanImpl, Nat.le_floor hnorm, hdvd, fun σ => ?_⟩
  rw [← hn]
  exact hσ σ

end ZeroFreeHalfPlane
