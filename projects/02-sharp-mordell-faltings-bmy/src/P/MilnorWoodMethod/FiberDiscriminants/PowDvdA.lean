import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

namespace Arithmetic.MilnorWood.FormsL2Norm

theorem powDvdA_5 {R : Type*} [CommRing R] [IsDedekindDomain R] {t a : R} {m : ℕ} (ht : t ≠ 0)
    (h : ∀ s y, s * t ^ m = y * a → s ∈ (Ideal.span {t}).radical) : t ^ m ∣ a := by
  set I : Ideal R := Ideal.span {a} ⊔ Ideal.span {t ^ m} with hI
  obtain ⟨J, hJImpl⟩ : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 le_sup_left
  obtain ⟨K, hK⟩ : I ∣ Ideal.span {t ^ m} := Ideal.dvd_iff_le.2 le_sup_right
  have hI₀ : I ≠ 0 := fun e => pow_ne_zero m ht (Ideal.span_singleton_eq_bot.1 (by rw [hK, e, zero_mul]; rfl))
  have hJK : J ⊔ K = ⊤ := mul_left_cancel₀ hI₀ (by rw [Ideal.mul_sup, ← hJImpl, ← hK, Ideal.mul_top])
  obtain ⟨j, hj, l, hl, hjl⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hJK)
  obtain ⟨y, hy⟩ : a ∣ t ^ m * j := Ideal.mem_span_singleton.1
    (hJImpl ▸ Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hj)
  have hl' : t ^ m ∣ a * l := Ideal.mem_span_singleton.1
    (hK ▸ Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) hl)
  obtain ⟨n, hn⟩ := h j y (by rw [mul_comm, hy, mul_comm])
  have hc : IsCoprime j l := ⟨1, 1, by rw [one_mul, one_mul, hjl]⟩
  exact ((hc.pow_left (m := n)).of_isCoprime_of_dvd_left (Ideal.mem_span_singleton.1 hn)).pow_left.dvd_of_dvd_mul_right hl'

end Arithmetic.MilnorWood.FormsL2Norm
