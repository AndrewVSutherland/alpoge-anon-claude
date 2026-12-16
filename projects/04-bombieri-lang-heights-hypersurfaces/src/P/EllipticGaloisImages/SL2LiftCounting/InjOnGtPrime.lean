module
public import P.EllipticGaloisImages.SL2LiftCounting.Count

@[expose] public section

namespace ValLtZModTheory

theorem pBound_2 (p : ℕ) (c₀ : ZMod p) (l : ℕ) : p ≤ polynomialMvPolynomial_7 p c₀ l :=
  Nat.le_add_right _ _

theorem mulStrictBound_5 {p : ℕ} [NeZero p] (c₀ : ZMod p) (l : ℕ) : polynomialMvPolynomial_7 p c₀ l < 2 * p := by
  have := ZMod.val_lt (c₀ * (l : ZMod p)⁻¹)
  unfold polynomialMvPolynomial_7
  omega

theorem zModIdentity_178 {p : ℕ} [Fact p.Prime] (c₀ : ZMod p) {l : ℕ} (hl : (l : ZMod p) ≠ 0) :
    ((polynomialMvPolynomial_7 p c₀ l * l : ℕ) : ZMod p) = c₀ := by
  have hcop : l.Coprime p := by
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_))
    rwa [← ZMod.natCast_eq_zero_iff]
  unfold polynomialMvPolynomial_7
  push_cast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (l : ZMod p),
    ZMod.coe_mul_inv_eq_one l hcop, mul_one]

theorem coprimeInProof_6 {p : ℕ} (hp : p.Prime) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) {l : ℕ}
    (hl : l.Prime) (hplImpl : p < l) : p.Coprime (polynomialMvPolynomial_7 p c₀ l * l) := by
  have := Fact.mk hp
  have hAlgebraMapNeZero : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hplImpl.ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, zModIdentity_178 c₀ hAlgebraMapNeZero]
  exact hc₀

theorem injOnGtPrime {p : ℕ} [NeZero p] (c₀ : ZMod p) :
    Set.InjOn (fun l => polynomialMvPolynomial_7 p c₀ l * l) {l | l.Prime ∧ 2 * p ≤ l} := by
  intro l hl l' hl' h
  simp only at h
  have hdvd : l ∣ polynomialMvPolynomial_7 p c₀ l' * l' := h ▸ dvd_mul_left l _
  rcases hl.1.dvd_mul.1 hdvd with hc | hc
  · have hpos : 0 < polynomialMvPolynomial_7 p c₀ l' :=
      lt_of_lt_of_le (NeZero.pos p) (pBound_2 p c₀ l')
    have := Nat.le_of_dvd hpos hc
    have := mulStrictBound_5 c₀ l'
    have := hl.2
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hl.1 hl'.1).1 hc

end ValLtZModTheory
