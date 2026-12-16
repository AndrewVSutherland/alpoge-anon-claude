module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds WeierstrassCurve

private theorem zMOD_2 {n A B A' B' : ℤ} (hA : A ≡ A' [ZMOD n])
    (hB : B ≡ B' [ZMOD n]) : negCubicDiscr A B ≡ negCubicDiscr A' B' [ZMOD n] :=
  ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private theorem padicValIntDistinct_2 {p : ℕ} [Fact p.Prime] {a b : ℤ} {M : ℕ} (ha : a ≠ 0)
    (h : a ≡ b [ZMOD (p : ℤ) ^ M]) (hM : padicValInt p a < M) :
    b ≠ 0 ∧ padicValInt p b = padicValInt p a := by
  set k := padicValInt p a
  have hdiff : (p : ℤ) ^ (k + 1) ∣ b - a := (pow_dvd_pow _ hM).trans h.dvd
  have ha' : ¬ (p : ℤ) ^ (k + 1) ∣ a := fun hka => by
    rcases (padicValInt_dvd_iff _ _).1 hka with h0 | hle
    exacts [ha h0, by omega]
  have hb : (p : ℤ) ^ k ∣ b := by
    rw [show b = a + (b - a) by ring]
    exact (padicValInt_dvd a).add ((pow_dvd_pow _ k.le_succ).trans hdiff)
  have hb' : ¬ (p : ℤ) ^ (k + 1) ∣ b := fun hkbImpl => ha' <| by
    rw [show a = b - (b - a) by ring]
    exact hkbImpl.sub hdiff
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  rw [padicValInt_dvd_iff] at hb hb'
  exact ⟨hb0Impl, by omega⟩

private theorem valuationIdentity_40 {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
  exact_mod_cast h

private theorem nLeValuation_2 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

private theorem padicValIntBound_7 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {D : ℤ}
    (hD : D ≠ 0) : padicValInt p (16 * D) ≤ padicValInt p D + 4 := by
  rw [padicValInt.mul (by norm_num) hD]
  have h : ¬ (p : ℤ) ^ 5 ∣ 16 := by
    rcases hp with rfl | rfl <;> norm_num
  rw [padicValInt_dvd_iff] at h
  omega

private theorem powDivisibility_102 {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {c : ℤ_[p]} (h : 48 * (p : ℤ_[p]) ^ 4 ∣ c) :
    (p : ℤ_[p]) ^ 7 ∣ c ∨ (p ≠ 2 ∧ (p : ℤ_[p]) ^ 3 ∣ c) := by
  rcases hp with rfl | rfl
  · exact Or.inl ((Dvd.intro 6 (by push_cast; ring)).trans h)
  · exact Or.inr ⟨by norm_num, (Dvd.intro 144 (by push_cast; ring)).trans h⟩

private theorem oggValuesInclusion (hMLeP : PrimeWeierstrassCurveCondition_20) (hEqInProof_38 : PrimeWeierstrassCurveCondition_18)
    (hSB : PrimeWeierstrassCurveCondition_4) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {A B A' B' : ℤ}
    (hD : negCubicDiscr A B ≠ 0) (hD' : negCubicDiscr A' B' ≠ 0)
    (hk : padicValIntInProof_2 p A' B' = padicValIntInProof_2 p A B)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * (padicValIntInProof_2 p A B + 2))])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * (padicValIntInProof_2 p A B + 2))]) :
    oggValues ((shortWeierstrass A B).baseChange ℚ_[p]) ⊆
      oggValues ((shortWeierstrass A' B').baseChange ℚ_[p]) := by
  rintro f ⟨W, κ, hW, hκ, hf⟩
  obtain ⟨hΔ, hc₄, hPadicValInt_2⟩ := hMLeP p A B W hD hW
  have expInProof_148 : padicValInt p (16 * negCubicDiscr A B) ≤ padicValIntInProof_2 p A B + 4 :=
    padicValIntBound_7 hp hD
  obtain ⟨T, hLe_56, hTn, ncardInProof_5⟩ : ∃ T, 7 ≤ T ∧ (∀ n, κ = .typeIStar n → n + 5 ≤ T) ∧
      (T = 7 ∨ T ≤ padicValIntInProof_2 p A B + 3) := by
    cases κ with
    | typeIStar n =>
      by_cases hn : n ≤ 2
      · exact ⟨7, le_rfl, fun m hm => (by cases hm; omega), Or.inl rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hdvd, h7, h3⟩ := hSB p W (m + 1) (by omega) hκ.1
      have hle : m + 1 + 6 ≤ W.Δ.valuation := nLeValuation_2 hΔ hdvd
      have hvImpl : W.Δ.valuation ≤ padicValInt p (16 * negCubicDiscr A B) := by
        by_contra hlt
        rcases powDivisibility_102 hp (hc₄ (by omega)) with h | ⟨h2, h⟩
        exacts [h7 h, h3 h2 h]
      exact ⟨m + 1 + 5, by omega, fun j hj => (by cases hj; omega), Or.inr (by omega)⟩
    | _ => exact ⟨7, le_rfl, fun _ h => (by cases h), Or.inl rfl⟩
  obtain ⟨W', hW', h₁, h₂, h₃, h₄, h₆, hHW_13⟩ :=
    hPadicValInt_2 A' B' _ T hA hB (by omega) (by omega)
  have hd : (negCubicDiscr A B : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD
  have hd' : (negCubicDiscr A' B' : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD'
  have hValueNeZero_15 : W'.Δ ≠ 0 := fun h0 => mul_ne_zero hΔ hd' (by rw [← hHW_13, h0, zero_mul])
  have hvalImpl : W'.Δ.valuation = W.Δ.valuation := by
    have h := congrArg PadicInt.valuation hHW_13
    rw [PadicInt.valuation_mul hValueNeZero_15 hd, PadicInt.valuation_mul hΔ hd', valuationIdentity_40,
      valuationIdentity_40] at h
    have hk' : padicValInt p (negCubicDiscr A' B') = padicValInt p (negCubicDiscr A B) := hk
    omega
  exact ⟨W', κ, hW', hEqInProof_38 p W W' κ T hLe_56 hTn h₁ h₂ h₃ h₄ h₆ hValueNeZero_15 hvalImpl hΔ hκ, hvalImpl ▸ hf⟩

theorem hprimePrime_3 : ZMODConditionCondition_2 := by
  intro hMLeP hEqInProof_38 hSB p hp A B A' B' hD hA hB
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hD', hk⟩ := padicValIntDistinct_2 hD (zMOD_2 hA hB)
    (show padicValIntInProof_2 p A B < _ by omega)
  simp only [primeHaveI, hprime, ↓reduceDIte, conductorExponent]
  congr 1
  refine (oggValuesInclusion hMLeP hEqInProof_38 hSB hp hD hD' hk hA hB).antisymm
    (oggValuesInclusion hMLeP hEqInProof_38 hSB hp hD' hD hk.symm ?_ ?_)
  · rw [show padicValIntInProof_2 p A' B' = padicValIntInProof_2 p A B from hk]
    exact hA.symm
  · rw [show padicValIntInProof_2 p A' B' = padicValIntInProof_2 p A B from hk]
    exact hB.symm

end Corollaries.ConductorCount
