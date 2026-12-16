import P.ArithmeticMiyaokaYau.FunctionDegrees.OrderIdentity

noncomputable section
namespace Arithmetic.EffectiveFormImpl.MaxDefFrameTheory
open FunctionFieldCurves MaxDefZifyTheory
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem leTransInProof {P : PlaceImpl k K} {a b : ℤ} {f : K} (h : P.oneLeFinrank a f) (hb : b ≤ a) : P.oneLeFinrank b f :=
  h.imp id (le_trans hb)

theorem mapLeAdd {P : PlaceImpl k K} {a : ℤ} {f g : K} (h1 : P.oneLeFinrank a f) (h2 : P.oneLeFinrank a g) :
    P.oneLeFinrank a (f + g) := L.addValuationWithTop k K P a f g h1 h2

theorem algebraMapInProof_3 {P : PlaceImpl k K} {a b : ℤ} {f g : K} (h1 : P.oneLeFinrank a f) (h2 : P.oneLeFinrank b g) :
    P.oneLeFinrank (a + b) (f * g) := by
  by_cases hf : f = 0
  · left; simp [hf]
  by_cases hg : g = 0
  · left; simp [hg]
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  right; rw [L.unfoldVAdd k K P f g hf hg]; omega

theorem algebraMapInProof_4 (P : PlaceImpl k K) (c : k) : P.oneLeFinrank 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.ratFunc k K P c hc]

theorem algebraMapInProof_45 (P : PlaceImpl k K) (m : ℕ) : P.oneLeFinrank 0 (m : K) := by
  rw [← map_natCast (algebraMap k K) m]; exact algebraMapInProof_4 L P _

theorem unfoldMapNeg {P : PlaceImpl k K} {a : ℤ} {f : K} (h : P.oneLeFinrank a f) : P.oneLeFinrank a (-f) := by
  have h1 : P.oneLeFinrank 0 (algebraMap k K (-1)) := algebraMapInProof_4 L P (-1)
  have := algebraMapInProof_3 L h1 h
  rw [map_neg, map_one, neg_one_mul, zero_add] at this
  exact this

theorem subEqAddNeg {P : PlaceImpl k K} {a : ℤ} {f g : K} (h1 : P.oneLeFinrank a f) (h2 : P.oneLeFinrank a g) :
    P.oneLeFinrank a (f - g) := by
  rw [sub_eq_add_neg]; exact mapLeAdd L h1 (unfoldMapNeg L h2)

theorem valuationIdentityIdentity_2 {P : PlaceImpl k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuationIdentity (f / g) = P.valuationIdentity f - P.valuationIdentity g := by
  rw [div_eq_mul_inv, L.unfoldVAdd k K P f g⁻¹ hf (inv_ne_zero hg), orderIdentity L hg]; ring

theorem orderIdentity_3 {P : PlaceImpl k K} {f : K} (hf : f ≠ 0) (m : ℕ) : P.valuationIdentity (f ^ m) = m * P.valuationIdentity f := by
  induction m with
  | zero =>
    have := L.ratFunc k K P 1 one_ne_zero
    rw [map_one] at this; simp [this]
  | succ m ih =>
    rw [pow_succ, L.unfoldVAdd k K P _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem valuationIdentityIff_8 {P : PlaceImpl k K} {a : ℤ} {f : K} (hf : f ≠ 0) : P.oneLeFinrank a f ↔ a ≤ P.valuationIdentity f := by
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

theorem aNeZero {P : PlaceImpl k K} {z : K} (hz : P.valuationIdentity z = 1) : z ≠ 0 := by
  rintro rfl; rw [valuationEqWithZero] at hz; exact absurd hz (by norm_num)

theorem zNeAlgebraMap {P : PlaceImpl k K} {z : K} (hz : P.valuationIdentity z = 1) :
    ∀ c : k, z ≠ algebraMap k K c := by
  rintro c rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, valuationEqWithZero] at hz; exact absurd hz (by norm_num)
  · rw [L.ratFunc k K P c hc] at hz; exact absurd hz (by norm_num)

theorem supportedMembership_2 {P : PlaceImpl k K} {z : K} (hz : P.valuationIdentity z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : P.oneLeFinrank 0 f) : P.oneLeFinrank 0 (D f) := by
  let a : Derivation ℤ K K := D.restrictScalars ℤ
  have hc : ∀ c : k, a (algebraMap k K c) = algebraMap k K ((0 : Derivation ℤ k k) c) := by
    intro c; simp [a]
  have h := (L.ratFunc_11 k K P z a 0 hz hc).1
  have hz1Impl : a z ∈ P.R := by
    show D z ∈ P.R
    rw [hD]; exact P.R.one_mem
  have := h.mpr hz1Impl f ((L.placeCondition_2 k K P f).mpr hf)
  exact (L.placeCondition_2 k K P _).mp this

theorem valuationIdentity_77 {P : PlaceImpl k K} {z : K} (hz : P.valuationIdentity z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : f ≠ 0) : P.oneLeFinrank (P.valuationIdentity f - 1) (D f) := by
  have hz0Impl := aNeZero L hz
  rcases le_or_gt 0 (P.valuationIdentity f) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.valuationIdentity f = m := ⟨(P.valuationIdentity f).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact leTransInProof L (supportedMembership_2 L hz D hD (Or.inr (by omega))) (by omega)
    have hu : P.oneLeFinrank 0 (f / z ^ m) := by
      right; rw [valuationIdentityIdentity_2 L hf (pow_ne_zero _ hz0Impl), orderIdentity_3 L hz0Impl, hz, hm]; simp
    have hfu : f = f / z ^ m * z ^ m := by field_simp
    have hDf : D f = f / z ^ m * (m * z ^ (m - 1)) + z ^ m * D (f / z ^ m) := by
      conv_lhs => rw [hfu]
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one]
    rw [hDf]
    apply mapLeAdd L
    · have h1 := algebraMapInProof_3 L hu (algebraMapInProof_3 L (algebraMapInProof_45 L P m) (Or.inr (by
        rw [orderIdentity_3 L hz0Impl, hz, mul_one]) : P.oneLeFinrank ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact leTransInProof L h1 (by omega)
    · have h2 := algebraMapInProof_3 L (Or.inr (by rw [orderIdentity_3 L hz0Impl, hz, mul_one]) : P.oneLeFinrank (m : ℤ) (z ^ m))
        (supportedMembership_2 L hz D hD hu)
      exact leTransInProof L h2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.valuationIdentity f = -m := ⟨(-P.valuationIdentity f).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hu : P.oneLeFinrank 0 (f * z ^ m) := by
      right; rw [L.unfoldVAdd k K P _ _ hf (pow_ne_zero _ hz0Impl), orderIdentity_3 L hz0Impl, hz, hm]; simp
    have hlb := D.leibniz f (z ^ m)
    rw [Derivation.leibniz_pow] at hlb
    simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one] at hlb
    have hzDImpl : z ^ m * D f = D (f * z ^ m) - f * (m * z ^ (m - 1)) := by rw [hlb]; ring
    have h1 : P.oneLeFinrank (-1) (z ^ m * D f) := by
      rw [hzDImpl]
      apply subEqAddNeg L (leTransInProof L (supportedMembership_2 L hz D hD hu) (by norm_num))
      have := algebraMapInProof_3 L (Or.inr (le_of_eq hm.symm) : P.oneLeFinrank (-(m : ℤ)) f)
        (algebraMapInProof_3 L (algebraMapInProof_45 L P m) (Or.inr (by
        rw [orderIdentity_3 L hz0Impl, hz, mul_one]) : P.oneLeFinrank ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact leTransInProof L this (by omega)
    have h2 : P.oneLeFinrank (-(m : ℤ)) (z ^ m)⁻¹ := by
      right; rw [orderIdentity L (pow_ne_zero _ hz0Impl), orderIdentity_3 L hz0Impl, hz]; simp
    have := algebraMapInProof_3 L h1 h2
    rw [mul_comm (z ^ m) (D f), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz0Impl), mul_one] at this
    exact leTransInProof L this (by omega)

end Arithmetic.EffectiveFormImpl.MaxDefFrameTheory
