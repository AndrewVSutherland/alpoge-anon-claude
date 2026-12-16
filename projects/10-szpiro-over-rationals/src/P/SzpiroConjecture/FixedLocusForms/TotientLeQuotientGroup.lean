module
public import P.SzpiroConjecture.FixedLocusForms.MulMembership
public import P.SzpiroConjecture.FixedLocusForms.TotientLeCard
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem totientLeQuotientGroup {M : ℕ} (hM : 1 ≤ M) (f : ℍ → ℂ)
    (hf : ∀ γ ∈ Gamma0 M, f ∣[(2 : ℤ)] γ = f) (S : Set SL(2, ℤ))
    (hS : ∀ c d : ℤ, IsCoprime c d → ∃ γ ∈ S, γ 1 0 = c ∧ γ 1 1 = d)
    (σ : SL(2, ℤ) ⧸ Gamma0 M) (τ : ℍ)
    (hτ : ∀ c d : ℤ, ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧
      v.1 ≡ c [ZMOD M] ∧ v.2 ≡ d [ZMOD M] ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im) :
    (M.totient * (2 * M) : ℝ≥0∞) * ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2 ≤
      ∑' p : ℕ × S, {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
          ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ := by
  classical
  set x := ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2
  have hcd : IsCoprime (((σ.out)⁻¹ : SL(2, ℤ)) 1 0) (((σ.out)⁻¹ : SL(2, ℤ)) 1 1) :=
    Matrix.SpecialLinearGroup.isCoprime_row _ 1
  obtain ⟨T, hTcard, hT⟩ := totientLeCard (n := 2 * M) hM hcd
    (fun v => v ≠ 0 ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im)
    (fun c d => by
      obtain ⟨s, hs, hsvImpl⟩ := hτ c d
      exact ⟨s, hs, fun v hvImpl => by
        obtain ⟨h0, h1, h2, h3⟩ := hsvImpl v hvImpl
        exact ⟨⟨h0, h3⟩, h1, h2⟩⟩)
  choose clsInProof_16 hToSubringHaffine hValueNonneg_24 hSubMemIdeal_2 using hS
  have hGPos : ∀ v ∈ T, 0 < Int.gcd v.1 v.2 := by
    intro v hvImpl
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact (hT v hvImpl).1.1 (Prod.ext h.1 h.2)
  have hcop : ∀ v ∈ T, IsCoprime (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2) := fun v hvImpl =>
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (hGPos v hvImpl))
  let F : ℕ × S → ℝ≥0∞ := fun p => {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ
  let ι : T → ℕ × S := fun v =>
    (Int.gcd v.1.1 v.1.2 - 1, ⟨clsInProof_16 _ _ (hcop v.1 v.2), hToSubringHaffine _ _ _⟩)
  have hmul : ∀ v ∈ T, ((Int.gcd v.1 v.2 : ℤ) * (v.1 / Int.gcd v.1 v.2) = v.1) ∧
      ((Int.gcd v.1 v.2 : ℤ) * (v.2 / Int.gcd v.1 v.2) = v.2) := fun v _ =>
    ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)⟩
  have hι : Function.Injective ι := by
    rintro ⟨v, hvImpl⟩ ⟨w, hw⟩ h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hg, hγ⟩ := h
    have hg' : Int.gcd v.1 v.2 = Int.gcd w.1 w.2 := by
      have := hGPos v hvImpl; have := hGPos w hw; omega
    have e0 := hValueNonneg_24 _ _ (hcop v hvImpl); have e1 := hSubMemIdeal_2 _ _ (hcop v hvImpl)
    rw [hγ] at e0 e1
    rw [hValueNonneg_24, hg'] at e0; rw [hSubMemIdeal_2, hg'] at e1
    ext
    · rw [← (hmul v hvImpl).1, ← (hmul w hw).1, hg', e0]
    · rw [← (hmul v hvImpl).2, ← (hmul w hw).2, hg', e1]
  have htermImpl : ∀ v : T, F (ι v) = x := by
    rintro ⟨v, hvImpl⟩
    set γ := clsInProof_16 _ _ (hcop v hvImpl) with gcdInProof_6
    have hGcd : ((ι ⟨v, hvImpl⟩).2 : SL(2, ℤ)) = γ := rfl
    have castInProof_97 : (ι ⟨v, hvImpl⟩).1 = Int.gcd v.1 v.2 - 1 := rfl
    obtain ⟨⟨hv0Impl, hAddSubCancelRightIdentity⟩, u, hu, hu0, hu1⟩ := hT v hvImpl
    have hmem : γ * σ.out ∈ Gamma0 M := by
      refine mulMembership_26 (g := Int.gcd v.1 v.2) hu ?_ ?_
      · rw [gcdInProof_6, hValueNonneg_24, (hmul v hvImpl).1]; exact hu0
      · rw [gcdInProof_6, hSubMemIdeal_2, (hmul v hvImpl).2]; exact hu1
    have memFieldRange_3 : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ :=
      (QuotientGroup.eq.2 (by rw [inv_inv]; exact hmem)).trans (QuotientGroup.out_eq' σ)
    have integerInProof_20 : f ∣[(2 : ℤ)] γ = f ∣[(2 : ℤ)] (σ.out)⁻¹ := by
      conv_lhs => rw [show γ = γ * σ.out * (σ.out)⁻¹ by group]
      rw [SlashAction.slash_mul, hf _ hmem]
    have hgleImpl : ((Int.gcd v.1 v.2 : ℕ) : ℝ) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ (γ • τ).im := by
      have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
      have e1 : (v.1 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.1 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v hvImpl).1.symm
      have e2 : (v.2 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.2 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v hvImpl).2.symm
      have hValuationPolynomial : (v.1 : ℂ) * τ + v.2 = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * UpperHalfPlane.denom γ τ := by
        rw [ModularGroup.denom_apply, gcdInProof_6, hValueNonneg_24, hSubMemIdeal_2, e1, e2]
        ring
      rw [hValuationPolynomial, norm_mul, mul_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq] at hAddSubCancelRightIdentity
      rw [ModularGroup.im_smul_eq_div_normSq,
        div_le_div_iff₀ (by have := hGPos v hvImpl; positivity) (Complex.normSq_pos.2 hd)]
      linarith
    simp only [F]
    rw [hGcd, castInProof_97, Set.indicator_of_mem, integerInProof_20]
    refine ⟨memFieldRange_3, ?_⟩
    have h1 : ((Int.gcd v.1 v.2 - 1 : ℕ) : ℝ) + 1 = ((Int.gcd v.1 v.2 : ℕ) : ℝ) := by
      have := hGPos v hvImpl
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [h1]; exact hgleImpl
  calc (M.totient * (2 * M) : ℝ≥0∞) * x ≤ (T.card : ℝ≥0∞) * x := by
        gcongr; exact_mod_cast hTcard
    _ = ∑' v : T, F (ι v) := by
        rw [tsum_fintype, Finset.sum_congr rfl fun v _ => htermImpl v]; simp
    _ ≤ ∑' p, F p := ENNReal.tsum_comp_le_tsum_of_injective hι F

end Corollaries
