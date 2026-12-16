module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
import P.EllipticGaloisImages.LargeImageFrames.AdjugateEqZero
import P.EllipticGaloisImages.LargeImageFrames.LogLeFinrank
import P.EllipticGaloisImages.LargeImageFrames.CardLeFinrank
import P.EllipticGaloisImages.LargeImageFrames.VAddNonneg

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem hcompGPrime : FrameConditionCondition_4 := by
  intro hFE hIM hLP hFLeM_2 hcompG B hB F _ _ W p d hW hp hd hOrderBound arithmeticCondition_178 hBLtP
  have : Fact p.Prime := ⟨hp⟩
  have hLeTransIdentity_45 : 1000 ≤ p := le_trans (by norm_num) hOrderBound
  obtain ⟨L, _, _, ⟨f⟩⟩ := hFE F W p hLeTransIdentity_45 hW
  have : Finite (F →+* L) := corollariesMap F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  have hex := fun (a b : F →+* L) (hab : a ≠ b) =>
    adjugateEqZero hLP hFLeM_2 hB f hW hd hLeTransIdentity_45 arithmeticCondition_178 hBLtP hab
  choose matrixMvPolynomial_41 M₀ hOneBound_23 poleInProof_2 algebraMapInProof_171 using hex
  set Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    fun a b => if h : a ≠ b then matrixMvPolynomial_41 a b h else ∅ with idxCen
  set M : (F →+* L) → (F →+* L) → ℕ := fun a b => if h : a ≠ b then M₀ a b h else 1 with hMdefImpl
  have hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ NullConditionSupportedCondition ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), vAdd w (6 * p * M a b : L) = 0 →
        0 ≤ vAdd w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0 := by
    intro a b hab
    simp only [idxCen, hMdefImpl]
    split_ifs
    exact algebraMapInProof_171 a b hab
  have hMPos : ∀ a b, 0 < M a b := by
    intro a b
    simp only [hMdefImpl]
    split_ifs with h
    · exact hOneBound_23 a b h
    · exact one_pos
  have hMle : ∀ a b, a ≠ b → M a b ≤ p ^ 2 := by
    intro a b hab
    simp only [hMdefImpl]
    split_ifs
    exact poleInProof_2 a b hab
  set mvPolynomialLeCard : Finset ((F →+* L) × (F →+* L)) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  set poleInProof : ℕ := ∏ x ∈ mvPolynomialLeCard, M x.1 x.2 with hUnivIdentity_11
  have hProdNeZeroIffDistinct_4 : poleInProof ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (hMPos x.1 x.2).ne'
  set P := (discr F).natAbs.primeFactors with hPdef
  have hMvPolynomialIdentity_4 : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F := by
    intro l hl
    rw [hPdef, Nat.mem_primeFactors] at hl
    exact ⟨hl.1, Int.natCast_dvd.mpr hl.2.1⟩
  set pole : ℕ → Prop := fun l =>
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F (jInv W)
  set Q := P.filter (fun l => ¬ l ∣ 6 * p) with hQ
  set R := Q.filter (fun l => ¬ pole l) with hR
  have hsplit : ∑ l ∈ P, log (l : ℝ) = ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) +
      (∑ l ∈ Q.filter pole, log (l : ℝ) + (∑ l ∈ R.filter (fun l => l ∣ poleInProof), log (l : ℝ) +
        ∑ l ∈ R.filter (fun l => ¬ l ∣ poleInProof), log (l : ℝ))) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have h₁ : ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) ≤ log (6 * p) := by
    have := logBound_391 (m := 6 * p) (by positivity) (P.filter (fun l => l ∣ 6 * p))
      (fun l hl => ⟨(hMvPolynomialIdentity_4 l (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩)
    simpa using this
  have h₂ : ∑ l ∈ Q.filter pole, log (l : ℝ) ≤ d * heightOneSpectrumValuation_3 (jInv W) := by
    have := logLeFinrank_17 (jInv W) (Q.filter pole) (fun l hl => by
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(hMvPolynomialIdentity_4 l hl.1.1).1, hl.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (valueNonneg_254 _))
    exact_mod_cast hd
  have hLogEqLogNonneg_2 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcard : (mvPolynomialLeCard.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : mvPolynomialLeCard.card ≤ Fintype.card (F →+* L) ^ 2 := by
      calc mvPolynomialLeCard.card ≤ (Finset.univ : Finset ((F →+* L) × (F →+* L))).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (F →+* L) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card (F →+* L) ≤ d := by
      rw [← Nat.card_eq_fintype_card]; exact (cardLeFinrank_7 F).trans hd
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
  have h₃ : ∑ l ∈ R.filter (fun l => l ∣ poleInProof), log (l : ℝ) ≤ 2 * d ^ 2 * log p := by
    have := logBound_391 hProdNeZeroIffDistinct_4 (R.filter (fun l => l ∣ poleInProof)) (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(hMvPolynomialIdentity_4 l hl.1.1.1).1, hl.2⟩)
    refine this.trans ?_
    rw [hUnivIdentity_11, Nat.cast_prod, Real.log_prod (fun x _ => by
      exact_mod_cast (hMPos x.1 x.2).ne')]
    calc ∑ x ∈ mvPolynomialLeCard, log (M x.1 x.2 : ℝ) ≤ ∑ _x ∈ mvPolynomialLeCard, 2 * log (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          rw [show (2 : ℝ) * log (p : ℝ) = log ((p : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by exact_mod_cast hMPos x.1 x.2) ?_
          exact_mod_cast hMle x.1 x.2 hx'
      _ = mvPolynomialLeCard.card * (2 * log (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (2 * log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * d ^ 2 * log p := by ring
  have h₄ := logLeFinrank_21 hIM hcompG f hW hd hOrderBound Ψ M hΨ (R.filter (fun l => ¬ l ∣ poleInProof))
    (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      refine ⟨(hMvPolynomialIdentity_4 l hl.1.1.1).1, (hMvPolynomialIdentity_4 l hl.1.1.1).2, hl.1.1.2, fun a b hab hdvd => hl.2 ?_, ?_⟩
      · exact hdvd.trans (Finset.dvd_prod_of_mem (fun x : (F →+* L) × (F →+* L) => M x.1 x.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))
      · intro v hvImpl
        by_contra hlt
        exact hl.1.2 ⟨v, hvImpl, lt_of_not_ge hlt⟩)
  have hF1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hF1Impl.trans hd
  have finiteDimensionalInProof_43 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hq : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hT : 0 ≤ ht (jInv W) + log p ^ 3 := by positivity
  have hPowDvdAdd : (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) ≤
      10 ^ 33 * d ^ 6 * (ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    have hMap_2 : (finrank ℚ F : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) finiteDimensionalInProof_43 2
    have hLogIdentity_14 : (6 * (d : ℝ) ^ 2 + 2) ≤ 8 * d ^ 2 := by nlinarith
    have hPowEqLeTrans_3 : 2 * ht (jInv W) + log p ^ 3 ≤ 2 * (ht (jInv W) + log p ^ 3) := by
      have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
      linarith
    have hA : 0 ≤ 2 * ht (jInv W) + log (p : ℝ) ^ 3 := by positivity
    calc (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3))
        ≤ (d : ℝ) ^ 2 * (8 * d ^ 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * (ht (jInv W) + log p ^ 3))) := by
          gcongr
      _ = 256 * 10 ^ 30 * d ^ 6 * (ht (jInv W) + log p ^ 3) := by ring
      _ ≤ 10 ^ 33 * d ^ 6 * (ht (jInv W) + log p ^ 3) := by
          gcongr
          norm_num
  rw [logEqPrimeFactors_4, ← hPdef, hsplit]
  linarith

end Corollaries.LargeModPImage
