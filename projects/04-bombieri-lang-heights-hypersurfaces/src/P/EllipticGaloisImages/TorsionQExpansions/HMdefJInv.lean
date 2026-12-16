module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane
public import P.EllipticGaloisImages.TorsionQExpansions.ExistsZMod
public import P.EllipticGaloisImages.FrameGaloisAction.DetIdentity
import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
import P.EllipticGaloisImages.TorsionQExpansions.ZModNeSubring
import P.EllipticGaloisImages.TorsionQExpansions.UnivFilter
import P.EllipticGaloisImages.TorsionQExpansions.ZModCard
import P.EllipticGaloisImages.QExpansionPrinciple.ModularForm
import P.EllipticGaloisImages.TorsionQExpansions.CardCondition
import P.EllipticGaloisImages.TorsionQExpansions.Surjective

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section idxInProof_4

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
  {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {germInProof : L} {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

private lemma powIdentity_1189 {c : ℕ} {U : SL(2, ℤ)}
    (hU : U ∈ corollariesInProof_17 c) : U ^ 6 = 1 ∨ U ^ 6 = -1 := by
  unfold corollariesInProof_17 at hU
  split_ifs at hU <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hU <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private lemma powIdentity_634 (hGermIdentity : ι germInProof = modularFormDiscriminant τ) (hξ : ∀ k b, ι (ξ k b) = periodPair_2 k p b τ)
    (hj : modularFormDiscriminant τ ≠ 0) (hj1 : modularFormDiscriminant τ - 1728 ≠ 0) (a b : Fin 2 → ZMod p) :
    ι ((ξ 0 a - ξ 0 b) ^ 12 / (germInProof ^ 4 * (germInProof - 1728) ^ 6)) = periodPair_9 p a b τ := by
  have hD := periodPairNeZero τ
  have hJImpl : modularFormDiscriminant τ = periodPair_6 τ ^ 3 / periodPair_5 τ := (surjectiveInProof_17.2.2.2 τ).symm
  have hJ1 : modularFormDiscriminant τ - 1728 = periodPair_8 τ ^ 2 / periodPair_5 τ := by
    rw [hJImpl, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [periodPair_5]
    ring
  have h4 : periodPair_6 τ ≠ 0 := by
    intro h
    apply hj
    rw [hJImpl, h]
    simp
  have h6Impl : periodPair_8 τ ≠ 0 := by
    intro h
    apply hj1
    rw [hJ1, h]
    simp
  rw [map_div₀, map_pow, map_sub, hξ, hξ, map_mul, map_pow, map_pow, map_sub, hGermIdentity, map_ofNat, hJ1,
    hJImpl]
  simp only [periodPair_2, periodPair_9]
  field_simp

private lemma eqOrNePushEq (hζ : IsPrimitiveRoot ζ p) (vAdd_7 : vAdd w (6 * p : L) = 0)
    (hGermIdentity : ι germInProof = modularFormDiscriminant τ) (hj0 : w.valuation L germInProof = 1) (hj1 : w.valuation L (germInProof - 1728) = 1)
    (hξ : ∀ k b, ι (ξ k b) = periodPair_2 k p b τ) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (aevalInProof_87 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) (a : Fin 2 → ZMod p) : M *ᵥ a = a ∨ M *ᵥ a = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · left
    simp
  by_contra hNeInProof
  push Not at hNeInProof
  set b := M *ᵥ a with hb
  have hb0Impl : b ≠ 0 := hM a ha
  have hpvImpl := (valuationIdentity_56 w (Fact.out : p.Prime).ne_zero vAdd_7).2.2
  have hjL : germInProof ≠ 0 := by
    rintro rfl
    simp at hj0
  have hGermDistinct : germInProof - 1728 ≠ 0 := by
    intro h
    rw [h] at hj1
    simp at hj1
  have hj : modularFormDiscriminant τ ≠ 0 := by
    rw [← hGermIdentity]
    exact (map_ne_zero ι).2 hjL
  have hCardEqMulLeMul_2 : modularFormDiscriminant τ - 1728 ≠ 0 := by
    rw [← hGermIdentity, ← map_ofNat ι 1728, ← map_sub]
    exact (map_ne_zero ι).2 hGermDistinct
  have hden : w.valuation L (germInProof ^ 4 * (germInProof - 1728) ^ 6) = 1 := by
    rw [map_mul, map_pow, map_pow, hj0, hj1]
    simp
  set u : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L :=
    fun x => (ξ 0 x.1 - ξ 0 x.2) ^ 12 / (germInProof ^ 4 * (germInProof - 1728) ^ 6) with hu
  have hvalImpl : ∀ x, w.valuation L (u x) = w.valuation L (ξ 0 x.1 - ξ 0 x.2) ^ 12 := by
    intro x
    simp only [hu]
    rw [map_div₀, hden, div_one, map_pow]
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (u x) ≤ 1 := by
    intro x h₁ h₂
    have i₁ := valuationLeOne_30 hζ vAdd_7 hGermIdentity hj0.le hξ 0 h₁
    have i₂ := valuationLeOne_30 hζ vAdd_7 hGermIdentity hj0.le hξ 0 h₂
    rw [hvalImpl]
    exact pow_le_one' ((Valuation.map_sub _ _ _).trans (max_le i₁ i₂)) _
  obtain ⟨s, k, m, c, y, hbs, hk, hs, -, hy, hcyImpl, hprodImpl⟩ :=
    zModNeSubring (univFilter_11 modularFormInProof_3)
      surjectiveInProof p b a hb0Impl ha hNeInProof.1 hNeInProof.2
  obtain ⟨y', hHyIdentity_2, rfl⟩ :=
    Subring.mem_map.1 (subringLeValuation (ι := ι) (w := w) hζ hy)
  have hValuationIdentity_92 : w.valuation L y' ≤ 1 := hHyIdentity_2
  set U : L := (∏ x ∈ s, (p : L) ^ 24 * u x) ^ k with hU
  have hValuation_13 : ι U = c := by
    rw [← hprodImpl τ, hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (powIdentity_634 hGermIdentity hξ hj hCardEqMulLeMul_2 x.1 x.2)
  have hUy : U * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, hValuation_13, hcyImpl, map_pow, map_natCast])
  have hgeImpl : 1 ≤ w.valuation L U := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) hUy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, hpvImpl, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt hValuationIdentity_92).ne h
  have hvU : w.valuation L U = (∏ x ∈ s, w.valuation L (u x)) ^ k := by
    rw [hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hpvImpl, one_pow, one_mul]
  have hunit : w.valuation L (u (b, a)) = 1 := by
    refine le_antisymm (hint (b, a) hb0Impl ha) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w.valuation L (u x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hbs]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvU] at h
    exact absurd hgeImpl (not_le.2 h)
  have hsep : w.valuation L (ξ 0 b - ξ 0 a) = 1 := by
    rw [hvalImpl] at hunit
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 hunit
  have aevalInProof_80 := hσ _ (valuationLeOne_30 hζ vAdd_7 hGermIdentity hj0.le hξ 0 ha)
  rw [aevalInProof_87, hsep] at aevalInProof_80
  exact lt_irrefl _ aevalInProof_80

end idxInProof_4

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem hMdefJInv (f : Frame W p L) (hp : 1000 ≤ p) (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L)
    (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (hw : vAdd w (6 * p : L) = 0)
    (hValuationLeOne_2 : 0 ≤ vAdd w (a (jInv W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) :
    ZModCondition_3 (f.S s a ^ 6) := by
  have hValueNonneg_41 : 7 ≤ p := by omega
  set M := f.S s a with hMdefImpl
  set germInProof := a (jInv W) with hjL
  have hGermIdentity : f.ι germInProof = modularFormDiscriminant (f.τ a) := f.invariant a
  have aevalInProof_87 : ∀ k b, (s : L →+* L) (f.ξ a k b) = f.ξ a k (M *ᵥ b) := fun k b => by
    have h := f.repIdentity_3 s a k b
    rw [hsa] at h
    exact h
  have hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0 := fun b hb h0 => by
    apply hb
    have := congrArg (M.adjugate *ᵥ ·) h0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (detNeZero_6 f s a)
  have hValuationEqBy_27 : w.valuation L germInProof ≤ 1 := by
    unfold vAdd at hValuationLeOne_2
    by_cases h0 : w.valuation L germInProof = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at hValuationLeOne_2
      exact hValuationLeOne_2
  have complexInProof_16 : ∀ g U : SL(2, ℤ), U ^ 6 = 1 ∨ U ^ 6 = -1 →
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) → ZModCondition_3 (M ^ 6) := by
    intro g U hMinGt_5 hMU
    have hmapImpl : ∀ X : SL(2, ℤ), (X.1.map ((↑) : ℤ → ZMod p)) ^ 6 = (X ^ 6).1.map (↑) := fun X => by
      rw [Matrix.SpecialLinearGroup.coe_pow]
      exact (map_pow (Int.castRingHom (ZMod p)).mapMatrix X.1 6).symm
    rw [hMU, hmapImpl, conj_pow]
    rcases hMinGt_5 with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · have e : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        exact (map_neg (Int.castRingHom (ZMod p)).mapMatrix 1).trans (by rw [map_one])
      exact ⟨-1, by rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel, e]; simp⟩
  by_cases h0 : w.valuation L germInProof < 1
  · obtain ⟨g, U, hU, hMU⟩ := existsZMod_7 hValueNonneg_41 f.root hw hGermIdentity (f.hPeriodPairIdentity a)
      (c := 0) (Or.inl rfl) (by simpa using h0) hs aevalInProof_87 hM
    exact complexInProof_16 g U (powIdentity_1189 hU) hMU
  by_cases h1 : w.valuation L (germInProof - 1728) < 1
  · obtain ⟨g, U, hU, hMU⟩ := existsZMod_7 hValueNonneg_41 f.root hw hGermIdentity (f.hPeriodPairIdentity a)
      (c := 1728) (Or.inr rfl) (by simpa using h1) hs aevalInProof_87 hM
    exact complexInProof_16 g U (powIdentity_1189 hU) hMU
  have hj0 : w.valuation L germInProof = 1 := le_antisymm hValuationEqBy_27 (not_lt.1 h0)
  have h1728 : w.valuation L (1728 : L) ≤ 1 := by
    have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
    exact_mod_cast hn 1728
  have hj1 : w.valuation L (germInProof - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hValuationEqBy_27 h1728)) (not_lt.1 h1)
  have hpmImpl := eqOrNePushEq f.root hw hGermIdentity hj0 hj1 (f.hPeriodPairIdentity a) hs aevalInProof_87 hM
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := zModCard p {1, -1} M 1 hValueNonneg_41 hμ fun b => by
    rcases hpmImpl b with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, by rw [hMU, hU]; simp⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨1, by rw [hMU]; norm_num⟩

end Corollaries.LargeModPImage
