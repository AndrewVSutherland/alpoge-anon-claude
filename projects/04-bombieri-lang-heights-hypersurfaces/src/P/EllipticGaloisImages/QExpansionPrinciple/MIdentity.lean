module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.FrickeFunctions.ValuationEqOne
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section hbcInProof_2

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma vAddNonneg_5 {x : K} (h : u.valuation K x ≤ 1) :
    0 ≤ vAdd u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  have hvImpl : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hvImpl, WithZero.exp_zero]
    exact h
  unfold vAdd
  omega

private lemma vAddEqZero_9 {x : K} (h : u.valuation K x = 1) :
    vAdd u x = 0 := by
  simp [vAdd, h]

private lemma valuationEqOne_25 {x : K} (hx : x ≠ 0) (h : vAdd u x = 0) :
    u.valuation K x = 1 := by
  have hvImpl : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [vAdd] using h
  rw [← WithZero.exp_log hvImpl, hl, WithZero.exp_zero]

private lemma valuationLeOne_32 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

end hbcInProof_2

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrassCurveAffine_6 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma weierstrassCurveAffine_5 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · rw [WeierstrassCurve.Affine.Point.map_some]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _

end Torsion

private lemma powEqJInv {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv W ^ 4 * (jInv W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma wEqOne {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) {x : F} (hx : v.valuation F x = 1) :
    w.valuation L (algebraMap F L x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  refine valuationEqOne_25 w ((map_ne_zero _).2 hx0) ?_
  rw [vAddIdentity hwv, vAddEqZero_9 v hx, mul_zero]

theorem mIdentity_2
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (extInProof_6 : PrimeZModCondition_4) (hBallMembership_2 : PrimeZModCondition_3)
    (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition) (hJImpl : PeriodPairCondition)
    (hQ1Impl : IdealHasSumCondition_2) (hAddLeS : IdealEquivCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hj₁ : v.valuation F (jInv W) ≤ 1) (hMulLeAdd : ¬ v.valuation F (jInv W) < 1)
    (hj₂ : ¬ v.valuation F (jInv W - 1728) < 1) {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAtImpl w σ) (hM : WeierstrassCurveAffineCondition P.e σ M) :
    ∃ s : ZMod p, M = s • 1 := by
  have hj : 0 ≤ vAdd v (jInv W) := vAddNonneg_5 v hj₁
  have hOneBound_32 : v.valuation F (jInv W) = 1 := le_antisymm hj₁ (not_lt.1 hMulLeAdd)
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    exact_mod_cast valuationLeOne_32 v 1728
  have hValuationIdentity_62 : v.valuation F (jInv W - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hj₁ h1728)) (not_lt.1 hj₂)
  obtain ⟨germInProof, hjL⟩ : ∃ germInProof : L, germInProof = algebraMap F L (jInv W) := ⟨_, rfl⟩
  have hValuationLeOne_2 : w.valuation L germInProof = 1 := by rw [hjL]; exact wEqOne hwv hOneBound_32
  have hValuationIdentity_67 : w.valuation L (germInProof - 1728) = 1 := by
    rw [hjL, ← map_ofNat (algebraMap F L) 1728, ← map_sub]
    exact wEqOne hwv hValuationIdentity_62
  set X : (Fin 2 → ZMod p) → L := fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set C : L := algebraMap F L (W.c₄ * W.c₆ / W.Δ) with hC
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have hPowEqMulNonneg_2 : C ^ 12 = germInProof ^ 4 * (germInProof - 1728) ^ 6 / D := by
    rw [hC, ← map_pow, powEqJInv W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, hjL]
  have hcoverAdm : w.valuation L (C ^ 12) * w.valuation L D = 1 := by
    have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
    rw [← map_mul, hPowEqMulNonneg_2, div_mul_cancel₀ _ hD0, map_mul, map_pow, map_pow, hValuationLeOne_2, hValuationIdentity_67]
    simp
  have hint : ∀ a, a ≠ 0 → w.valuation L (C * X a) ≤ 1 := by
    intro a ha
    have hY := valuationLeOne_15 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hΔ hp hζ P hwv hValuationEqOne_2
      hj a ha
    have h12 : w.valuation L ((C * X a) ^ 12) ≤ 1 := by
      have e : (C * X a) ^ 12 = C ^ 12 * D * (X a ^ 12 / D) := by
        have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
        field_simp
      rw [e, map_mul, map_mul, hcoverAdm, one_mul]
      exact hY
    rw [map_pow] at h12
    exact (pow_le_one_iff (by norm_num)).1 h12
  have locInProof_67 : ∀ a, σ (X a) = X (M.mulVec a) := by
    intro a
    simp only [hX]
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← weierstrassCurveAffine_6 σ, hM a]
  have aevalInProof_80 : ∀ a, a ≠ 0 → w.valuation L (C * X (M.mulVec a) - C * X a) < 1 := by
    intro a ha
    have h := hσ (C * X a) (hint a ha)
    rwa [map_mul, hC, AlgEquiv.commutes, ← hC, locInProof_67] at h
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w.valuation L (C * X a - C * X b) = 1 := by
    intro a b ha hb hab hab'
    have hU := valuationEqOne_24 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hΔ hp hζ P hwv hValuationEqOne_2
      hj a b ha hb hab hab'
    have e : (C * X a - C * X b) ^ 12 =
        C ^ 12 * D * (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) := by
      have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
      rw [← hD]
      simp only [hX]
      field_simp
      ring
    have h12 : w.valuation L (C * X a - C * X b) ^ 12 = 1 := by
      rw [← map_pow, e, map_mul, map_mul, hcoverAdm, one_mul, hU]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h12
  have hpmImpl : ∀ a, M.mulVec a = a ∨ M.mulVec a = -a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · left
      simp
    have hMLtA : M.mulVec a ≠ 0 := by
      intro h0
      have h := hM a
      rw [h0, map_zero] at h
      exact weierstrassCurveAffine_5 σ
        (fun h' => ha (P.injectiveInProof_7 (by rw [h', map_zero]))) h
    by_contra hNeInProof
    push Not at hNeInProof
    have h1 := hsep _ _ hMLtA ha hNeInProof.1 hNeInProof.2
    have h2 := aevalInProof_80 a ha
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hValueNonneg_41 : 7 ≤ p := by omega
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := hgateInProof p {1, -1} M 1 hValueNonneg_41 hμ fun a => by
    rcases hpmImpl a with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, by simp [hMU]⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨-1, by simp [hMU]⟩

end Corollaries
