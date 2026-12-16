module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.FrickeFunctions.ValuationEqOne

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma asIdealNotMem_3 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) :
    (p : 𝓞 F) ∉ v.asIdeal := by
  intro hmem
  have h6Impl : ((6 * p : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    rw [Nat.cast_mul]
    exact v.asIdeal.mul_mem_left _ hmem
  have hlt := (v.valuation_lt_one_iff_mem (K := F) _).mpr h6Impl
  have hcast : algebraMap (𝓞 F) F ((6 * p : ℕ) : 𝓞 F) = (6 * p : F) := by
    rw [map_natCast]; push_cast; rfl
  change v.valuation F (algebraMap (𝓞 F) F ((6 * p : ℕ) : 𝓞 F)) < 1 at hlt
  rw [hcast] at hlt
  have hNeInProof : v.valuation F (6 * p : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp)
  have honeImpl : v.valuation F (6 * p : F) = 1 := by
    unfold vAdd at hValuationEqOne_2
    rw [← WithZero.exp_log hNeInProof, neg_eq_zero.mp hValuationEqOne_2, WithZero.exp_zero]
  exact (ne_of_lt hlt) honeImpl

section DepSubalgebraEndDegreeDepData

variable {L : Type} [Field L] [NumberField L]

private lemma isLocalRingIffValuation_5 {w : HeightOneSpectrum (𝓞 L)}
    (x : (w.valuation L).valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ w.valuation L x < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]

private lemma isLocalRingIffValuation_4 {w : HeightOneSpectrum (𝓞 L)}
    (x y : (w.valuation L).valuationSubring) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ w.valuation L ((x : L) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, isLocalRingIffValuation_5]
  rfl

end DepSubalgebraEndDegreeDepData

private lemma geomSumMulZeroMul {K : Type*} [Field K] {p : ℕ} (coprimeInProof_18 : Nat.Coprime p 12)
    (mulRingNorm : (p : K) ≠ 0) {r : K} (h12 : r ^ 12 = 1) (hsum : ∑ k ∈ Finset.range p, r ^ k = 0) :
    False := by
  have hrp : r ^ p = 1 := by
    have h := geom_sum_mul r p
    rw [hsum, zero_mul] at h
    exact (sub_eq_zero.mp h.symm)
  have hr : r = 1 := by
    have h := (pow_gcd_eq_one (a := r) (m := p) (n := 12)).2 ⟨hrp, h12⟩
    rwa [coprimeInProof_18.gcd_eq_one, pow_one] at h
  subst hr
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  exact mulRingNorm hsum

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrassCurveAffine {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

end Torsion

private lemma xEqMulVec {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hOrderOfEqP : orderOf M = p) :
    (∀ k : ℕ, ∀ x, (M ^ k).mulVec x = 0 → x = 0) ∧
      ∃ b, M.mulVec b ≠ b ∧ M.mulVec b ≠ -b := by
  have hpp : p.Prime := Fact.out
  have hMp : M ^ p = 1 := by
    have h := pow_orderOf_eq_one M
    rwa [hOrderOfEqP] at h
  have hinj : ∀ k : ℕ, ∀ x, (M ^ k).mulVec x = 0 → x = 0 := by
    intro k x hx
    have honeImpl : M ^ (p * k - k) * M ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hpp.pos), pow_mul, hMp, one_pow]
    rw [← Matrix.one_mulVec x, ← honeImpl, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  refine ⟨hinj, ?_⟩
  have hM1 : M ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hOrderOfEqP
    exact hpp.one_lt.ne hOrderOfEqP
  obtain ⟨b, hb⟩ : ∃ b, M.mulVec b ≠ b := by
    by_contra! h
    exact hM1 (Matrix.toLin'.injective (LinearMap.ext fun b => by simpa using h b))
  refine ⟨b, hb, fun h => ?_⟩
  have hk : ∀ k : ℕ, (M ^ k).mulVec b = (-1 : ZMod p) ^ k • b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, pow_succ, mul_smul,
        neg_one_smul]
  have hbpImpl := hk p
  rw [hMp, Matrix.one_mulVec, (hpp.odd_of_ne_two hp2).neg_one_pow, neg_one_smul] at hbpImpl
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0Impl : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h0Impl
    have := Nat.le_of_dvd two_pos h0Impl
    have := hpp.two_le
    omega
  have hb2 : (2 : ZMod p) • b = 0 := by
    rw [two_smul]
    nth_rw 1 [hbpImpl]
    exact neg_add_cancel b
  rcases smul_eq_zero.mp hb2 with h0 | h0
  · exact h2 h0
  · exact hb (by rw [h0, Matrix.mulVec_zero])

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem orderOfNeP
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (extInProof_6 : PrimeZModCondition_4) (hBallMembership_2 : PrimeZModCondition_3)
    (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition) (hJImpl : PeriodPairCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hvImpl : 0 ≤ vAdd v (jInv W)) (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hσ : IsInertiaAtImpl w σ) (hM : WeierstrassCurveAffineCondition P.e σ M) : orderOf M ≠ p := by
  intro hOrderOfEqP
  have hpp : p.Prime := Fact.out
  have hMp : M ^ p = 1 := by
    have h := pow_orderOf_eq_one M
    rwa [hOrderOfEqP] at h
  obtain ⟨hinj, b, hb, hb'⟩ := xEqMulVec (by omega) hOrderOfEqP
  set c : ℕ → (Fin 2 → ZMod p) := fun k => (M ^ k).mulVec b with hc
  have hTotalDegreeLePow : ∀ k, (M ^ k).mulVec b = c k := fun _ => rfl
  have hcs : ∀ k, M.mulVec (c k) = c (k + 1) := fun k => by
    simp only [hc, Matrix.mulVec_mulVec, pow_succ']
  have hcs' : ∀ k, c (k + 1) = (M ^ k).mulVec (M.mulVec b) := fun k => by
    simp only [hc, Matrix.mulVec_mulVec, pow_succ]
  have hcp : c p = c 0 := by simp only [hc, hMp, pow_zero]
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    exact hb (Matrix.mulVec_zero M)
  have hc0 : ∀ k, c k ≠ 0 := fun k h => hb0Impl (hinj k b h)
  have hNeInProof : ∀ k, c (k + 1) ≠ c k := fun k h => hb (sub_eq_zero.mp (hinj k _ (by
    rw [Matrix.mulVec_sub, ← hcs', hTotalDegreeLePow, h, sub_self])))
  have hne' : ∀ k, c (k + 1) ≠ -c k := fun k h => hb' (eq_neg_iff_add_eq_zero.mpr (hinj k _ (by
    rw [Matrix.mulVec_add, ← hcs', hTotalDegreeLePow, h, neg_add_cancel])))
  set x : ℕ → L := fun k => (P.e (c k)).xRep 0 with hx
  have hOneLeAlgebraMap : ∀ k, σ (x k) = x (k + 1) := fun k => by
    simp only [hx]
    rw [← weierstrassCurveAffine σ, hM (c k), hcs k]
  set D : L := algebraMap F L W.Δ with denInProof_12
  have hAlgEquivIdentity : σ D = D := AlgEquiv.commutes σ W.Δ
  have hD : D ≠ 0 := (map_ne_zero _).2 hΔ
  set s : ℕ → L := fun k => x (k + 1) - x k with hs
  have sizedInProof_31 : ∀ k, σ (s k) = s (k + 1) := fun k => by
    simp only [hs, map_sub, hOneLeAlgebraMap]
  have hd : ∀ k, w.valuation L (s k ^ 12 / D ^ 2) = 1 := fun k =>
    valuationEqOne_24 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hΔ hp hζ P hwv hValuationEqOne_2 hvImpl
      (c (k + 1)) (c k) (hc0 _) (hc0 _) (hNeInProof k) (hne' k)
  have hs0 : ∀ k, s k ≠ 0 := by
    intro k h
    have h' := hd k
    rw [h] at h'
    simp at h'
  set ρ : ℕ → L := fun k => s (k + 1) / s k with hρ
  have hNormBound_2 : ∀ k, σ (ρ k) = ρ (k + 1) := fun k => by
    simp only [hρ, map_div₀, sizedInProof_31]
  have valuationInProof_90 : ∀ k, w.valuation L (ρ k) = 1 := by
    intro k
    have h : w.valuation L (ρ k) ^ 12 = 1 := by
      have he : ρ k ^ 12 = (s (k + 1) ^ 12 / D ^ 2) / (s k ^ 12 / D ^ 2) := by
        simp only [hρ]
        field_simp [hs0 k, hD]
      rw [← map_pow, he, map_div₀, hd, hd, div_one]
    rcases lt_trichotomy (w.valuation L (ρ k)) 1 with hl | he | hg
    · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
    · exact he
    · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'
  let A := (w.valuation L).valuationSubring
  let R : ℕ → A := fun k => ⟨ρ k, (valuationInProof_90 k).le⟩
  have hR : ∀ k, IsLocalRing.residue A (R (k + 1)) = IsLocalRing.residue A (R k) := by
    intro k
    rw [isLocalRingIffValuation_4]
    have h := hσ (ρ k) (valuationInProof_90 k).le
    rw [hNormBound_2] at h
    exact h
  set r := IsLocalRing.residue A (R 0) with hr
  have houseCoeff : ∀ k, IsLocalRing.residue A (R k) = r := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hR, ih]
  let E : ℕ → A := fun k => ⟨s k ^ 12 / D ^ 2, (hd k).le⟩
  have hE : IsLocalRing.residue A (E 1) = IsLocalRing.residue A (E 0) := by
    rw [isLocalRingIffValuation_4]
    have h := hσ _ (hd 0).le
    rw [map_div₀, map_pow, map_pow, sizedInProof_31, hAlgEquivIdentity] at h
    exact h
  have hE0 : IsLocalRing.residue A (E 0) ≠ 0 := by
    rw [Ne, isLocalRingIffValuation_5]
    exact (hd 0).not_lt
  have hRE : R 0 ^ 12 * E 0 = E 1 := by
    apply Subtype.ext
    push_cast
    simp only [R, E, hρ]
    field_simp [hs0 0, hD]
  have detFinThree_14 : r ^ 12 = 1 := by
    apply mul_right_cancel₀ hE0
    rw [one_mul, hr, ← map_pow, ← map_mul, hRE, hE]
  have hT : ∀ k, ((∏ j ∈ Finset.range k, R j : A) : L) = s k / s 0 := by
    intro k
    induction k with
    | zero => simp [hs0 0]
    | succ k ih =>
      rw [Finset.prod_range_succ, MulMemClass.coe_mul, ih]
      simp only [R, hρ]
      field_simp [hs0 0, hs0 k]
  have hsum : ∑ k ∈ Finset.range p, (∏ j ∈ Finset.range k, R j) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp_rw [hT]
    rw [← Finset.sum_div, Finset.sum_range_sub (f := x), hx]
    simp only [hcp, sub_self, zero_div]
    rfl
  have hgeom : ∑ k ∈ Finset.range p, r ^ k = 0 := by
    have h := congrArg (IsLocalRing.residue A) hsum
    simpa only [map_sum, map_prod, houseCoeff, Finset.prod_const, Finset.card_range, map_zero] using h
  have mulRingNorm : ((p : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    have hpvImpl := asIdealNotMem_3 hpp.ne_zero hValuationEqOne_2
    have hAevalEqPow : (p : 𝓞 L) ∉ w.asIdeal := by
      intro h
      apply hpvImpl
      rw [← hwv, Ideal.mem_comap, map_natCast]
      exact h
    have hValuationEqBy_12 : ¬ w.valuation L (p : L) < 1 := by
      intro h
      apply hAevalEqPow
      rw [← w.valuation_lt_one_iff_mem (K := L)]
      simpa using h
    rw [← map_natCast (IsLocalRing.residue A), Ne, isLocalRingIffValuation_5]
    push_cast
    exact hValuationEqBy_12
  have coprimeInProof_18 : Nat.Coprime p 12 := hpp.coprime_iff_not_dvd.2 fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  exact geomSumMulZeroMul coprimeInProof_18 mulRingNorm detFinThree_14 hgeom

end Corollaries
