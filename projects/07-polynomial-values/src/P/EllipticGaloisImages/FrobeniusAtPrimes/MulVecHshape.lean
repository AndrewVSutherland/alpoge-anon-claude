module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ZModNePeriodPair
public import P.EllipticGaloisImages.FrobeniusAtPrimes.DetEqNullCondition
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PeriodPairIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MulVecMatrix2
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ExistsMatrixNullCondition
public import P.EllipticGaloisImages.FrobeniusAtPrimes.Corollaries
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MulVecHshape2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma nullCondition_5 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : NullCondition g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have himImpl := congrArg Complex.im h0
    have hreImpl := congrArg Complex.re h0
    simp at himImpl hreImpl
    have hc : g 1 0 = 0 := by
      rcases himImpl with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hreImpl
    have hdetImpl := g.2
    rw [Matrix.det_fin_two] at hdetImpl
    simp [hc, hd] at hdetImpl
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma nullCondition_2 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : NullCondition X τ σ)
    (hY : NullCondition Y σ ρ) : NullCondition (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma nullConditionMatrix (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : NullCondition A τ τ) : NullCondition (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  nullCondition_2 (nullCondition_2 (nullCondition_5 g⁻¹ (inv_smul_smul g τ)) h) (nullCondition_5 g rfl)

variable {F : Type} [Field F] [NumberField F]

private lemma valuationLtOne_53 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : vAdd v x = 1) : v.valuation F x < 1 := by
  unfold vAdd at h
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    rw [h0, WithZero.log_zero] at h
    simp at h
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = -1 by omega,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma valuationEqOne_25 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : vAdd v x = 0) : v.valuation F x = 1 := by
  unfold vAdd at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma vAddEqZero_3 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : vAdd q x = 0) :
    vAdd w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold vAdd
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, valuationEqOne_25 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma asIdealIdentity_4 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma asIdealEqIdeal {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, vAdd q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have hvImpl : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [vAdd, hvImpl], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, hvImpl]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
private lemma mulVecMatrix_3 (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, CorollariesCondition_2 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (algebraMapInProof_164 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = zModStdAddChar p)
    (hcmImpl : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → NullCondition A τ₀ τ₀ →
      (∃ x : M, ιM x = modularFormDiscriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (ϖ : K) (hϖ : vAdd q ϖ = 1) (valuationAlgebraMap_7 : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1)
    (hj : jInv W ≠ 0 ∧ jInv W ≠ 1728 ∧ vAdd q (jInv W) = 0 ∧ vAdd q (jInv W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAtImpl l w σ) (matrixInProof_968 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hWeierstrassCurveEqW : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (matrixInProof_968.mulVec v)) :
    ∃ (τ₀ : ℍ) (A' : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A'.det = l ∧ NullCondition A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = matrixInProof_968 ∧ ιM j₀ = modularFormDiscriminant τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L (jInv W)) - j₀) ^ 2) ≤
        w'.valuation M (algebraMap L M (algebraMap K L ϖ)) ∧
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
        ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀ ∧
        w'.valuation M (algebraMap L M (xRepAlgebraMap k p W (e v)) - x) < 1 := by
  obtain ⟨τ₀, A, j₀, hA, hArithmeticActionMemA, hMulLeAdd, hclImpl⟩ := detEqNullCondition hT ι l hl hLBound ιM algebraMapInProof_164
    (fun τ₀ A h₁ h₂ => (hcmImpl τ₀ A h₁ h₂).1) q hq w hw w' hw' ϖ hϖ (jInv W)
    (Or.inr (Or.inr ⟨hj.2.2.1, hj.2.2.2⟩))
  have aevalInProof_80 : w'.valuation M (algebraMap L M (algebraMap K L (jInv W)) - j₀) < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h2 : 1 ≤ w'.valuation M ((algebraMap L M (algebraMap K L (jInv W)) - j₀) ^ 2) := by
      rw [map_pow]
      exact one_le_pow₀ h
    exact lt_irrefl _ ((h2.trans hclImpl).trans_lt valuationAlgebraMap_7)
  have hjqImpl : q.valuation K (jInv W) ≤ 1 := (valuationEqOne_25 hj.1 hj.2.2.1).le
  obtain ⟨g, hg⟩ := periodPairIdentity_4 hT ι p W e he τ hτ hΔ l hl hLBound hlpImpl ιM algebraMapInProof_164 hζ
    (fun τ₀ A h₁ h₂ => (hcmImpl τ₀ A h₁ h₂).2) q hq w hw w' hw' hjqImpl τ₀ A hA hArithmeticActionMemA j₀ hMulLeAdd aevalInProof_80
  have hA₁ : (g.1 * (A * (g⁻¹).1)).det = l := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA, one_mul, mul_one]
  have hj₁ : ιM j₀ = modularFormDiscriminant (g • τ₀) := hMulLeAdd.trans ((hT.prodEqCard.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩)
  obtain ⟨A', hInstF_2, hInstF, hInstF_3⟩ := mulVecMatrix hT ι p hp W e he τ hτ hΔ l hl
    hLBound hlpImpl ιM algebraMapInProof_164 q hq w hw w' hw' hj σ hσ matrixInProof_968 hWeierstrassCurveEqW (g • τ₀) _ hA₁ (nullConditionMatrix g hArithmeticActionMemA) j₀ hj₁ aevalInProof_80 hg
  exact ⟨g • τ₀, A', j₀, hInstF_2, hInstF, hInstF_3, hj₁, hclImpl, hg⟩

private lemma zModDistinct_9 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hlpImpl : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} {τ₀ : ℍ} (hA : A.det = l) (hArithmeticActionMemA : NullCondition A τ₀ τ₀) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro hs
  have h01Impl : ((A 0 1 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 0) 1
  have h10Impl : ((A 1 0 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 1) 0
  have h00Impl : ((A 0 0 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 0) 0
  have h11Impl : ((A 1 1 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 1) 1
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h01Impl
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h10Impl
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).1
    (by push_cast; rw [h00Impl, h11Impl, sub_self])
  rw [Matrix.det_fin_two] at hA
  obtain ⟨-, h⟩ := hArithmeticActionMemA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hy := τ₀.im_pos
  have hreImpl : (a : ℝ) * τ₀.re + b = (c * τ₀.re + d) * τ₀.re - c * τ₀.im ^ 2 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have himImpl : ((a : ℝ) - d - 2 * c * τ₀.re) * τ₀.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have sumBound : (a : ℝ) - d = 2 * c * τ₀.re := by
    have := (mul_eq_zero.1 himImpl).resolve_right hy.ne'
    linarith
  have hD : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) = -4 * c ^ 2 * τ₀.im ^ 2 := by
    push_cast
    linear_combination (4 * (c : ℝ)) * hreImpl + ((a : ℝ) - d - 2 * c * τ₀.re) * sumBound
  have hDle : (a - d) ^ 2 + 4 * b * c ≤ 0 := by
    have : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) ≤ 0 := by
      rw [hD]
      nlinarith [sq_nonneg (c : ℝ), sq_nonneg τ₀.im]
    exact_mod_cast this
  have hAevalEqBy_7 : -4 * (l : ℤ) ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a + d)]
  have hValueEqZero_19 : (a - d) ^ 2 + 4 * b * c = (p : ℤ) ^ 2 * (u ^ 2 + 4 * b' * c') := by
    rw [hu, hb', hc']
    ring
  have hModLtIdentity : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hlpImpl
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have hk0Impl : u ^ 2 + 4 * b' * c' = 0 := by
    rw [hValueEqZero_19] at hDle hAevalEqBy_7
    have h1 : u ^ 2 + 4 * b' * c' ≤ 0 := by
      by_contra hk
      nlinarith [not_le.1 hk]
    have h2 : -1 < u ^ 2 + 4 * b' * c' := by
      by_contra hk
      nlinarith [not_lt.1 hk]
    omega
  have hD0 : ((a - d) ^ 2 + 4 * b * c : ℤ) = 0 := by rw [hValueEqZero_19, hk0Impl, mul_zero]
  have hc0 : c = 0 := by
    have h0 : (-4 * (c : ℝ) ^ 2 * τ₀.im ^ 2) = 0 := by rw [← hD, hD0, Int.cast_zero]
    have : (c : ℝ) = 0 := by
      have hy2 : τ₀.im ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      have : (c : ℝ) ^ 2 = 0 := by
        have := mul_eq_zero.1 h0
        rcases this with h | h
        · have := mul_eq_zero.1 h
          rcases this with h | h
          · norm_num at h
          · exact h
        · exact absurd h hy2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact_mod_cast this
  have hAIdentity_4 : a = d := by
    have : (a : ℝ) = d := by rw [hc0] at sumBound; push_cast at sumBound; linarith
    exact_mod_cast this
  have hb0Impl : b = 0 := by
    have : (b : ℝ) = 0 := by rw [hc0, hAIdentity_4] at hreImpl; push_cast at hreImpl; linarith
    exact_mod_cast this
  rw [hc0, hb0Impl, hAIdentity_4] at hA
  have h2 : (d.natAbs ^ 2 : ℕ) = l := by
    have := congrArg Int.natAbs hA
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [sq]
    exact this
  exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)

open Classical in
theorem mulVecZMod (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, CorollariesCondition_2 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p) (realInProof_36 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ))
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (hj : jInv W ≠ 0 ∧ jInv W ≠ 1728 ∧ vAdd q (jInv W) = 0 ∧ vAdd q (jInv W - 1728) = 0)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAtImpl l w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (M.mulVec v)) :
    ∀ s : ZMod p, M ≠ s • 1 := by
  intro s hs
  obtain ⟨Mf, instF, hInstFInstA, instA, ιM, algebraMapInProof_164, hζ, hcmImpl⟩ := zModNePeriodPair hT ι p l hl
  obtain ⟨w', hw'⟩ := asIdealIdentity_4 (M := Mf) w
  obtain ⟨ϖ, hϖ, valuationAlgebraMap_7⟩ := asIdealEqIdeal q w hw w' hw'
  obtain ⟨τ₀, A', j₀, hdetImpl, hcar, hmapImpl, -⟩ := mulVecMatrix_3 hT ι p hp W hΔ e he τ hτ l hl
    hLBound hlpImpl ιM algebraMapInProof_164 hζ hcmImpl q hq w hw w' hw' ϖ hϖ valuationAlgebraMap_7 hj σ hσ M hM
  have hplImpl : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      _ = p := Real.rpow_one _
  have hLtOfLeOfNeIdentity : 3 * l < p := by exact_mod_cast realInProof_36.trans_le hplImpl
  have hMulEqDivLeOne : 4 * l < p ^ 2 := by nlinarith
  exact zModDistinct_9 hl hMulEqDivLeOne hdetImpl hcar s (hmapImpl.trans hs)

open Classical in
theorem mulVecHshape (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, CorollariesCondition_2 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (hOneBound_25 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p)
    (realInProof_36 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ vAdd q (jInv (W i)) = 0 ∧ vAdd q (jInv (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAtImpl l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (hshapeImpl : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    NumberFieldMatrixCondition_2 p A N ρ (algebraMap K L (jInv (W 0))) (algebraMap K L (jInv (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  by_cases hs : ∃ i, jInv (W i) = 0 ∨ jInv (W i) = 1728
  · exact mulVecHshape_2 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hOneBound_25 l hl
      hLBound hlpImpl realInProof_36 q hq hj w hw hs σ hσ M hM hshapeImpl
  have hgen : ∀ i, jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ vAdd q (jInv (W i)) = 0 ∧
      vAdd q (jInv (W i) - 1728) = 0 := by
    intro i
    have hi : jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 := by
      refine ⟨fun h => hs ⟨i, Or.inl h⟩, fun h => hs ⟨i, Or.inr h⟩⟩
    rcases hj i with h | h | h
    · exact absurd h.1 hi.1
    · exact absurd h.1 hi.2
    · exact h
  obtain ⟨Mf, instF, hInstFInstA, instA, ιM, algebraMapInProof_164, hζ, hcmImpl⟩ := zModNePeriodPair hT ι p l hl
  obtain ⟨w', hw'⟩ := asIdealIdentity_4 (M := Mf) w
  obtain ⟨ϖ, hϖ, valuationAlgebraMap_7⟩ := asIdealEqIdeal q w hw w' hw'
  have hK₀ : ∀ k : ℕ, k ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) :=
    fun k hk => (Nat.le_floor_iff (by positivity)).1 hk
  have hSphereMembership : (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤
      vAdd w ρ := by
    rcases hshapeImpl with h | ⟨hW, hLe_54, hx, a, c, J, hAlgebraMapEqBy_7, hHW_3, hJ0Impl, hJcImpl⟩
    · have hCoeffInProof_9 := fun i => mulVecMatrix_3 hT ι p hp (W i) (hΔ i) (e i) (he i) (τ i) (hτ i)
        l hl hLBound hlpImpl ιM algebraMapInProof_164 hζ hcmImpl q hq w hw w' hw' ϖ hϖ valuationAlgebraMap_7 (hgen i) σ hσ (M i) (hM i)
      choose τ₀ A' j₀ hdetImpl hcar hmapImpl hMulLeAdd hclImpl hmt using hCoeffInProof_9
      obtain ⟨X₀, hValuationIdentity_3, naturalInProof_53⟩ := existsMatrixNullCondition hT p l hl realInProof_36 (τ₀ 0) (τ₀ 1) (A' 0) (A' 1)
        (hdetImpl 0) (hdetImpl 1) (hcar 0) (hcar 1) ψ (hψ ▸ ht) (Or.inl (by rw [hmapImpl 0, hmapImpl 1]; exact h))
      exact corollariesInProof_112 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hOneBound_25 l hl hLBound hlpImpl ιM algebraMapInProof_164 hζ hcmImpl
        q hq w hw w' hw' ϖ hϖ hgen τ₀ A' hdetImpl hcar j₀ hMulLeAdd hclImpl hmt X₀ hValuationIdentity_3 _
        (fun k hk1Impl hk => naturalInProof_53 k hk1Impl (hK₀ k hk))
    · obtain ⟨τ₀, A', j₀, hdetImpl, hcar, hmapImpl, hMulLeAdd, hclImpl, hmt⟩ := mulVecMatrix_3 hT ι p hp (W 0)
        (hΔ 0) (e 0) (he 0) (τ 0) (hτ 0) l hl hLBound hlpImpl ιM algebraMapInProof_164 hζ hcmImpl q hq w hw w' hw' ϖ hϖ valuationAlgebraMap_7 (hgen 0)
        σ hσ (M 0) (hM 0)
      obtain ⟨X₀, hValuationIdentity_3, naturalInProof_53⟩ := existsMatrixNullCondition hT p l hl realInProof_36 τ₀ τ₀ A' A' hdetImpl hdetImpl hcar hcar ψ
        (hψ ▸ ht) (Or.inr ⟨rfl, rfl, a, c, J, hAlgebraMapEqBy_7, hHW_3, hJ0Impl, by rw [hmapImpl]; exact hJcImpl⟩)
      have hwv : ∀ (k : Fin 3) v, xRepAlgebraMap k p (W 1) (e 1 v) = xRepAlgebraMap k p (W 0) (e 0 v) := by
        intro k v
        simp only [xRepAlgebraMap, ← hx v, hW]
      refine corollariesInProof_112 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hOneBound_25 l hl hLBound hlpImpl ιM algebraMapInProof_164 hζ hcmImpl
        q hq w hw w' hw' ϖ hϖ hgen (fun _ => τ₀) (fun _ => A') (fun _ => hdetImpl) (fun _ => hcar)
        (fun _ => j₀) (fun _ => hMulLeAdd) ?_ ?_ X₀ hValuationIdentity_3 _ (fun k hk1Impl hk => naturalInProof_53 k hk1Impl (hK₀ k hk))
      · refine Fin.forall_fin_two.2 ⟨hclImpl, ?_⟩
        simpa only [hW] using hclImpl
      · refine Fin.forall_fin_two.2 ⟨hmt, fun k v hvImpl => ?_⟩
        rw [hwv]
        exact hmt k v hvImpl
  unfold NumberFieldMatrixCondition_2 minVAdd
  rw [vAddEqZero_3 q w hw (hgen 0).2.2.1, vAddEqZero_3 q w hw (hgen 1).2.2.1]
  simp only [Int.cast_zero, min_self, add_zero, mul_zero, zero_add]
  convert hSphereMembership using 1
  ring

end Corollaries
