module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ZModStrictBound
public import P.EllipticGaloisImages.FrobeniusAtPrimes.XRepAlgebraMap
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationEqOne
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationLeOne

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private lemma weierstrassCurveAffine {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

private lemma nNeValuation_2 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : L, w'.valuation M (algebraMap L M y) = w.valuation L y ^ n := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot,
    fun y => (HeightOneSpectrum.valuation_liesOver M w w' y).symm⟩

private lemma subLtOne_5 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma powLtOne_4 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b : M}
    (ha : v a ≤ 1) (hab : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  have hb : v b ≤ 1 := by
    rw [show b = a - (a - b) by ring]
    exact (v.map_sub a (a - b)).trans (max_le ha hab.le)
  rw [← (Commute.all a b).geom_sum₂_mul, map_mul, mul_comm]
  refine mul_lt_one_of_lt_of_le hab ?_
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

private lemma mulVecNeZero {p : ℕ} [Fact p.Prime] {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) : B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact hvImpl ((smul_eq_zero.1 this).resolve_left hB)

private lemma nullCondition_14 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : NullCondition X τ τ) :
    NullCondition (-X) τ τ := by
  refine ⟨by simpa [Matrix.det_neg] using h.1, ?_⟩
  simp only [Matrix.neg_apply, Int.cast_neg]
  linear_combination -h.2

private lemma nullConditionAdjugate_2 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : NullCondition X τ τ) :
    NullCondition X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma valuationEqOne_54 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {x : F} (hx : x ≠ 0) (h : vAdd v x = 0) : v.valuation F x = 1 := by
  have hNeInProof : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold vAdd at h
  rw [← WithZero.exp_log hNeInProof, neg_eq_zero.1 h, WithZero.exp_zero]

private lemma oneIdentity_229 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ)))
    {a b : M} (ha : v a = 1) (hab : v (a - b) < 1) : v b = 1 := by
  rw [show b = a - (a - b) by ring, Valuation.map_sub_eq_of_lt_left v (by rw [ha]; exact hab), ha]

open Classical in
private theorem mulVecMatrix_4 (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAtImpl l w σ) (matrixInProof_968 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hWeierstrassCurveEqW : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (matrixInProof_968.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hArithmeticActionMemA : NullCondition A τ₀ τ₀)
    (X : (Fin 2 → ZMod p) → M)
    (hNeInProof_23 : ∀ v, v ≠ 0 → ιM (X v) = corollariesInProof_2 0 p * periodPair_2 0 p v τ₀)
    (hXY : ∀ v, v ≠ 0 → w'.valuation M (algebraMap L M (xRepAlgebraMap 0 p W (e v)) - X v) < 1)
    (hint : ∀ v, v ≠ 0 → w'.valuation M (X v) ≤ 1)
    (hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w'.valuation M (X a - X b) = 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ NullCondition A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = matrixInProof_968 := by
  classical
  set Y : (Fin 2 → ZMod p) → L := fun v => xRepAlgebraMap 0 p W (e v) with hY
  set v' := w'.valuation M
  obtain ⟨n, hn, hvalImpl⟩ := nNeValuation_2 hw'
  have hValuationEqBy_20 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hMem_20 : ∀ v, σ (Y v) = Y (matrixInProof_968.mulVec v) := by
    intro v
    simp only [hY, ← hWeierstrassCurveEqW v, xRepAlgebraMap, weierstrassCurveAffine, map_mul, map_div₀, map_add, map_natCast,
      map_ofNat, AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]
  have hNeInProof : ∀ v, v ≠ 0 → matrixInProof_968.mulVec v ≠ 0 := by
    intro v hvImpl h
    have h1 := hWeierstrassCurveEqW v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[K] L))
      (by rw [h1, map_zero])
    exact hvImpl (he (by rw [h2, map_zero]))
  have isIntegralInProof_184 : ∀ v, v ≠ 0 → v' (X (matrixInProof_968.mulVec v) - X v ^ l) < 1 := by
    intro v hvImpl
    have hAlgebraMapEqBy_12 : v' (algebraMap L M (Y v)) ≤ 1 := by
      rw [show algebraMap L M (Y v) = (algebraMap L M (Y v) - X v) + X v by ring]
      exact (v'.map_add _ _).trans (max_le (hXY v hvImpl).le (hint v hvImpl))
    have hL : w.valuation L (Y (matrixInProof_968.mulVec v) - Y v ^ l) < 1 := by
      rw [← hMem_20 v]
      refine hσ _ ?_
      have h0 := hAlgebraMapEqBy_12
      rw [hvalImpl, pow_le_one_iff hn] at h0
      exact h0
    have hM : v' (algebraMap L M (Y (matrixInProof_968.mulVec v)) - algebraMap L M (Y v) ^ l) < 1 := by
      rw [← map_pow, ← map_sub, hvalImpl, pow_lt_one_iff hn]
      exact hL
    have h1 : v' (X (matrixInProof_968.mulVec v) - algebraMap L M (Y (matrixInProof_968.mulVec v))) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hXY _ (hNeInProof v hvImpl)
    exact subLtOne_5 v' (subLtOne_5 v' h1 hM)
      (powLtOne_4 v' hAlgebraMapEqBy_12 (hXY v hvImpl) l)
  have hAIdentity_5 : ∀ a b, a ≠ 0 → b ≠ 0 → v' (X a - X b) < 1 → a = b ∨ a = -b := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    exact absurd (hsep a b ha hb hcon.1 hcon.2) hab.ne
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have hLogEqLogNonneg_18 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hlpImpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have hMatrixIdentity_12 : B.det = l := by
    rw [hB, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det, hA]
    simp
  have hBDistinct : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v hvImpl =>
    mulVecNeZero (hMatrixIdentity_12 ▸ hLogEqLogNonneg_18) hvImpl
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have hSpecialLinearGroupIdentity : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      (-Z).map ((↑) : ℤ → ZMod p) = -Z.map ((↑) : ℤ → ZMod p) := fun Z =>
    (Int.castRingHom (ZMod p)).mapMatrix.map_neg Z
  rcases zModStrictBound_3 hT ιM p l hl hLBound hlpImpl w' hValuationEqBy_20 τ₀ A hA hArithmeticActionMemA 0 X hNeInProof_23 with h1 | h2
  ·
    have hptImpl : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        matrixInProof_968.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hc : v' (X (matrixInProof_968.mulVec a) - X (B.mulVec a)) < 1 := by
        have h3 := h1 a ha
        rw [Valuation.map_sub_swap] at h3
        exact subLtOne_5 v' (isIntegralInProof_184 a ha) h3
      rcases hAIdentity_5 _ _ (hNeInProof a ha) (hBDistinct a ha) hc with h | h
      · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ matrixInProof_968 B hp hμ hptImpl
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A, hA, hArithmeticActionMemA, by rw [hMU, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hMU
      refine ⟨-A, by simp [Matrix.det_neg, hA], nullCondition_14 hArithmeticActionMemA, ?_⟩
      rw [hSpecialLinearGroupIdentity, hMU, neg_one_mul]
  ·
    have hptImpl : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (matrixInProof_968 * B).mulVec a = U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero hLogEqLogNonneg_18 ha
      have hc : v' (X (matrixInProof_968.mulVec (B.mulVec a)) - X ((l : ZMod p) • a)) < 1 :=
        subLtOne_5 v' (isIntegralInProof_184 _ (hBDistinct a ha)) (h2 a ha)
      rw [← Matrix.mulVec_mulVec]
      rcases hAIdentity_5 _ _ (hNeInProof _ (hBDistinct a ha)) hla hc with h | h
      · exact ⟨1, by simp, by rw [h, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
      · exact ⟨-1, by simp, by
          rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ (matrixInProof_968 * B) _ hp hμ hptImpl
    have hcancelImpl : matrixInProof_968 = U * B.adjugate := by
      have h3 : (l : ZMod p) • matrixInProof_968 = (l : ZMod p) • (U * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hMU
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hMatrixIdentity_12, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ hLogEqLogNonneg_18 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, show ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
        Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z from fun _ => rfl,
        RingHom.map_adjugate]
      rfl
    have hDetEqAdjugate : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A.adjugate, hDetEqAdjugate, nullConditionAdjugate_2 hArithmeticActionMemA, by rw [hadj, hcancelImpl, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hcancelImpl
      refine ⟨-A.adjugate, by simp [Matrix.det_neg, hDetEqAdjugate], nullCondition_14 (nullConditionAdjugate_2 hArithmeticActionMemA), ?_⟩
      rw [hSpecialLinearGroupIdentity, hadj, hcancelImpl, neg_one_mul]

open Classical in
theorem mulVecMatrix (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, CorollariesCondition_2 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (algebraMapInProof_164 : ιM.comp (algebraMap L M) = ι) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (hj : jInv W ≠ 0 ∧ jInv W ≠ 1728 ∧ vAdd q (jInv W) = 0 ∧ vAdd q (jInv W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAtImpl l w σ) (matrixInProof_968 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hWeierstrassCurveEqW : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (matrixInProof_968.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hArithmeticActionMemA : NullCondition A τ₀ τ₀) (j₀ : M)
    (hMulLeAdd : ιM j₀ = modularFormDiscriminant τ₀) (aevalInProof_80 : w'.valuation M (algebraMap L M (algebraMap K L (jInv W)) - j₀) < 1)
    (hmatchImpl : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀ ∧
      w'.valuation M (algebraMap L M (xRepAlgebraMap k p W (e v)) - x) < 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ NullCondition A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = matrixInProof_968 := by
  have hValueNonneg_41 : 7 ≤ p := by omega
  set X : (Fin 2 → ZMod p) → M := fun v =>
    if h : v = 0 then 0 else Classical.choose (hmatchImpl 0 v h) with hX
  have hNeInProof_23 : ∀ v, v ≠ 0 → ιM (X v) = corollariesInProof_2 0 p * periodPair_2 0 p v τ₀ := fun v hvImpl => by
    simp only [hX, hvImpl, dite_false]
    exact (Classical.choose_spec (hmatchImpl 0 v hvImpl)).1
  have hXY : ∀ v, v ≠ 0 →
      w'.valuation M (algebraMap L M (xRepAlgebraMap 0 p W (e v)) - X v) < 1 := fun v hvImpl => by
    simp only [hX, hvImpl, dite_false]
    exact (Classical.choose_spec (hmatchImpl 0 v hvImpl)).2
  obtain ⟨n₁, hn₁, hval₁⟩ := nNeValuation_2 hw
  obtain ⟨n₂, hn₂, hval₂⟩ := nNeValuation_2 hw'
  have hunit : ∀ x : K, x ≠ 0 → vAdd q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := fun x hx h => by
    rw [hval₂, hval₁, valuationEqOne_54 hx h, one_pow, one_pow]
  have hValuationIdentity_14 : w'.valuation M j₀ = 1 :=
    oneIdentity_229 _ (hunit _ hj.1 hj.2.2.1) aevalInProof_80
  have valuationInProof_100 : w'.valuation M (j₀ - 1728) = 1 := by
    refine oneIdentity_229 _ (hunit _ (sub_ne_zero.2 hj.2.1) hj.2.2.2) ?_
    simpa [map_sub, map_ofNat, sub_sub_sub_cancel_right] using aevalInProof_80
  have hValuationEqBy_20 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 hlpImpl)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have h6Impl := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals first | omega | norm_num at hl
  have valuationInProof_87 : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
    intro h6Impl
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 M) h
    push_cast at h' h6Impl
    have h1 : (1 : 𝓞 M) ∈ w'.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ hValuationEqBy_20) (Ideal.mul_mem_right _ _ h6Impl)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact mulVecMatrix_4 hT p hValueNonneg_41 W e he.1 l hl hLBound hlpImpl ιM q hq w hw w' hw' σ hσ matrixInProof_968 hWeierstrassCurveEqW
    τ₀ A hA hArithmeticActionMemA X hNeInProof_23 hXY
    (fun v hvImpl => valuationLeOne_13 hT ιM p w' hl τ₀ A hA hArithmeticActionMemA 0 v hvImpl (X v) (hNeInProof_23 v hvImpl))
    (fun a b ha hb hab hab' =>
      valuationEqOne_30 hT ιM p hValueNonneg_41 w' valuationInProof_87 τ₀ j₀ hMulLeAdd hValuationIdentity_14 valuationInProof_100 X hNeInProof_23 a b ha hb hab hab')

end Corollaries
