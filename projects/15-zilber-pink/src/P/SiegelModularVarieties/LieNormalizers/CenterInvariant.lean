import P.SiegelModularVarieties.LieNormalizers.HNDvd
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem matrixIdentity_233 {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • matrixInProof_8 A)ᵀ * matrixInProof_8 Ω * ((D : ℂ)⁻¹ • matrixInProof_8 A) = matrixInProof_8 Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← matrixIdentity_75, ← map_mul, ← map_mul, hA, matrixIdentity_106,
    smul_smul, smul_smul]
  convert one_smul ℂ (matrixInProof_8 Ω); push_cast; field_simp
theorem fromBlocksEqNorm (h : SubfieldWittVectorCondition Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * matrixInProof_8 Ω * a = matrixInProof_8 Ω) :
    (-(matrixInProof_8 Ω * aᵀ * matrixInProof_8 Ω)) * a = 1 ∧ a * (-(matrixInProof_8 Ω * aᵀ * matrixInProof_8 Ω)) = 1 := by
  have : (-(matrixInProof_8 Ω * aᵀ * matrixInProof_8 Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (matrixInProof_8 Ω), mul_assoc (matrixInProof_8 Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem injectiveMatrix_9 {A B : Matrix ι ι ℤ} (h : matrixInProof_8 A = matrixInProof_8 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem centerInvariant {χ₁ χ₂ centerInvariantMatrix_3 centerInvariantMatrix_4 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' centerInvariantMatrix : Matrix ι ι ℝ} {carrierInProof_14 hOneNeZero centerInvariantMatrix_2 carrierInProof_37 : (ι → ℂ) → ℂ}
    {u₁ lamSubmodule : ℕ → Matrix ι ι ℤ} (D₁ : BaseRedAlgebraMapOnFunData Ω χ₁ J₁ carrierInProof_14) (D₂ : BaseRedAlgebraMapOnFunData Ω χ₂ J₂ hOneNeZero) (D₁' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_3 J₁' centerInvariantMatrix_2)
    (D₂' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_4 centerInvariantMatrix carrierInProof_37) (h₁ : MatrixExpSymHNData Ω σ carrierInProof_14 centerInvariantMatrix_2 u₁) (h₂ : MatrixExpSymHNData Ω σ hOneNeZero carrierInProof_37 lamSubmodule)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hJImpl : matrixInProof_6 A * J₁ = J₂ * matrixInProof_6 A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → expSym N (lamSubmodule N * A) (B * u₁ N)) ∧
      matrixInProof_6 B * J₁' = centerInvariantMatrix * matrixInProof_6 B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := matrixIdentity_233 hD hA
  set a := (D : ℂ)⁻¹ • matrixInProof_8 A with sumBound
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨i1Impl, i2Impl⟩ := fromBlocksEqNorm hF ha
  have hMatrixIdentity_116 : -(matrixInProof_8 Ω * aᵀ * matrixInProof_8 Ω) = (D : ℂ)⁻¹ • matrixInProof_8 A' := by
    simp [sumBound, hA', matrixIdentity_75]
  rw [hMatrixIdentity_116] at i1Impl i2Impl
  have hIntegrableGtMul_2 : A * A' = ((D : ℤ) ^ 2) • 1 := injectiveMatrix_9 (by
    rw [map_mul, matrixIdentity_106, map_one, ← i2Impl, sumBound, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • matrixInProof_8 A' with matrixInProof_997
  have ha' : a'ᵀ * matrixInProof_8 Ω * a' = matrixInProof_8 Ω := by
    calc a'ᵀ * matrixInProof_8 Ω * a' = (a * a')ᵀ * matrixInProof_8 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [i2Impl]; simp
  have hInrEqEval : a * matrixInProof_12 J₁ = matrixInProof_12 J₂ * a := by
    rw [sumBound, smul_mul_assoc, mul_smul_comm, ← matrixIdentity_55, ← map_mul, ← map_mul, hJImpl]
  have hMulEqEqNegOfAddEqZeroLeft : a' * matrixInProof_12 J₂ = matrixInProof_12 J₁ * a' := by
    rw [← mul_one (a' * _), ← i2Impl, ← mul_assoc, mul_assoc a', ← hInrEqEval, ← mul_assoc, i1Impl, one_mul]
  have hp := D₂.proj (submoduleMembership_38 ha' hMulEqEqNegOfAddEqZeroLeft D₁.differentiableAtGtTop) (fun h => D₁.ne (funext fun y => by
      simpa [i1Impl] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ zeroLocusGt (((2 * D : ℕ) : ℤ) • m) = zeroLocusGt (A' *ᵥ m + A' *ᵥ m) := by
      rw [matrixMatrixEq_2, matrixInProof_997, mulVec_smul, smul_mulVec, smul_smul, matrixIdentity_73, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [mulVecAddStarIdentityGt ha', this, D₁.law, D₁.addEqOne, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := relIdentity_51 (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : rangeCast (a' *ᵥ x) := by rw [matrixInProof_997, smul_mulVec]; exact (hx.mul _).evalLePow hD
    convert h₁.hxMatrix D₁' hq using 2
    rw [mulVecAddStarIdentityGt ha', mulVec_mulVec, i1Impl, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.fderivIdentity D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.fderivIdentity D₂'
  obtain ⟨κ, hκ, hvImpl⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => lamSubmodule N * A * w₁ N
  have zModIdentity : ∀ N N', 0 < N' → N ∣ N' → expSym N (b N) (b N') := fun N N' h h' => subalgebraIffIdeal.2 (by
    simp only [b, map_mul, subalgebraIffIdeal.1 (h₂.zModIdentity N N' h h'), subalgebraIffIdeal.1 (m₁.zModIdentity N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ addSubgroupInProof_5 ι →
      κ * carrierInProof_37 (matrixInProof_8 (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 c3Impl t ht => by
    have hDt : (N : ℂ) • (D : ℂ) • t ∈ addSubgroupInProof_5 ι := by rw [smul_comm]; exact addSubgroupMembership_4 D ht
    have e1 := (hrel N N' c1 c2 c3Impl _ (matrixMemAddSubgroup (w₁ N') hDt)).1
    obtain ⟨v, hv', e⟩ := (subalgebraIffIdeal.2 (by simpa using (hw₁ N' c2).2) : expSym N' (u₁ N' * w₁ N') 1).matrixIdentity_175 c3Impl hDt
    rw [mulVec_mulVec _ (matrixInProof_8 (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 c3Impl _ hDt).2 v hv'] at e1
    have e2 := hvImpl N N' c2 c3Impl _ (matrixMemAddSubgroup A (matrixMemAddSubgroup (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, sumBound, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have hCoeffMemSubring := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.mvPolynomialEqSubtype zModIdentity (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (addSubgroupMembership_3 (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.normIdentity_58 (rangeCast.mul ⟨N, hN, ht⟩ _).rangeInclusion (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.evalLePow hD).evalLePow hD
      refine ⟨_, rangeCast.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : expSym n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := subalgebraIffIdeal.2 (by
        rw [map_mul, ← subalgebraIffIdeal.1 (zModIdentity n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (matrixZMod n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (matrixZMod n A), ← map_mul _ A, hIntegrableGtMul_2, matrixZModEqZMod,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, hvImpl, e⟩ := this.inlIdentity (e := 1) (N := n) (by simp) hz
      rw [matrixIdentity_106, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert hvImpl using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → expSym N (lamSubmodule N * A) (B * u₁ N) := fun N hN => subalgebraIffIdeal.2 (by
    rw [map_mul _ B, subalgebraIffIdeal.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := aEqB_39 fun N hN => subalgebraIffIdeal.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := zModEqB hN (e₁.symm.trans e₂)
    rw [subalgebraIffIdeal, map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod] at c₁ c₂
    have c₃ := congrArg (matrixZMod N) hA
    rw [map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod] at c₃ ⊢
    rw [subalgebraIffIdeal.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize matrixZMod N (u₁ N) = U at *
    generalize matrixZMod N (lamSubmodule N) = V at *
    generalize matrixZMod N (w₁ N) = W at *
    generalize matrixZMod N A = X at *
    generalize matrixZMod N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := matrixIdentity_233 hD hBs
  set β := (D : ℂ)⁻¹ • matrixInProof_8 B with hSqrtBound_3
  have hallImpl : ∀ y, κ * carrierInProof_37 (β *ᵥ y) = G y := by
    refine ContinuousDifferentiableCondition.mvPolynomialEqAeval_4 ((continuousConstDifferentiableConstGt κ).mul (by simpa using D₂'.differentiableAtGtTop.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.evalLePow hD
    have ht' := addSubgroupMembership_3 (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, hvImpl, e⟩ := (hB _ c).matrixIdentity_175 dvd_rfl ht'
    rw [hSqrtBound_3, smul_mulVec, ← mulVec_smul, e, D₂'.mapsToIdentity (matrixMemAddSubgroup _ ht') hvImpl,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have hYIdentity_2 : ∀ p q, subringIdentity Ω (matrixInProof_8 B *ᵥ (matrixInProof_12 J₁' *ᵥ p + I • p)) (matrixInProof_12 centerInvariantMatrix *ᵥ q + I • q) = 0 := fun p q => by
    refine starIdentity hF D₂'.ne (fun c y => ?_) (D₂'.differentiableAtGtTop.2 _ (matrixIdentity_714 D₂'.sq q))
    set v := (c * D) • (matrixInProof_12 J₁' *ᵥ p + I • p) with hValuationPolynomial
    have e1 : c • matrixInProof_8 B *ᵥ (matrixInProof_12 J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [hSqrtBound_3, hValuationPolynomial, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(matrixInProof_8 Ω * βᵀ * matrixInProof_8 Ω) *ᵥ y, by rw [mulVec_mulVec, (fromBlocksEqNorm hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [hValuationPolynomial, mulVec_smul, matrixIdentity_714 D₁'.sq, smul_comm]) z
    rw [← hallImpl, ← hallImpl, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, subringIdentityEqMatrix, hβ]; rfl
  have mvPowerSeriesPderiv : matrixInProof_6 Ω * matrixInProof_6 Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (matrixInProof_6 B * J₁')ᵀ * matrixInProof_6 Ω + (matrixInProof_6 B)ᵀ * (matrixInProof_6 Ω * centerInvariantMatrix) = 0 := by
    ext i j
    have := congrArg im (hYIdentity_2 (fderivEqZero (Pi.single i 1)) (fderivEqZero (Pi.single j 1)))
    rw [← matrixIdentity_55 B, mulVec_add, mulVec_smul] at this
    simp only [matrixIdentity_257, subringIdentityIdentity_7, subringIdentityIdentity_5, subringIdentityIdentity, subringIdentityIdentity_2, subringIdentity, ← matrixIdentity_55 Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, fderivEqZero, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * matrixInProof_6 Ω) h3
  simp only [mul_assoc, mvPowerSeriesPderiv, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof matrixCarrier_5 : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem matrixIdentity_619 (n : ℤ) (X : Matrix ι ι ℤ) : matrixInProof_6 (n • X) = (n : ℝ) • matrixInProof_6 X := by
  ext i j; rw [matrixIdentity_214, Matrix.smul_apply, Matrix.smul_apply, matrixIdentity_214]; simp
theorem isUnitMatrix_15 {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (matrixInProof_6 S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, matrixInProof_6, ← RingHom.map_det]; simpa using h
theorem expSymEqMatrix_2 (D₁ : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D₁' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (hJImpl : matrixInProof_6 t * J = J * matrixInProof_6 t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → expSym N (u N * (Δ • t)) (T * u N)) ∧ matrixInProof_6 T * J' = J' * matrixInProof_6 T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have aevalInProof_86 : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have countablePolynomial : matrixInProof_6 P * J = J * matrixInProof_6 P := by simp only [hP, map_add, matrixIdentity_619, map_one, add_mul, mul_add, hJImpl]; simp
  have countableAlgebraicNumbers : matrixInProof_6 Q * J = J * matrixInProof_6 Q := by simp only [hQ, map_sub, matrixIdentity_619, map_one, sub_mul, mul_sub, hJImpl]; simp
  obtain ⟨B, -, hB, hBLeSubmoduleSystem⟩ := centerInvariant D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((isUnitMatrix_15 hδ).mul_right_cancel (by
      rw [mul_assoc, ← countableAlgebraicNumbers, ← mul_assoc, mul_assoc J, ← map_mul, aevalInProof_86, matrixIdentity_619, smul_mul_assoc, mul_smul_comm, countablePolynomial]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (matrixZMod N (u N) * ((c : ZMod N) • 1 + matrixZMod N t)) =
      matrixZMod N B * matrixZMod N (u N) * ((c : ZMod N) • 1 - matrixZMod N t) := fun N hN => by
    have e1 := congrArg (matrixZMod N) aevalInProof_86
    have e2 := subalgebraIffIdeal.1 (hB N hN)
    simp only [map_mul, matrixZModEqZMod, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have hMatrixZModEqZMod : ∀ N, matrixZMod N S = ((D : ℤ) : ZMod N) • 1 + matrixZMod N B := fun N => by rw [hS, map_add, matrixZModEqZMod, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.fderivIdentity D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := aEqZero_12 fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : matrixZMod N S * (matrixZMod N (u N) * ((c : ZMod N) • 1 - matrixZMod N t)) = ((2 * c * D : ℤ) : ZMod N) • matrixZMod N (u N) := by
        rw [hMatrixZModEqZMod, add_mul, ← mul_assoc (matrixZMod N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * matrixZMod N (w N)).det) e1
      have e3Impl : (matrixZMod N S).det = 0 := by rw [matrixZMod, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, e3Impl, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => subalgebraIffIdeal.2 ?_, (isUnitMatrix_15 hΔ).mul_left_cancel ?_⟩
  · have e1 : matrixZMod N S * (matrixZMod N (u N) * matrixZMod N t) = matrixZMod N (c • (B - (D : ℤ) • 1)) * matrixZMod N (u N) := by
      have := hE N hN
      simp only [hMatrixZModEqZMod, matrixZModEqZMod, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, matrixZModEqZMod,
      matrixZModEqZMod, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : matrixInProof_6 S * J' = J' * matrixInProof_6 S := by simp only [hS, map_add, matrixIdentity_619, map_one, add_mul, mul_add, hBLeSubmoduleSystem]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, matrixIdentity_619, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      hBLeSubmoduleSystem]
theorem MatrixExpSymHNData.inlMemInr (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) : MatrixExpSymHNData (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => carrierInProof (y ∘ .inl) * carrierInProof (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, hvImpl⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.zModIdentity N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (matrixInProof_8 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = matrixInProof_8 (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, matrixIdentity_70]
    have e2 : (matrixInProof_8 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = matrixInProof_8 (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, matrixIdentity_70]
    rw [map_mul, e1, e2, hvImpl N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      hvImpl N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem expSymEqMatrix (D₁ : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D₁' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) {φ : Matrix ι ι ℤ}
    (hJImpl : matrixInProof_6 φ * J = J * matrixInProof_6 φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → expSym N (u N * (Δ • φ)) (T * u N)) ∧ matrixInProof_6 T * J' = J' * matrixInProof_6 T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, matrixInProof_6 (fromBlocks a b c d) = fromBlocks (matrixInProof_6 a) (matrixInProof_6 b) (matrixInProof_6 c) (matrixInProof_6 d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have mvPowerSeriesPderiv : matrixInProof_6 Ω * matrixInProof_6 Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * matrixInProof_6 Ω = -(matrixInProof_6 Ω * Jᵀ) := by
    have := congrArg (fun X => matrixInProof_6 Ω * X * matrixInProof_6 Ω) a1
    simp only [← mul_assoc, mvPowerSeriesPderiv, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (matrixInProof_6 Ω), mvPowerSeriesPderiv] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := expSymEqMatrix_2 D₁.inlMemInr D₁'.inlMemInr h.inlMemInr (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have b1Impl : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.equivPerm_3, mul_assoc, D₁.form.sq]
      have b2Impl : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, b1Impl, b2Impl, fromBlocks_zero]) (by
      have b1Impl : matrixInProof_6 (Ω * φᵀ * Ω) * J = J * matrixInProof_6 (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, matrixIdentity_254, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (matrixInProof_6 Ω), mul_assoc (matrixInProof_6 Ω) Jᵀ, ← transpose_mul, ← transpose_mul, hJImpl]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, b1Impl, hJImpl])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem MatrixExpSymHNData.trans {σ' : ℂ ≃+* ℂ} (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (h' : MatrixExpSymHNData Ω σ' carrierInProof matrixCarrier_5 u') :
    MatrixExpSymHNData Ω (σ.trans σ') Θ matrixCarrier_5 fun N => u' N * u N := by
  obtain ⟨κ, hκ, hvImpl⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => subalgebraIffIdeal.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, subalgebraIffIdeal.1 (h.zModIdentity N N' a b), subalgebraIffIdeal.1 (h'.zModIdentity N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, mulIdentity_220 a', Int.cast_mul, mul_div_assoc]
    · simp only [subalgebraIffIdeal, map_mul, matrixZModIdentity_24, matrixZModEqZMod, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (matrixZMod N Ω), ← mul_assoc (matrixZMod N (u' N))ᵀ, ← mul_assoc (matrixZMod N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, hvImpl N N' a b y hy, map_mul, hv' N N' a b _ (matrixMemAddSubgroup _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem matrixDistinct_9 (D₁ : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D₁' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (hJImpl : matrixInProof_6 γ * J = J' * matrixInProof_6 γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * carrierInProof (matrixInProof_8 γ *ᵥ y) := by
  have ha : (matrixInProof_8 γ)ᵀ * matrixInProof_8 Ω * matrixInProof_8 γ = matrixInProof_8 Ω := by rw [← matrixIdentity_75, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (submoduleMembership_38 ha (by rw [← matrixIdentity_55, ← map_mul, ← map_mul, hJImpl]) D₁'.differentiableAtGtTop) fun m =>
    funext fun y => by rw [mulVecAddStarIdentityGt ha, matrixIdentity_73, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (fromBlocksEqNorm D₁.form ha).2, -mul_neg] using congrFun hc ((-(matrixInProof_8 Ω * (matrixInProof_8 γ)ᵀ * matrixInProof_8 Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show carrierInProof (matrixInProof_8 γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem matrixMatrixIdentityEq_4 (D₁ : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D₁' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, rangeCast y → Θ y = κ * carrierInProof (matrixInProof_8 γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (matrixInProof_8 γ)ᵀ * matrixInProof_8 Ω * matrixInProof_8 γ = matrixInProof_8 Ω := by rw [← matrixIdentity_75, ← map_mul, ← map_mul, hγ]
  have h' := D₁.differentiableAtGtTop.1.mvPolynomialEqAeval_4 ((continuousConstDifferentiableConstGt κ).mul (by simpa using D₁'.differentiableAtGtTop.1.comp (matrixInProof_8 γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + zeroLocusGt m)
  rw [mulVec_add, matrixIdentity_73, D₁.addEqSubringIdentity_2, D₁'.addEqSubringIdentity_2, ← matrixIdentity_73, subringIdentityEqMatrix, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (valueNeZero _) (mul_right_cancel₀ hy this)).symm
theorem ringEquivGt_2 {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * carrierInProof (matrixInProof_8 γ *ᵥ y)) :
    MatrixExpSymHNData Ω (RingEquiv.refl ℂ) Θ carrierInProof fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => subalgebraIffIdeal.2 rfl, fun N _ => ⟨1, by simp, subalgebraIffIdeal.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end SiegelModularVarieties.ThetaGaloisAction
