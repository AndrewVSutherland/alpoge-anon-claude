import P.PureShimuraVarieties.SymplecticEmbeddings.Clear
import P.PureShimuraVarieties.SymplecticEmbeddings.SpectrumMemSpectrumIffIsRootCharpoly
import P.PureShimuraVarieties.SymplecticEmbeddings.ToRSubmatrix
import P.MumfordTateHeights.SymplecticBlockEmbeddings.MatrixIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction hiding matrixInProof_8 matrixInProof_6 zeroLocusGt
open W (PowLePowRightOneLeTwoCondition CardCondition)
open W.ConsInjectiveIffLinearIndependentTheory SymplecticEmbeddings
open Polynomial (aeval)
variable {g G r : ℕ} {τ τ' : Pt g} (ε : Fin G ≃ Fin g × Fin r)

theorem intermediateFieldIdentity_54 (hτ : τ ∈ pNeEval g) (y : idealMvPowerSeries_2 G → ℂ) : intermediateFieldInProof_2 (matrixIdentity_10 ε ℂ τ) y = ∏ k, intermediateFieldInProof_2 τ (isAlgClosedIsLocalRing (eeImpl ε) y k) := by
  let e : (Fin G → ℤ) ≃ (Fin r → Fin g → ℤ) := ⟨isAlgClosedIsLocalRing ε, fun n i => n (ε i).2 (ε i).1, fun n => by ext; simp [isAlgClosedIsLocalRing],
    fun n => by ext; simp [isAlgClosedIsLocalRing]⟩
  simp only [intermediateFieldInProof_2]
  rw [← (prodEqSum_11 _ fun k => summableGtTerm hτ (isAlgClosedIsLocalRing (eeImpl ε) y k)).2, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term, ← hasSumGtFactorial, sumIdentity_352 ε, matrixIdentityIdentity_26, Finset.sum_add_distrib, Finset.sum_div]
  rfl
theorem spanBoundIdentity_3 (hτ : τ ∈ pNeEval g) (M : ℕ) (c : toLexInProof G M) : spanBound M (matrixIdentity_10 ε ℂ τ) c = ∏ k, spanBound M τ (isAlgClosedIsLocalRing (eeImpl ε) c k) := by
  simp only [spanBound, inrIdentity_2, intermediateFieldIdentity_54 ε hτ]
  rfl
theorem matrixIdentityEqDiagonal {ι κ μ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [CommRing R]
    (e : μ ≃ ι × κ) (A : Matrix ι ι R) : matrixIdentity_10 e R A = fromBlocksIdentity e R (diagonal fun _ => A) := by
  ext i j
  rw [matrixIdentityIdentity_19, traceIdentity_14, diagonal_apply]
  split_ifs <;> rfl
theorem matrixIdentityEqDet (A : Pt g) : (matrixIdentity_10 ε ℂ A).det = A.det ^ r := by
  rw [detIdentity_8, det_submatrix_equiv_self, det_kronecker]
  simp

def inlGtInr (τ : Pt g) : matrixSymplecticGroup g ℂ := fromBlocks 0 τ 0 1
theorem mulEqFromBlocks_2 {X : matrixSymplecticGroup g ℂ} {W : Pt g} (h : X * matrixInProof_37 τ = matrixInProof_37 τ' * W) : X * inlGtInr τ = inlGtInr τ' * fromBlocks 0 0 0 W := by
  rw [inlGtInr, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← matrixInProof_37, h, matrixInProof_37, fromRows_mul, fromRows_zero, Matrix.mul_zero,
    ← fromRows_zero, fromCols_fromRows_eq_fromBlocks, inlGtInr, fromBlocks_multiply]
  simp
theorem matrixIdentity_1154 {X Y : matrixSymplecticGroup g ℂ} (h : X * inlGtInr τ = inlGtInr τ' * Y) : X * matrixInProof_37 τ = matrixInProof_37 τ' * Y.toBlocks₂₂ := by
  rw [inlGtInr, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← matrixInProof_37, ← fromBlocks_toBlocks Y, inlGtInr, fromBlocks_multiply,
    ← fromCols_fromRows_eq_fromBlocks, fromCols_ext_iff] at h
  rw [h.2, matrixInProof_37, fromRows_mul]
  simp
theorem matrixIdentityIdentity_32 (τ : Pt g) : matrixIdentity_10 (eeImpl ε) ℂ (inlGtInr τ) = inlGtInr (matrixIdentity_10 ε ℂ τ) := by rw [inlGtInr, matrixIdentityEqFromBlocks, map_zero, map_one, inlGtInr]
theorem matrixIdentityEqMatrix {X : matrixSymplecticGroup g ℂ} {W : Pt g} (h : X * matrixInProof_37 τ = matrixInProof_37 τ' * W) :
    matrixIdentity_10 (eeImpl ε) ℂ X * matrixInProof_37 (matrixIdentity_10 ε ℂ τ) = matrixInProof_37 (matrixIdentity_10 ε ℂ τ') * matrixIdentity_10 ε ℂ W := by
  have := congrArg (matrixIdentity_10 (eeImpl ε) ℂ) (mulEqFromBlocks_2 h)
  rw [map_mul, map_mul, matrixIdentityIdentity_32, matrixIdentityIdentity_32, matrixIdentityEqFromBlocks] at this
  exact matrixIdentity_1154 this
theorem wIdentity_58 {W W' : Pt g} (h : matrixInProof_37 τ * W = matrixInProof_37 τ * W') : W = W' := by
  simpa [matrixInProof_37, fromRows_mul] using congrArg toRows₂ h
theorem matrixIdentity_107 {α : matrixSymplecticGroup g ℚ} {Δ : Pt g} (h : matrixInProof_8 α * matrixInProof_37 τ = matrixInProof_37 τ' * Δ) (h0 : Δ.det ≠ 0) :
    castToBlocks α τ = τ' ∧ (matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂ = Δ := by
  rw [← fromBlocks_toBlocks (matrixInProof_8 α), matrixInProof_37, matrixInProof_37, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul] at h
  refine ⟨?_, h.2⟩
  change ((matrixInProof_8 α).toBlocks₁₁ * τ + (matrixInProof_8 α).toBlocks₁₂) * ((matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂)⁻¹ = _
  rw [h.1, h.2, mul_nonsing_inv_cancel_right _ _ h0.isUnit]
theorem matrixIdentity_470 (h : τ.IsSymm) (h' : τ'.IsSymm) {X : matrixSymplecticGroup g ℂ} {Λ : Pt g} (e : matrixInProof_36 τ' * X = Λ * matrixInProof_36 τ) :
    -(J (Fin g) ℂ * Xᵀ * J (Fin g) ℂ) * matrixInProof_37 τ' = matrixInProof_37 τ * Λᵀ ∧ ∃ W : Pt g, X * matrixInProof_37 τ = matrixInProof_37 τ' * W := by
  have k : ∀ σ : Pt g, σ.IsSymm → J (Fin g) ℂ * (matrixInProof_36 σ)ᵀ = matrixInProof_37 σ := fun σ h => by
    rw [matrixInProof_36, transpose_fromCols, J, fromBlocks_mul_fromRows, matrixInProof_37, transpose_neg, h.eq]
    simp
  refine ⟨?_, (X * matrixInProof_37 τ).toRows₂, ?_⟩
  · rw [← k _ h', ← Matrix.mul_assoc, neg_mul, mul_assoc, J_squared, mul_neg, neg_neg, mul_one, Matrix.mul_assoc,
      ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc, k _ h]
  · have : matrixInProof_36 τ' * (X * matrixInProof_37 τ) = 0 := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]
      simp
    generalize X * matrixInProof_37 τ = Y at this ⊢
    rw [← fromRows_toRows Y, matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, neg_mul, add_neg_eq_zero] at this
    refine Eq.trans ?_ (fromRows_mul _ _ _).symm
    rw [Matrix.one_mul, ← this, fromRows_toRows]

theorem sMemEval (F F' : matrixSymplecticGroup g ℤ) (hF : F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ)) (d0 : F'.det ≠ 0) {Λ W : Pt g}
    (h1 : ThetaGaloisAction.matrixInProof_8 F' * matrixInProof_37 τ' = matrixInProof_37 τ * Λ) (h2 : ThetaGaloisAction.matrixInProof_8 F * matrixInProof_37 τ = matrixInProof_37 τ' * W) (h3 : (Λ * W).det ≠ 0)
    (T : FlipCondition r (Polynomial ℤ)) {q : ℕ} (hq : 0 < q) (t1 : Tᵀ = T) (t2 : (T * T).map (aeval (F' * F)) = diagonal fun _ => q ^ 2 • (F' * F)) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, (∀ i j, (α i j).den ∣ q * F'.det.natAbs) ∧ castToBlocks α (matrixIdentity_10 ε ℂ τ) = matrixIdentity_10 ε ℂ τ' ∧
      (Λ.det ^ r * ((matrixInProof_8 α).toBlocks₂₁ * matrixIdentity_10 ε ℂ τ + (matrixInProof_8 α).toBlocks₂₂).det) ^ 2 = (Λ * W).det ^ r := by
  have b1Impl : ThetaGaloisAction.matrixInProof_8 (F' * F) * matrixInProof_37 τ = matrixInProof_37 τ * (Λ * W) := by
    rw [map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have f1 : F * J (Fin g) ℤ = J (Fin g) ℤ * F'ᵀ := by
    simp only [hF, transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      J_squared, one_mul]
  have b2Impl : F' * F * J (Fin g) ℤ = J (Fin g) ℤ * (F' * F)ᵀ := by
    rw [transpose_mul, mul_assoc, f1, ← mul_assoc, ← mul_assoc, hF, neg_mul, mul_assoc _ (J _ _), J_squared, mul_neg, neg_neg,
      mul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = fromBlocksIdentity (eeImpl ε) ℤ (T.map (aeval (F' * F))) := ⟨_, rfl⟩
  have u1 : U * U = (q : ℤ) ^ 2 • matrixIdentity_10 (eeImpl ε) ℤ (F' * F) := by
    rw [hU, ← map_mul, ← Matrix.map_mul, t2, ← matrixIdentityEqDiagonal, ← map_smul, ← Nat.cast_pow, natCast_zsmul]
  have primrecGtUnpair : J (Fin G) ℤ * Uᵀ = U * J (Fin G) ℤ := by
    have : Uᵀ = fromBlocksIdentity (eeImpl ε) ℤ (T.map (aeval (F' * F)ᵀ)) := by
      ext i j
      rw [hU, transpose_apply, traceIdentity_14, traceIdentity_14, map_apply, map_apply, ← aevalIdentity_167, transpose_apply, ← transpose_apply T, t1]
    rw [this, hU, ← matrixIdentityIdentity_10 ε, matrixIdentityEqDiagonal, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, heightConjectureIffRoot b2Impl]
  obtain ⟨Y, wittVector⟩ : ∃ Y : Pt G, ThetaGaloisAction.matrixInProof_8 U * matrixInProof_37 (matrixIdentity_10 ε ℂ τ) = matrixInProof_37 (matrixIdentity_10 ε ℂ τ) * Y := by
    refine ⟨_, matrixIdentity_1154 (Y := fromBlocksIdentity (eeImpl ε) ℂ (T.map (aeval (fromBlocks 0 0 0 (Λ * W))))) ?_⟩
    have : ThetaGaloisAction.matrixInProof_8 U = fromBlocksIdentity (eeImpl ε) ℂ (T.map (aeval (ThetaGaloisAction.matrixInProof_8 (F' * F)))) := by
      ext i j
      rw [hU, ThetaGaloisAction.matrixIdentity_70, traceIdentity_14, traceIdentity_14, map_apply, map_apply, ← ThetaGaloisAction.matrixIdentity_70, polynomialIdentity_14]
    rw [this, ← matrixIdentityIdentity_32, matrixIdentityEqDiagonal, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, heightConjectureIffRoot (mulEqFromBlocks_2 b1Impl)]
  have u4 : Y * Y = (q : ℂ) ^ 2 • matrixIdentity_10 ε ℂ (Λ * W) := wIdentity_58 (τ := matrixIdentity_10 ε ℂ τ) (by
    rw [← Matrix.mul_assoc, ← wittVector, Matrix.mul_assoc, ← wittVector, ← Matrix.mul_assoc, ← map_mul, u1, ThetaGaloisAction.matrixIdentity_106, matrixEqMatrixIdentity, Matrix.smul_mul,
      matrixIdentityEqMatrix ε b1Impl, Matrix.mul_smul]
    norm_cast)
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have d1 : (F'.det : ℂ) ≠ 0 := by exact_mod_cast d0
  have analyticAtInProof : (matrixIdentity_10 ε ℂ Λ).det ≠ 0 := by rw [matrixIdentityEqDet]; exact pow_ne_zero _ (left_ne_zero_of_mul (det_mul Λ W ▸ h3))
  have e1 : (Λ.det ^ r * ((q : ℂ)⁻¹ • ((matrixIdentity_10 ε ℂ Λ)⁻¹ * Y)).det) ^ 2 = (Λ * W).det ^ r := by
    rw [← matrixIdentityEqDet ε, ← det_mul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ analyticAtInProof.isUnit, sq, ← det_mul, smul_mul_smul_comm, u4,
      smul_smul, ← matrixIdentityEqDet ε]
    congr 1
    convert one_smul ℂ _
    field_simp
  obtain ⟨a1, a2⟩ := matrixIdentity_107 (α := ((q * F'.det : ℤ) : ℚ)⁻¹ • derivationInProof (matrixIdentity_10 (eeImpl ε) ℤ F'.adjugate * U)) (τ := matrixIdentity_10 ε ℂ τ)
    (τ' := matrixIdentity_10 ε ℂ τ') (Δ := (q : ℂ)⁻¹ • ((matrixIdentity_10 ε ℂ Λ)⁻¹ * Y)) (by
      rw [matrixIdentity_106, matrixIdentity_149, map_mul, Matrix.smul_mul, Matrix.mul_assoc, wittVector, ← mul_nonsing_inv_cancel_left _ Y analyticAtInProof.isUnit,
        ← Matrix.mul_assoc (matrixInProof_37 _), ← matrixIdentityEqMatrix ε h1, ← matrixEqMatrixIdentity, ← Matrix.mul_assoc, ← Matrix.mul_assoc (ThetaGaloisAction.matrixInProof_8 _), ← map_mul, ← map_mul,
        adjugate_mul, map_smul, map_one, ThetaGaloisAction.matrixIdentity_106, map_one, nonsing_inv_mul_cancel_left _ _ analyticAtInProof.isUnit, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      congr 1
      generalize F'.det = d at d1
      push_cast
      field_simp) (fun h0 => pow_ne_zero r h3 (by rw [← e1, h0]; simp))
  refine ⟨_, SymplecticGroup.mem_iff.2 ?_, fun i j => ?_, a1, a2 ▸ e1⟩
  · have : matrixIdentity_10 (eeImpl ε) ℤ F'.adjugate * U * J (Fin G) ℤ * (matrixIdentity_10 (eeImpl ε) ℤ F'.adjugate * U)ᵀ = (q * F'.det : ℤ) ^ 2 • J (Fin G) ℤ := by
      rw [transpose_mul, ← mul_assoc, mul_assoc _ _ Uᵀ, primrecGtUnpair, ← mul_assoc, mul_assoc _ U U, u1, ← matrixIdentityIdentity_10 ε, matrixIdentityIdentity_11, ← map_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, f1, mul_assoc, ← transpose_mul, adjugate_mul, transpose_smul,
        transpose_one, mul_smul_comm, mul_one, smul_smul, smul_smul]
      congr 2
      ring
    have n0 : ((q * F'.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') d0
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← oneApplyCastInjectiveEq, ← oneApplyCastInjectiveEq_2, ← mulIdentity_12, ← mulIdentity_12, this, mapApplyMatrixEq,
      smul_smul, smul_smul, Int.cast_pow]
    convert one_smul ℚ _
    field_simp
  · rw [Matrix.smul_apply, derivationInProof, map_apply, smul_eq_mul, ← div_eq_inv_mul, Rat.intCast_div_eq_divInt]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.1 (Rat.den_dvd _ (q * F'.det))

theorem topEqAlg : DetRankCondition := fun polynomialMvPolynomial cf g => by
  obtain ⟨c₀, r, tendstoGtAtTop, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, polynomialMvPolynomial⟩ := polynomialMvPolynomial (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, polynomialMvPolynomial⟩ := polynomialMvPolynomial M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3), fun τ hτ τ' hτ' φ N B Λ hB ⟨toOverBaseChange, ⟨q₀, q0, hPowEqDvdPowSelf_2, hq⟩, toPArithmeticAction, twoInProof_2⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : derivationInProof F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := matrixIdentity_470 hτ.1 hτ'.1 (X := ThetaGaloisAction.matrixInProof_8 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← matrixIdentity_149, hF, matrixIdentity_106, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : ThetaGaloisAction.matrixInProof_8 F' * matrixInProof_37 τ' = matrixInProof_37 τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, i1Impl, i2Impl, -⟩ := (coefficientNormInProof_2 g).1 τ hτ
    obtain ⟨-, j1Impl, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 τ' hτ'
    have c1 : ThetaGaloisAction.matrixInProof_6 F * ofRealIdentity τ = ofRealIdentity τ' * ThetaGaloisAction.matrixInProof_6 F := by rw [← toRCast, hF, toRIdentity_3, smul_mul_assoc, mul_smul_comm, twoInProof_2]
    have c2 : matrixInProof_17 τ * ThetaGaloisAction.matrixInProof_6 (F' * F) = (ThetaGaloisAction.matrixInProof_6 F)ᴴ * matrixInProof_17 τ' * ThetaGaloisAction.matrixInProof_6 F := by
      rw [matrixInProof_17, matrixInProof_17, ← eq_neg_of_add_eq_zero_left i1Impl, ← eq_neg_of_add_eq_zero_left j1Impl, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, matrixIdentity_122, matrixIdentity_254]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have pairIdentity : (ThetaGaloisAction.matrixInProof_6 F).det ≠ 0 := by
      rw [← toRCast, hF, toRIdentity_3, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [toOverBaseChange, q0.ne']
    obtain ⟨k1Impl, k2Impl, k3⟩ := spec i2Impl (c2 ▸ j2Impl.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 pairIdentity.isUnit))) x (by convert hx using 2; exact matrixIdentity_55 _)
    refine ⟨k1Impl, k2Impl, k3.trans ?_⟩
    have : (derivationInProof (F' * F)).trace = q₀ ^ 2 * traceLeMul φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, mapApplyMatrixEq, mulIdentity_12, mulIdentity_12, mulIdentity_12, oneApplyCastInjectiveEq_2, oneApplyCastInjectiveEq, hF, traceLeMul]
      simp
      ring
    rw [← toRCast, MumfordTateBounds.T.toREqTrace, this]
    have : (q₀ : ℚ) ^ 2 * traceLeMul φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left toPArithmeticAction (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have isUnitEqMul : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨k1Impl, k2Impl, k3⟩ := sp x hx
    exact ⟨fun h => by simp [h] at k2Impl, by rwa [← abs_re_eq_norm.2 k1Impl, abs_of_pos k2Impl]⟩
  obtain ⟨d1, -, d2⟩ := detNeIsIntegral _ _ isUnitEqMul subset_rfl
  obtain ⟨e1, e2, e3Impl⟩ := detNeIsIntegral _ (((q₀ : ℂ) • Λ)ᵀ * W) isUnitEqMul fun x hx => by
    obtain ⟨v, v0, hvImpl⟩ := mulEqDiagonal_2.1 hx
    refine mulEqDiagonal_2.2 ⟨matrixInProof_37 τ *ᵥ v, fun h => v0 (funext fun i => by simpa [matrixInProof_37] using congrFun h (.inr i)), ?_⟩
    change ThetaGaloisAction.matrixInProof_8 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, hvImpl, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, a4Impl⟩ := sMemEval ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ pNeEval g, ∀ i : toLexInProof g M, spanBound M (matrixIdentity_10 ε ℂ σ) (fun j => i (eeImpl ε j).1) = spanBound M σ i ^ r := fun σ h i => by
    rw [spanBoundIdentity_3 ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [isAlgClosedIsLocalRing])
  obtain ⟨-, t, t0, ht⟩ := (polynomialMvPolynomial _ (matrixIdentityIdentity_4 ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [spanBoundIdentity_3 ε hτ, Finset.prod_mul_distrib] using
        inlMemInr Finset.univ _ (fun _ => B) fun k _ => hs (isAlgClosedIsLocalRing (eeImpl ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((matrixInProof_8 α).toBlocks₂₁ * matrixIdentity_10 ε ℂ τ + (matrixInProof_8 α).toBlocks₂₂).det = Δ at a4Impl ht
  rw [det_transpose, det_smul, Fintype.card_fin] at a4Impl
  have inlInr_2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have x2Impl : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans x2Impl
  have hRLeY : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have valuationLePow : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have z1Impl : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have z2Impl := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have powMemAddSubmonoid : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (starRingEndEqPadicAlgCl _ _ x2Impl)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) z2Impl) (r.cast_nonneg (α := ℝ))]
    have finCasesExacts := (pow_le_pow_left₀ (by positivity) powMemAddSubmonoid c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have connInProof := hRLeY.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (starRingEndEqPadicAlgCl _ _ x2Impl)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) finCasesExacts
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) tendstoGtAtTop
  have hAevalGt : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← a4Impl, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => isIntegralOfPow_2 tendstoGtAtTop (by positivity) (mono ?_ valuationLePow)⟩
  · rw [h, zero_pow tendstoGtAtTop.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, hAevalGt, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ)) (monoLeRfl_4 q₀ (g * r)) ?_) (ht (.inr fun j => i (eeImpl ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hPowEqDvdPowSelf_2.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)
  · convert mul (isIntegralOfPow_2 (B := (g * r : ℕ) * (N ^ 3 : ℕ)) two_pos (by positivity)
      (a4Impl.symm ▸ mono (pow ⟨e2, fun σ => (e3Impl σ).trans (powLeExp_5 _ _)⟩ r) ?_))
      (ht (.inl fun j => i (eeImpl ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · rw [Fintype.card_fin, Nat.cast_mul, mul_left_comm, mul_assoc]

end PureShimura.InvariantKernel.T
