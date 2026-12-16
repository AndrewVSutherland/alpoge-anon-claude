import P.PureShimuraVarieties.SymplecticEmbeddings.InlGtInr
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SpanIsWeightedHomogeneous

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T.H
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction hiding matrixInProof_8 matrixInProof_6 zeroLocusGt
open AevalIdentityDenseConditionCondition (PowLePowRightOneLeTwoCondition)
open AevalIdentityDenseConditionCondition.P SymplecticEmbeddings
open Polynomial (aeval)
theorem monoLeRfl_4 (R k : ℕ) : PowLePowRightOneLeTwoCondition (k * R) ((R : ℂ) ^ k) := by simpa using int (B := k * R) (R ^ k) (by simpa using powLeExp_5 R k)
theorem expIdentity_73 {x a : ℝ} {c : ℕ} (x2Impl : 2 ≤ x) (h : a ≤ x ^ c) (E : ℕ) : a + E ≤ x ^ (c + E + 1) := by
  have x1 := one_le_two.trans x2Impl
  have : (E : ℝ) ≤ x ^ E := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two x2Impl E)
  rw [pow_succ]
  nlinarith [pow_le_pow_right₀ x1 (Nat.le_add_right c E), pow_le_pow_right₀ x1 (Nat.le_add_left E c), one_le_pow₀ (n := c + E) x1]
theorem detNeCard {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ PowLePowRightOneLeTwoCondition (Fintype.card κ * (X + Fintype.card ι)) b.det := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using ackMembership
  | cons a s ih =>
    obtain ⟨i1Impl, i2Impl⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have isNonarchimedeanFactorial := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    obtain ⟨L, l1, -, l2Impl⟩ := AevalIdentityDenseConditionCondition.leTransCastLe.pNeNatDegree (y := Fintype.card ι) (β.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero
      (fun i => by rw [Polynomial.coeff_map]; exact intCast_mem _ _) ((Polynomial.eval_map_algebraMap _ _).trans ((m a).1 isNonarchimedeanFactorial)) (by
        rw [β.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]; linarith [AevalIdentityDenseConditionCondition.valueNeZero_15 (Fintype.card ι)])
    exact ⟨mul_ne_zero (h a isNonarchimedeanFactorial).1 i1Impl, mul (.subringLinearMap ⟨⟨_, β.charpoly_monic, (m a).1 isNonarchimedeanFactorial⟩, fun σ => (h (σ a) ((m _).2
      ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by rw [(m a).1 isNonarchimedeanFactorial, map_zero])))).2.trans (by
        linarith [AevalIdentityDenseConditionCondition.valueNeZero_15 (X + Fintype.card ι)])⟩ l1 l2Impl (by
          linarith [AevalIdentityDenseConditionCondition.valueNeZero_15 (X + Fintype.card ι), (norm_nonneg a).trans (h a isNonarchimedeanFactorial).2])) i2Impl⟩
theorem topEqAlg : AevalIdentityDenseConditionCondition.CardConditionSpanBoundCondition → SpectrumCastCondition → AevalIdentityDenseConditionCondition.ContainsSpecialLinearCardCondition_2 := fun polynomialMvPolynomial cf g => by
  obtain ⟨c₀, r, tendstoGtAtTop, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, polynomialMvPolynomial⟩ := polynomialMvPolynomial (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, polynomialMvPolynomial⟩ := polynomialMvPolynomial M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3) + (r * (g * (g + g)) + 2 + r) + 1,
    fun τ hτ τ' hτ' φ N B Λ hB ⟨toOverBaseChange, ⟨q₀, q0, hPowEqDvdPowSelf_2, hq⟩, toPArithmeticAction, twoInProof_2⟩ hΛ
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
  obtain ⟨e1, e2⟩ := detNeCard _ (((q₀ : ℂ) • Λ)ᵀ * W) isUnitEqMul fun x hx => by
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
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => mono (placeSucc (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) +
    (2 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁) tendstoGtAtTop (by positivity) ?_) (le_of_eq_of_le (by push_cast; ring) (expIdentity_73 x2Impl valuationLePow _))⟩
  · rw [h, zero_pow tendstoGtAtTop.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, hAevalGt, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) + (2 : ℕ))
      (monoLeRfl_4 q₀ (g * r)) ?_) (ht (.inr fun j => i (eeImpl ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
        exact_mod_cast hPowEqDvdPowSelf_2.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · convert mul (placeSucc (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ)) two_pos (by positivity)
      (a4Impl.symm ▸ mono (pow e2 r) ?_))
      (ht (.inl fun j => i (eeImpl ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · simp only [Fintype.card_sum, Fintype.card_fin]
      exact le_of_eq (by push_cast; ring)
end PureShimura.InvariantKernel.T.H
