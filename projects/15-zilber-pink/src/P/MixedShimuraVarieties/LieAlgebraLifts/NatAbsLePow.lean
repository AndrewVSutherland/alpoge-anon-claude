import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR CoreCondition coefficientNormImpl TendstoFilterCondition ModelSequenceOfBlowupsCondition)
variable {g n : ℕ} {b : Fin n → matrixSymplecticGroup g ℤ}
theorem existsRangeInclusion_2 (inj : Function.Injective (rangeInclusion ℤ b)) (sp : ∀ i, SubringIsHomogeneousOneData (b i)) (surjectiveMulVec : ∀ A, SubringIsHomogeneousOneData A → ∃ a, rangeInclusion ℤ b a = A) : ∃ L, LtImpl L b := by
  choose c hc using fun i j => surjectiveMulVec (b i * b j - b j * b i) (transposeSubTransposeMul (sp i) (sp j))
  have z : ∀ x, rangeInclusion ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, rangeInclusion ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * rangeInclusion ℤ b x - rangeInclusion ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => normIdentity_5 fun x => inj ?_⟩, inj, sp, surjectiveMulVec, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring
theorem existsRangeInclusion (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) {L : LieLattice n} (h : LtImpl L b) : ∃ y m π, InjectiveLinearMapCondition ⟨n, L, y, m⟩ (rangeInclusion ℚ b) π := by
  have p0 : ∀ τ, ∃ x, τ ∈ pNeEval g → ofRealIdentity τ = (2 : ℝ) • rangeInclusion ℝ b x := fun τ => by
    by_cases t : τ ∈ pNeEval g
    · obtain ⟨x, hx⟩ := h.rangeInclusionEqA ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L (π τ₀) g 0 := ⟨fun i => derivationInProof (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.injectiveRangeInclusion (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => mapMatrixIdentity_5 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, rangeInclusionCast]; simp only [derivationCast])⟩
  have io : ∀ x, c.matrixInProof_73 x = (2 : ℝ) • rangeInclusion ℝ b x := fun x => by
    rw [cardEqAdd, castInProof_10, Fin.sum_univ_zero, add_zero, castInProof_3, rangeInclusionCast]; simp only [c, derivationCast]
  have pMemIdeal : ∀ τ ∈ pNeEval g, c.subringMvPolynomial_3 τ (π τ) := fun τ t => matrixMembershipSubIff c l1 t ((hπ τ t).trans (io _).symm)
  have o := pMemIdeal _ t₀
  have m : π τ₀ ∈ pts L := open SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory in
    ⟨expIdentity c (matrixIdentity_453 l1 o), .of_dotProduct_mulVec_pos (wIdentity_2 matrixCastEq (addEqZero _)) fun y y0Impl => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, traceIdentity, ← trace_neg, ← mul_neg]
      refine tracePos (posDefInProof_10 l1 logLeMul o) ?_ fun e => y0Impl (h.injectiveRangeInclusion ((xEqZero_4 (h.castMatrix y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := addEqZero_5 c y
        have b := matrixIdentity_316 c (matrixIdentity_453 l1 o) y
        change _ = _ * -ad L ℝ (polynomialMvPolynomial L _ *ᵥ y)
        generalize ad L ℝ (polynomialMvPolynomial L _ *ᵥ y) = E at *
        generalize polynomialMvPolynomial L _ = θ at *
        linear_combination (norm := noncomm_ring) aevalMemSubmodule_2 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.rangeInclusionEqA (subringIffMapAdd u u)
        rw [← hx, ← h.colIdentity, e, zero_mulVec, map_zero]⟩
  refine ⟨_, m, π, h.injectiveRangeInclusion, fun A => ⟨h.rangeInclusionEqA, fun ⟨x, e⟩ => e ▸ h.castMatrix x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (derivationEqRangeInclusion c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.colIdentity,
    ⟨fun τ t => SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory.xMembership_13 pt m (pMemIdeal τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [rangeInclusionEqDerivation, toR, derivationCast]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.surjectiveMulVec B (aMemSpectrum (e ▸ h.castMatrix a))
    exact ⟨c, h.injectiveRangeInclusion (e.trans (derivationEqRangeInclusion c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, injectiveMatrix_4 c ((pMemIdeal τ o.1.1).2.symm.trans o.2)⟩
theorem natAbsLeAdd_4 {A B : matrixSymplecticGroup g ℤ} {a c : ℕ} (h : ∀ p q, (A p q).natAbs ≤ a) (k : ∀ p q, (B p q).natAbs ≤ c) (p q) :
    ((A * B) p q).natAbs ≤ (g + g) * (a * c) := by
  rw [mul_apply]
  exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (h p r) (k r q))).trans_eq (by simp))
theorem natAbsLePow_9 (g : ℕ) : ∃ n ≤ (g + g) * (g + g), ∃ (L : LieLattice n) (b : Fin n → matrixSymplecticGroup g ℤ), LtImpl L b ∧ (∀ i p q, (b i p q).natAbs ≤ g + g) ∧
    ∀ i k j, (L.c i k j).natAbs ≤ 2 * (g + g) ^ 4 := by
  classical
  have j := J_squared (Fin g) ℤ
  let e := Fintype.equivFin (Sym2 (idealMvPowerSeries_2 g))
  let S := fun x : Fin _ → ℤ => (of fun p q => x (e s(p, q)) : matrixSymplecticGroup g ℤ)
  let b := fun i => -(S (Pi.single i 1) * J (Fin g) ℤ)
  have r : ∀ x, rangeInclusion ℤ b x = -(S x * J (Fin g) ℤ) := fun x => by
    rw [show S x = ∑ i, x i • S (Pi.single i 1) from Matrix.ext fun p q => by simp [S, Matrix.sum_apply, Pi.single_apply],
      Finset.sum_mul, ← Finset.sum_neg_distrib, show rangeInclusion ℤ b x = ∑ i, x i • b i from rfl]
    simp only [b, smul_mul_assoc, smul_neg]
  have k : ∀ i, ∃ p q, ∀ x, x i = (rangeInclusion ℤ b x * J (Fin g) ℤ) p q := e.surjective.forall.2 (Sym2.ind fun p q => ⟨p, q, fun x => by
    rw [r, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one]; rfl⟩)
  obtain ⟨L, h⟩ := existsRangeInclusion_2 (b := b) (fun x y u => funext fun i => let ⟨_, _, k⟩ := k i; by rw [k x, k y, u]) (fun i => by
    have s : (S (Pi.single i 1))ᵀ = S (Pi.single i 1) := Matrix.ext fun p q => congrArg (fun k => (Pi.single i 1 : _ → ℤ) (e k)) Sym2.eq_swap
    simp [b, SubringIsHomogeneousOneData, s, J_transpose, mul_assoc]) fun A a => by
      have s : (A * J (Fin g) ℤ)ᵀ = A * J (Fin g) ℤ := by
        rw [transpose_mul, J_transpose]
        rw [SubringIsHomogeneousOneData] at a
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * a * J (Fin g) ℤ - J (Fin g) ℤ * Aᵀ * j - j * (A * J (Fin g) ℤ)
      obtain ⟨x, u⟩ : ∃ x, S x = A * J (Fin g) ℤ := ⟨fun i => Sym2.lift ⟨A * J (Fin g) ℤ, fun p q => congrFun₂ s q p⟩ (e.symm i),
        Matrix.ext fun p q => congrArg (Sym2.lift _) (e.symm_apply_apply s(p, q))⟩
      exact ⟨x, by rw [r, u, mul_assoc, j, mul_neg, neg_neg, mul_one]⟩
  have u : ∀ p q, (J (Fin g) ℤ p q).natAbs ≤ 1 := by rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have v : ∀ i p q, (b i p q).natAbs ≤ g + g := fun i p q => (Int.natAbs_neg _).trans_le ((natAbsLeAdd_4 (a := 1) (fun p q => by
    simp only [S, of_apply, Pi.single_apply]; split_ifs <;> simp) u p q).trans_eq (mul_one _))
  refine ⟨_, (Fintype.card_le_of_surjective (fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => s(p.1, p.2)) (Sym2.ind fun p q => ⟨(p, q), rfl⟩)).trans_eq (by simp),
    L, b, h, v, fun i l j => ?_⟩
  obtain ⟨p, q, k⟩ := k l
  rw [k fun l => L.c i l j, show rangeInclusion ℤ b _ = _ from (h.lie i j).symm]
  exact (natAbsLeAdd_4 (fun p q => (Int.natAbs_sub_le _ _).trans (add_le_add (natAbsLeAdd_4 (v i) (v j) p q) (natAbsLeAdd_4 (v j) (v i) p q))) u p q).trans_eq (by ring)
end PureShimura.AdelicGaloisAction.arithmeticActionSubring
