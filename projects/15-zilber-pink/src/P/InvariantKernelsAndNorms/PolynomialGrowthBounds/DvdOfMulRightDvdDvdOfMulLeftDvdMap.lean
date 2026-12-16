import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.IsIntegrallyClosedMvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 up toRDerivation)
open PureShimura.InvariantKernel.T (clear matrixIdentity_106 matrixIdentity_149)
variable {g : ℕ} {σ σ' : Pt g}

open scoped MatrixOrder in
theorem singleEqProdIdentity {ι : Type} [Fintype ι] [DecidableEq ι] {Q N : Matrix ι ι ℝ} (h : Q.PosDef) (n : N.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ N *ᵥ v ≤ (Q⁻¹ * N).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, trace_mul_comm, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := powLeMul_8 h.posSemidef v (Q⁻¹ *ᵥ A i)
  rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, sq, dotProduct_comm v, mul_comm (_ ⬝ᵥ Q *ᵥ v),
    dotProduct_comm _ (A i)] at this
  exact this
theorem castMatrix_2 {ι d : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ) (S : Matrix ι d ℤ) :
    (F * S).map (Int.cast : ℤ → ℂ) = matrixInProof_49 F * S.map (Int.cast : ℤ → ℂ) := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem matrixIdentity_177 (h : σ ∈ pNeEval g) (h' : σ' ∈ pNeEval g) {N : ℕ} {φ : matrixSymplecticGroup g ℚ} (i : DetToRCondition N σ σ' φ) : ∃ (Λ : Pt g) (F : matrixSymplecticGroup g ℤ) (q : ℕ),
    matrixInProof_36 σ' * matrixInProof_8 φ = Λ * matrixInProof_36 σ ∧ 0 < q ∧ q ≤ N ∧ Λ.det ≠ 0 ∧ (∀ S, psImpl σ' (F * S) = q ^ g * Λ.det * psImpl σ S) ∧ ∀ s,
      |(matrixInProof_33 F *ᵥ s) ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity σ') *ᵥ (matrixInProof_33 F *ᵥ s)| ≤ N ^ 3 * |s ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity σ) *ᵥ s| := by
  obtain ⟨toOverBaseChange, ⟨q, q0, q1Impl, hq⟩, toPArithmeticAction, c⟩ := i
  obtain ⟨F, hF : derivationInProof F = _⟩ := clear hq
  have r1 : matrixInProof_12 (toR φ) = matrixInProof_8 φ := Matrix.ext fun i j => ofReal_ratCast _
  have e := yEqToCols (τ := σ) (Y := matrixInProof_36 σ' * matrixInProof_8 φ) (by
    have := congrArg (fun M => matrixInProof_36 σ' * matrixInProof_12 M * matrixInProof_37 σ) c
    simp only [map_mul, r1, ← Matrix.mul_assoc (matrixInProof_36 σ'), (mulEqDiagonal_2 h').2.2.1, Matrix.mul_assoc _ (matrixInProof_12 (ofRealIdentity σ)), (mulEqDiagonal_2 h).2.1, Matrix.smul_mul,
      Matrix.mul_smul] at this
    refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination (norm := module) this)
  refine ⟨_, F, q, e, q0, q1Impl, left_ne_zero_of_mul (b := (matrixInProof_36 σ * (matrixInProof_8 φ⁻¹ * fromRows (1 : Pt g) (0 : Pt g) :) :).det) ?_, fun S => ?_,
    fun s => ?_⟩
  · rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixInProof_8 φ), ← T.ofRealIdentity_7, mul_nonsing_inv _ toOverBaseChange.isUnit,
      ← SiegelModularVarieties.MumfordTateBounds.T.oneIdentity_5, matrixIdentity_149, map_one, Matrix.one_mul, matrixInProof_36, fromCols_mul_fromRows]
    simp
  · generalize (matrixInProof_36 σ' * matrixInProof_8 φ).toCols₁ = Λ at e
    rw [psImpl, psImpl, castMatrix_2, ← matrixIdentity_149, hF, matrixIdentity_106,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, det_smul, det_mul, Fintype.card_fin, Rat.cast_natCast,
      mul_assoc]
  obtain ⟨-, i1Impl, i2Impl, -⟩ := (coefficientNormInProof_2 g).1 σ h
  obtain ⟨-, j1Impl, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 σ' h'
  have k : ∀ σ ∈ pNeEval g, ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity σ) *ᵥ s| = s ⬝ᵥ SiegelModularVarieties.matrixInProof_17 σ *ᵥ s := fun σ h s => by
    rw [← abs_neg, ← dotProduct_neg, ← neg_mulVec]
    exact abs_of_nonneg (((coefficientNormInProof_2 g).1 σ h).2.2.1.posSemidef.dotProduct_mulVec_nonneg s)
  have c2 : (toR φ)ᴴ * SiegelModularVarieties.matrixInProof_17 σ' * toR φ = SiegelModularVarieties.matrixInProof_17 σ * -toR (J (Fin g) ℚ * φᵀ * J (Fin g) ℚ * φ) := by
    have := congrArg transpose c
    rw [transpose_mul, transpose_mul] at this
    rw [SiegelModularVarieties.matrixInProof_17, SiegelModularVarieties.matrixInProof_17, ← eq_neg_of_add_eq_zero_left i1Impl, ← eq_neg_of_add_eq_zero_left j1Impl, conjTranspose_eq_transpose_of_trivial,
      SiegelModularVarieties.MumfordTateBounds.T.toRIdentity_2, SiegelModularVarieties.MumfordTateBounds.T.toRIdentity_2, SiegelModularVarieties.MumfordTateBounds.T.toRIdentity_2, SiegelModularVarieties.MumfordTateBounds.T.toRIdentity_7, show toR φᵀ = (toR φ)ᵀ from rfl]
    linear_combination (norm := noncomm_ring) ((ofRealIdentity σ)ᵀ * J_squared (Fin g) ℝ * (toR φ)ᵀ - this) * J (Fin g) ℝ * toR φ
  have := singleEqProdIdentity i2Impl (j2Impl.posSemidef.conjTranspose_mul_mul_same (toR φ)) s
  nth_rw 2 [c2] at this
  rw [nonsing_inv_mul_cancel_left _ _ i2Impl.det_pos.ne'.isUnit, trace_neg, SiegelModularVarieties.MumfordTateBounds.T.toREqTrace, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose] at this
  rw [k _ h, k _ h', ← toRDerivation, hF, SiegelModularVarieties.MumfordTateBounds.T.toRIdentity_3, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Rat.cast_natCast, pow_three, mul_assoc, mul_assoc]
  have s0 : 0 ≤ s ⬝ᵥ SiegelModularVarieties.matrixInProof_17 σ *ᵥ s := k _ h s ▸ abs_nonneg _
  have s1 : 0 ≤ (toR φ *ᵥ s) ⬝ᵥ SiegelModularVarieties.matrixInProof_17 σ' *ᵥ toR φ *ᵥ s := k _ h' _ ▸ abs_nonneg _
  gcongr
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast toPArithmeticAction) s0)

theorem dvdOfMulRightDvdDvdOfMulLeftDvdMap : FixedLocusForms.MatrixSubsemiringDepCondition_2 := fun morSubalgebraEndGt comapIffValuation algebraMapIdentity_3 is g => by
  obtain ⟨M₀, m0, algebraMapIdentity_3⟩ := algebraMapIdentity_3 g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, algebraMapIdentity_3⟩ := algebraMapIdentity_3 M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, comapIffValuation⟩ := comapIffValuation n g q
  obtain ⟨diagonalInProof_6, morSubalgebraEndGt⟩ := morSubalgebraEndGt n
  obtain ⟨K, e1, e2, e3Impl⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * diagonalInProof_6 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * diagonalInProof_6, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, f3Impl⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 zetaInProof_4 γ φ y n1 s1 k1Impl hB h h' a f f' s i j0Impl hAlgebraMapNeMapNeZero_4 prodEvalIdentity => ?_⟩
  have hy : y ∈ subgroupRingAut D (matrixInProof_6 l) := ⟨s.1.1, f⟩
  have hy' : arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 l') := ⟨(arithmeticActionInProof_4 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((comapIffValuation D l r τ B n1 s1 k1Impl h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, primrecGtUnpair⟩ := U s
  obtain ⟨P, hP⟩ := (morSubalgebraEndGt D B n1 s1 k1Impl 3 B y s.1).1
  obtain ⟨Λ, F, q₀, i1Impl, q0, q1Impl, hValueNonneg_39, i2Impl, i3Impl⟩ := matrixIdentity_177 (mvPolynomialPolynomial_3 h hy) (mvPolynomialPolynomial_3 h' hy') i
  have H := algebraMapIdentity_3 _ (mvPolynomialPolynomial_3 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(primrecGtUnpair A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 ((primrecGtUnpair A' m').2.2 A m)).trans (mulIdentity_21 _ _))) _ u1).eq,
      by exact_mod_cast (primrecGtUnpair A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (mvPolynomialPolynomial_3 h hy) _ (mvPolynomialPolynomial_3 h' hy') φ B _ Λ (by positivity) i i1Impl H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, hZeroLtOneDistinct, ht'⟩ := prodEvalIdentity ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have x2Impl : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have powBoundInProof_2 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have powBoundInProof_8 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact idealBound x2Impl l
  obtain ⟨I, hI⟩ := submatrixNeZero_3 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, mulIdentity_5 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (starIdentityDistinct hB hy.1).1
    rw [Matrix.mul_assoc, ← matrixEqM (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := isKillingDistinct D.L ℂ * starIdentity_3 D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, prodGt_15] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [mulIdentity_5, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ hδ (I j)).1.trans (powBoundInProof_2 _)
  have w := fun j => (hP (I' j)).trans ((powBoundInProof_2 _).trans (powBoundInProof_8 _ e3Impl))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (powBoundInProof_8 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (cardIdentityCast γ.1 (P.1ᵀ (I' j)))).trans (arithmeticActionIdentity_56 a y _)).trans_le (w j)⟩)
  have a4Impl := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (i3Impl _).trans ((mulLePow_12 x2Impl (pow_le_pow_left₀ constantZeroImpl (by linarith) 3) (v j) (abs_nonneg _)).trans (powBoundInProof_8 _ e2)) using 3 <;>
      simp only [matrixInProof_33, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have ackBound_2 : mulIdentity_5 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') * D.castGt (adjoinEqA D γ) y = mulIdentity_5 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := matrixEqArithmeticAction_2 hB a hy.1
    rw [mulIdentity_5, mulIdentity_5, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, castMatrix_2,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (isKillingDistinct D.L ℂ),
      Matrix.mul_assoc _ _ (matrixInProof_49 γ.1), show (matrixInProof_49 γ.1)ᵀ * isKillingDistinct D.L ℂ * matrixInProof_49 γ.1 = _ from idealIdentityIdentity_4 (subgroupEquiv_2 a)]
  have castGt := castGtNeZero hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, i2Impl] at a1 a2 a3 a4Impl
  rw [← ackBound_2] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := x2Impl.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (powBoundInProof_239 x2Impl k).trans (idealBound x2Impl l)
  have m₁ : ∀ {z}, PowLePowRightOneLeTwoCondition ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → PowLePowRightOneLeTwoCondition (((B + 2) ^ L) ^ 1) z := fun z => W.ConsInjectiveIffLinearIndependentTheory.mono z
    ((up x2Impl (by positivity) (by push_cast; rfl) c₁).trans ((idealBound x2Impl f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => hpowImpl t (d b (by omega)) (W.ConsInjectiveIffLinearIndependentTheory.mono (hs i) ((up x2Impl (by positivity) ((add_le_add ((up x2Impl (by positivity)
    (by push_cast; exact powBoundInProof_2 _) c₂).trans (idealBound x2Impl (Nat.le_succ _))) (x1 _)).trans (subInProof_7 x2Impl _)) c₃).trans ((idealBound x2Impl f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ castGt) (mul_ne_zero j0Impl (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * mulIdentity_5 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * psImpl (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, hZeroLtOneDistinct, left_ne_zero_of_mul hI', hI, hValueNonneg_39, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert hupImpl t (houseBound_3 t (houseBound_3 t (houseBound_3 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (hpowImpl t (d b (by omega)) (hpowImpl t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 q1Impl).trans ((x1 0).trans (idealBound x2Impl (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, fderivEqAdd, Int.cast_natCast]
    ring
  · convert hupImpl t (houseBound_3 t (houseBound_3 t (m₁ a1) (m₁ a4Impl)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, fderivEqAdd, Pi.smul_apply, smul_eq_mul]
    ring

end PureShimura.InvariantKernel.R
