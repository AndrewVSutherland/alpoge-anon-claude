import P.SiegelModularVarieties.ProductLieSubalgebras.CastAddNatAdd
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (MatrixDetCondition BaseVarArithmeticActionCondition)
variable {g r : ℕ}

theorem detNonneg (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (s4Impl : mvPolynomialInProof_18) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ pNeEval g,
    ∀ (γ : submoduleAddSubmonoid g) (B : ℝ), 1 ≤ B → Bd B (ofRealIdentity τ) → MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ) → Bd (K * B) (castMatrix ℝ γ) := by
  obtain ⟨c', h', s4Impl⟩ := s4Impl g c hc
  have k1Impl : 0 < c⁻¹ / c' := by positivity
  have k2Impl : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  obtain ⟨⟨-, -, submoduleExpSym, -⟩, -⟩ := s4Impl _ hr
  have y0Impl : ∀ i, 0 < (arithmeticActionImpl γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (arithmeticActionImpl γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : castMatrix ℝ γ *ᵥ castMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← castMatrixIdentity_3, mul_inv_cancel, castMatrixEqOne_3, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show castMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, castMatrix, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (aevalIdentityPos_2 l1 τ hτ B hb (castMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← aevalIdentityIdentity_37 l2Impl γ τ hτ, e, aevalIdentityEqMatrix_2, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * matrixInProof_17 (arithmeticActionImpl γ.1 τ) (.inl i) (.inl i) ≤ (arithmeticActionImpl γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (submoduleExpSym (.inl i) (.inl i))
    have a4Impl : c' ≤ B * (arithmeticActionImpl γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (y0Impl i)] at a4Impl
    rwa [le_inv_mul_iff₀ h']
  have q1Impl : Bd ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (matrixInProof_17 (arithmeticActionImpl γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((submoduleExpSym (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((submoduleExpSym (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have q2Impl := matrixMulApply_5 _ _ q1Impl
  rw [matrixInProof_17, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at q2Impl
  have := singleMulLeMulOfNonnegLeft l1 τ _ hr.1 _ 1 (castMatrix ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) q2Impl
    (fun x => by rw [aevalIdentityIdentity_37 l2Impl γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem derivationEqMulMembership_2 (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    ∃ (γ₀ : submoduleAddSubmonoid g) (b : OptimalSubvarieties.subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ), derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) b c ∧ rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (rankLeMinpoly T) ∧
      matrixInProof_4 b = morGt (arithmeticActionImpl γ.1 T) - castMatrix ℝ γ₀ * morGt T ∧
      matrixInProof_4 c = (ssImpl (arithmeticActionImpl γ.1 T)).map re - (ssImpl T).map re - (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (castMatrix ℝ γ₀ * morGt T) := by
  obtain ⟨p, γ₀, -, -, e1, -⟩ := (prodEqMul g r).2.2.1 γ hγ
  obtain ⟨α, h0, b, c, hc, e⟩ := (((prodEqMul g r).1 ℚ).1 _).1 p
  obtain rfl : derivationInProof γ₀.1 = α := (congrArg derivationInProof e1).trans ((congrArg coeffMembership e).trans (((prodEqMul g r).1 ℚ).2.2 α h0 b c).1)
  obtain ⟨t1, t2, -⟩ := (maxLeMaxRightMap g r).1 T hT
  have e2 : toR (derivationInProof γ₀.1) = castMatrix ℝ γ₀ := by ext i j; simp [toR, derivationInProof, castMatrix]
  have k := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ t2).2.2.2.2 _ h0 b c hc
  rw [t1, ← e, ← (l2Impl _).1, e2] at k
  obtain ⟨-, primrecGtUnpair, wittVector, u4, -⟩ := (maxLeMaxRightMap g r).2.1 _ (((l2Impl g).2.2.2 _ h0).2 (rankLeMinpoly T) hT.2).1 (castMatrix ℝ γ₀ * morGt T + matrixInProof_4 b)
    (ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (castMatrix ℝ γ₀ * morGt T))) (t2.add (IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul (by
      simp only [IsSymm, bkImpl, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel) _)) _))
  rw [← k] at primrecGtUnpair wittVector u4
  refine ⟨γ₀, b, c, e, by rw [primrecGtUnpair, (l2Impl g).1], by rw [wittVector, add_sub_cancel_left], ?_⟩
  rw [u4]
  generalize (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (castMatrix ℝ γ₀ * morGt T) = x
  ext i j
  simp [matrixInProof_12]

theorem detNonnegBaseVar (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (s4Impl : mvPolynomialInProof_18) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) : BaseVarArithmeticActionCondition := by
  intro g r c hc
  obtain ⟨K, hK, H⟩ := detNonneg l1 l2Impl s4Impl g hc
  let ι := {x : Pt (g + r) × submoduleAddSubmonoid (g + r) × ℝ // x.1 ∈ detEqUniv g r ∧ 2 ≤ x.2.2 ∧ MatrixDetCondition x.2.2 x.1 ∧ baseVarInProof x.2.1 ∧
    MorGtSubmoduleCondition c (arithmeticActionImpl x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  choose γ₀ b s e1 e2 e3Impl e4 using fun i : ι => derivationEqMulMembership_2 l2Impl prodEqMul maxLeMaxRightMap i.2.2.2.2.1 i.2.1
  have p1 : submonoidInProof_3 B fun i => castMatrix ℝ (γ₀ i) := submonoidInProof_3.xIdentity_47 ((HFCondition.const hB K).mul (HFCondition.idImpl hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i)) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i : ι => i.2.2.2.1.2.1)
  have p3Impl : submonoidInProof_3 B fun i => matrixInProof_4 (b i) := ((submonoidInProof_3.xIdentity_47 (F := fun i : ι => morGt (arithmeticActionImpl i.1.2.1.1 i.1.1)) (HFCondition.const hB 1)
    fun i => i.2.2.2.2.2.2.2.1).intermediateFieldGt hB p2).congr e3Impl
  have primrecGtPair : submonoidInProof_3 B fun i => (ssImpl (arithmeticActionImpl i.1.2.1.1 i.1.1)).map re := submonoidInProof_3.xIdentity_47 (HFCondition.const hB 1) fun i => i.2.2.2.2.2.2.2.2
  have primrecGt : submonoidInProof_3 B fun i => matrixInProof_4 (s i) := ((primrecGtPair.intermediateFieldGt hB (submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i : ι => i.2.2.2.1.2.2).existsEncArr).intermediateFieldGt hB
    ((((p2.algebraicIndependentEqZero.mul hB (submonoidInProof_3.const hB _)).mul hB p3Impl).intermediateFieldGt hB ((p3Impl.algebraicIndependentEqZero.mul hB (submonoidInProof_3.const hB _)).mul hB p2)).smul hB _)).congr e4
  have q1Impl : submonoidInProof_3 B fun i => derivationInProof (γ₀ i).1 := fun p q => (p1 p q).lamInProof_2 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have q3Impl : submonoidInProof_3 B b := fun p q => (p3Impl p q).lamInProof_2 fun i => (Rat.norm_cast_real _).ge
  have q5 : submonoidInProof_3 B s := fun p q => (primrecGt p q).lamInProof_2 fun i => (Rat.norm_cast_real _).ge
  have q6 := q3Impl.algebraicIndependentEqZero.mul hB (submonoidInProof_3.const hB (J (Fin g) ℚ))
  have hSubmoduleIdentity_4 : submonoidInProof_3 B fun i => mulMembership (derivationInProof (γ₀ i).1) (b i) (s i) := submonoidInProof_3.sub' (submonoidInProof_3.detGtFromBlocks q1Impl (submonoidInProof_3.detNeZero_2 (submonoidInProof_3.const hB 0) q3Impl)
    (by rintro (p | p) q; exacts [(q6.mul hB q1Impl).existsCharZeroIsAlgClosed p q, HFCondition.const hB 0])
    (submonoidInProof_3.detGtFromBlocks (submonoidInProof_3.const hB 1) (q5.intermediateFieldGt hB ((q6.mul hB q3Impl).smul hB _)) (submonoidInProof_3.const hB 0) (submonoidInProof_3.const hB 1))) _ _
  have matrixGt_5 : submonoidInProof_3 B fun i => i.1.2.1.1 := fun p q => ((hSubmoduleIdentity_4.congr e1) p q).lamInProof_2 fun i => (Int.norm_cast_rat _).ge
  have hSubmonoidIdentity : submonoidInProof_3 B fun i => i.1.2.1⁻¹.1 := ((submonoidInProof_3.const hB _).mul hB matrixGt_5.algebraicIndependentEqZero).mul hB (submonoidInProof_3.const hB _)
  obtain ⟨e, he⟩ := (submonoidInProof_3.detNeZero_2 matrixGt_5 hSubmonoidIdentity).valuationLePow hB
  exact ⟨e, fun T h1 γ B h2 h3 h4 h5 => ⟨fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inl q),
    fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inr q)⟩⟩

end OptimalSubvarieties.ThetaGaloisOrbits
