import P.SiegelModularVarieties.AnalyticDiscs.Matrix
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section rangeLeStar
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def MonoCondition (K : ℝ) (E : Module.End R (DerivationConstLinOrdCases g R)) : Prop := ∀ μ y, Bd μ y → Bd (K * μ) (E y)
omit [NormOneClass R] in
theorem MonoCondition.mono {K K' : ℝ} {E : Module.End R (DerivationConstLinOrdCases g R)} (h : MonoCondition K E) (hK : K ≤ K') : MonoCondition K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem MonoCondition.mul {K K' : ℝ} {E E' : Module.End R (DerivationConstLinOrdCases g R)} (h : MonoCondition K E) (h' : MonoCondition K' E') : MonoCondition (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem MonoCondition.add {K K' : ℝ} {E E' : Module.End R (DerivationConstLinOrdCases g R)} (h : MonoCondition K E) (h' : MonoCondition K' E') : MonoCondition (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact powBoundInProof_75 (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem MonoCondition.intermediateFieldGt {K K' : ℝ} {E E' : Module.End R (DerivationConstLinOrdCases g R)} (h : MonoCondition K E) (h' : MonoCondition K' E') : MonoCondition (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact normSubLeAddLeAdd (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem MonoCondition.smul {K : ℝ} {E : Module.End R (DerivationConstLinOrdCases g R)} (h : MonoCondition K E) (r : R) : MonoCondition (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem monoConditionEnd : MonoCondition 1 (1 : Module.End R (DerivationConstLinOrdCases g R)) := fun μ y hy => by rwa [one_mul]
theorem monoConditionCard_2 {a : ℝ} {x : matrixSymplecticGroup g R} (h : Bd a x) : MonoCondition (4 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) * a) (Dd x x) :=
  fun μ y hy => xLePow (normSubLeAddLeAdd (cardInProof_3 (matrixPowBound h) hy) (cardInProof_3 hy (matrixPowBound h))) (le_of_eq (by ring))
end rangeLeStar

theorem monoCondition {K : ℝ} {E : Module.End ℂ (DerivationConstLinOrdCases g ℂ)} (h : MonoCondition K E) : MonoCondition ((K + 4) ^ 3) (uniqInProof E) := by
  have h0 : MonoCondition (K + 4) E := h.mono (by linarith)
  have h1 : MonoCondition (K + 4) (E - (2 * I) • 1) := (h.intermediateFieldGt (monoConditionEnd.smul _)).mono (by simp; norm_num)
  have h2 : MonoCondition (K + 4) (E - (4 * I) • 1) := (h.intermediateFieldGt (monoConditionEnd.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem mulIdentity_731 {R : Type} [CommRing R] (a b : matrixSymplecticGroup g R) :
    Dd a a * Dd b b - Dd b b * Dd a a = Dd (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, mulIdentity_55, mulIdentity_279]
  noncomm_ring
theorem linearMapSmulApplyEq {R : Type} [CommRing R] (r : R) (a : matrixSymplecticGroup g R) : Dd (r • a) (r • a) = r • Dd a a := by
  ext1 y
  simp only [LinearMap.smul_apply, mulIdentity_55, matrixMapSmulEq_2, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem toCEqOfReal (a : matrixSymplecticGroup g ℝ) (y : DerivationConstLinOrdCases g ℝ) : Dd (toC a) (toC a) (y.map ofReal) = (Dd a a y).map ofReal := by
  have h : (kroneckerMapCast a).map ofReal = kroneckerMapCast (toC a) := kroneckerMapApplyOneApplyEq_2 ofRealHom a
  have m : ∀ u v : DerivationConstLinOrdCases g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [mulIdentity_55, mulIdentity_55, ← h, ← m, ← m]
  ext p q
  simp

def fromBlocksInProof (τ : Pt g) : matrixSymplecticGroup g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem fromBlocksIdentity_19 (τ : Pt g) : fromBlocksInProof τ * fromBlocksInProof τ = -1 := by
  rw [fromBlocksInProof, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem fromBlocksInProof_15 {τ : Pt g} (h : τ.IsSymm) : SubringIsHomogeneousOneData (fromBlocksInProof τ) := by
  rw [SubringIsHomogeneousOneData, fromBlocksInProof, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem fromBlocksEqToC (l1 : coefficientNormImpl) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    fromBlocksInProof τ * toC (ofRealIdentity τ) - toC (ofRealIdentity τ) * fromBlocksInProof τ = (2 * I) • (toC (ofRealIdentity τ) - fromBlocksInProof τ) := by
  obtain ⟨-, hspImpl, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (ofRealIdentity τ) * fromRows τ (1 : Pt g) = I • fromRows τ (1 : Pt g) := (hc _).2 rfl
  have h2 : fromBlocksInProof τ + I • 1 = fromRows τ (1 : Pt g) * fromCols (0 : Pt g) ((2 * I) • (1 : Pt g)) := by
    rw [fromRows_mul_fromCols, fromBlocksInProof, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (ofRealIdentity τ) * (fromBlocksInProof τ + I • 1) = I • (fromBlocksInProof τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have hJImpl : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (ofRealIdentity τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (ofRealIdentity τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (ofRealIdentity τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * ofRealIdentity τ = 0 from hspImpl)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← hJImpl]
    exact this
  have h5 : (fromBlocksInProof τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * fromBlocksInProof τ = 0 := fromBlocksInProof_15 hτ.1
  have hJJ : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (ofRealIdentity τ) = a at *
  generalize fromBlocksInProof τ = b at *
  generalize J (Fin g) ℂ = w at *
  have h6Impl : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, h6Impl, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have h8Impl : b * a = I • (a - b) - 1 := by
    have h9Impl := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ,
      Matrix.one_mul] at h9Impl
    rw [h9Impl]
    module
  rw [h6Impl, h8Impl]
  module

def logDet {m n : Type} (M : submoduleInProof_9 g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem logDet.mul {m n k : Type} [Fintype n] {M : submoduleInProof_9 g → Matrix m n ℂ} {N : submoduleInProof_9 g → Matrix n k ℂ} (h : logDet M) (h' : logDet N) :
    logDet fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem logDetSym : logDet (sym : submoduleInProof_9 g → Pt g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem logDetGtFromBlocks : logDet fun w : submoduleInProof_9 g => kroneckerMapCast (fromBlocksInProof (sym w)) := by
  have h : logDet fun w : submoduleInProof_9 g => fromBlocksInProof (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (logDetSym i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem logDet.polynomialIdentity_2 {y : submoduleInProof_9 g → DerivationConstLinOrdCases g ℂ} (h : logDet y) (r : ℂ) :
    logDet fun w => (Dd (fromBlocksInProof (sym w)) (fromBlocksInProof (sym w)) - r • 1 : Module.End ℂ (DerivationConstLinOrdCases g ℂ)) (y w) :=
  fun p q => ((logDetGtFromBlocks.mul h p q).sub (h.mul logDetGtFromBlocks p q)).sub ((h p q).const_mul r)

theorem opsCard : CoefficientNormExpCondition_2 := by
  intro l1 valuationEqOne_5 _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := valuationEqOne_5 g
  set m : ℝ := (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := powBoundInProof_26 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => uniqInProof (Dd (fromBlocksInProof (sym w)) (fromBlocksInProof (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : logDet fun _ : submoduleInProof_9 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.polynomialIdentity_2 (4 * I)).polynomialIdentity_2 (2 * I)
    exact fun p q => (logDetGtFromBlocks.mul h1 p q).sub (h1.mul logDetGtFromBlocks p q)
  change (Dd (ofRealIdentity (sym w)) (ofRealIdentity (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (ofRealIdentity (sym w)) →
    _ ∧ (_ → Bd _ ((Dd (ofRealIdentity (sym w)) (ofRealIdentity (sym w)) ^ 2) y))
  have hτ : sym w ∈ pNeEval g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (ofRealIdentity τ) * toC (ofRealIdentity τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := mulIdentity_731 (fromBlocksInProof τ) (toC (ofRealIdentity τ))
  rw [fromBlocksEqToC l1 hτ, linearMapSmulApplyEq, subIdentity_12] at hb
  have hr := toCEqOfReal (ofRealIdentity τ)
  have oneMemPow : ∀ B, Bd B (ofRealIdentity τ) → MonoCondition (4 * m * B) (Dd (toC (ofRealIdentity τ)) (toC (ofRealIdentity τ))) := fun B h => monoConditionCard_2 (ofRealIff.2 h)
  have q1Impl := powEqZero_9 _ hsq
  have q2Impl := powEqZero_9 _ (fromBlocksIdentity_19 τ)
  have powBoundInProof : ∀ B, Bd B (fromBlocksInProof τ) → MonoCondition (4 * m * B) (Dd (fromBlocksInProof τ) (fromBlocksInProof τ)) := fun B h => monoConditionCard_2 h
  generalize Dd (toC (ofRealIdentity τ)) (toC (ofRealIdentity τ)) = D at *
  generalize Dd (fromBlocksInProof τ) (fromBlocksInProof τ) = E at *
  generalize Dd (ofRealIdentity τ) (ofRealIdentity τ) = D₀ at *
  have k1Impl := ops _ E D q1Impl (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have k2Impl := ops _ D E q2Impl (by rw [← hb]; noncomm_ring)
  have k3 : uniqInProof D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [uniqInProof, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB hJImpl => ?_⟩
  · have z : (0 : DerivationConstLinOrdCases g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [k1Impl, Module.End.mul_apply, k3, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have hBBound_12 := (hE τ hτ).2.1 B (by linarith) hJImpl
  have hTLeH : Bd (2 * (C * B ^ 2)) (fromBlocksInProof τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : Pt g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (matrixInProof_122 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [hBBound_12 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have isBigOInProof : MonoCondition K E := powBoundInProof _ hTLeH
  have isOpenInProof_36 : MonoCondition K D := oneMemPow _ (xLePow hJImpl (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have subgroupInProof_124 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((monoCondition isBigOInProof).mono (le_trans ?_ hK1)) μ _ (ofRealIff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right subgroupInProof_124 (by nlinarith)
  · have oneBound := ((monoCondition isOpenInProof_36).mul ((monoConditionEnd.smul r₀).add (isBigOInProof.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) subgroupInProof_124) hK1)
    have h1 := oneBound μ _ hF p q
    rw [← Module.End.mul_apply, ← k2Impl, k3] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
