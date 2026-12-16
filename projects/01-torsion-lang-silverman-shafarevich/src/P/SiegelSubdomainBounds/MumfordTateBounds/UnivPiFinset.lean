import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition
import P.MumfordTateHeights.ThetaFunctions.ContainsSpecialLinearCardCondition
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcCardFactorial2
import P.MumfordTateHeights.ThetaFunctions.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem mulBoundInProof_200 {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), submoduleInProof_3 c Q χ → 0 < ν → (matrixInProof_33 A)ᵀ * Q = ε • (Q * matrixInProof_33 A) →
    ε * (matrixInProof_33 A * matrixInProof_33 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, b1Impl, H⟩ := hcCardFactorial κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := cardFactorial_6 κ c hc R₀ hR hκ hcR
  refine ⟨C, b1Impl, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem mulBoundInProof_53 (s3Impl : NumberFieldIndepConditionCondition) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), submoduleInProof_3 c Q χ → submoduleInProof_3 c Q' χ' → 0 < ν → Q * matrixInProof_33 B' = (Q' * matrixInProof_33 B)ᵀ →
    2 * (matrixInProof_33 B' * matrixInProof_33 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, b1Impl, H⟩ := mulBoundInProof_200 (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, b1Impl, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : matrixInProof_33 (fromBlocks 0 B' B 0) = fromBlocks 0 (matrixInProof_33 B') (matrixInProof_33 B) 0 := by
    simp [matrixInProof_33, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((s3Impl κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (matrixInProof_33 B), two_mul] using h2

end

theorem existsSubmoduleMatrix_2 (s3Impl : NumberFieldIndepConditionCondition) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ SiegelOptimalBounds.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : Pt g,
    MatrixIsSymmHermiteHermiteData c τ → ∃ χ, submoduleInProof_3 c' (matrixInProof_17 τ ⊗ₖ (matrixInProof_17 τ)⁻¹) χ := by
  obtain ⟨a, b1Impl, ha, H⟩ := cardFactorial_3 g c hc R₀ hR hκ hcR
  obtain ⟨b, b2Impl, hb, H'⟩ := cardFactorial_6 (idealMvPowerSeries_2 g) a ha _ (hR.E 2) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_14 hR hκ)) b1Impl
  rw [SiegelOptimalBounds.addIdentity_3] at b2Impl
  have := lt_min ha hb
  exact ⟨_, SiegelOptimalBounds.xLeAdd (k := 3) hR (by have := SiegelOptimalBounds.minLeR (SiegelOptimalBounds.castLeRBound (k := 3) b1Impl) (SiegelOptimalBounds.castLeRBound b2Impl); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    pow_pos this 2, fun τ h => ⟨_, ((s3Impl _ _ _ _ _ this ((s3Impl _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((s3Impl _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem hcMulBound (h1 : coefficientNormImpl) (h2 : TendstoFilterCondition) (h5 : LieSubmoduleCondition) (s3Impl : NumberFieldIndepConditionCondition) : ContainsSpecialLinearLieCondition_11 := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', b1Impl, hc', w⟩ := existsSubmoduleMatrix_2 (g := g) s3Impl hc hR hκ hcR
  obtain ⟨C, b2Impl, H⟩ := mulBoundInProof_53 (κ := idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) s3Impl hc' (hR.E 4) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_143 hR hκ)) b1Impl
  rw [SiegelOptimalBounds.addIdentity_3] at b2Impl
  refine ⟨C * (2 * (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) + 1)), SiegelOptimalBounds.mulLeAdd_6 (k := 11) hR (SiegelOptimalBounds.castLeRBound b2Impl) (by positivity) (by have := SiegelOptimalBounds.up (k := 11) (SiegelOptimalBounds.cardBound_43 hR hκ); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear b1Impl b2Impl hcR hκ hR
  obtain ⟨χ, w1Impl⟩ := w τ r
  obtain ⟨χ', w2Impl⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨q1Impl, q2Impl, q3Impl, -⟩ : (∀ Y, eNNRealIdentity (matrixInProof_33 v) Y ∈ submoduleInProof_2 𝔷) ∧ (∀ Y ∈ submoduleInProof_2 𝔷, eNNRealIdentity (matrixInProof_33 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (eNNRealIdentity (matrixInProof_33 v) Y * Z).trace = (Y * eNNRealIdentity (matrixInProof_33 v) Z).trace) ∧ _ := q D v p
  have D0Impl : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have kroneckerMapEqTrace : ∀ P Q : matrixSymplecticGroup g ℤ, matrixInProof_33 (P ⊗ₖ Qᵀ) = matrixInProof_33 P ⊗ₖ (matrixInProof_33 Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have i1Impl := mulEqOne_13 γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) + 1) * D ^ 2) w1Impl w2Impl (by positivity) (aIdentity_68 fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← singleEqMatrix (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), mulMemP, mulIdentity_130, transpose_transpose, ← mul_assoc C] at this
  · simp only [mulIdentity_21, kroneckerMapEqTrace, mulMemP, mulIdentity_130, transpose_transpose]
    rw [countableLeIntermediateField h1 r.1 (submoduleIffLinearMap hz.2.1 (q1Impl _)), countableLeIntermediateField h1 r'.1 (conjIdentity_2 γ (submoduleIffLinearMap hz.2.1 (q1Impl _))), toRIdentity h2 γ hw.1]
    have k : ∀ W ∈ submoduleInProof_2 𝔷, (ofRealIdentity τ' - ofRealIdentity τ) * W = W * (ofRealIdentity τ' - ofRealIdentity τ) := fun W hW => mulIdentity_32 (fun B hB =>
      (mulIdentity_32 (fun A hA => by rw [← toRIdentity_2, ← toRIdentity_2, hc A hA B hB]) hw.2).symm) hW
    have k1Impl : ∀ W ∈ submoduleInProof_2 𝔷, ofRealIdentity τ' * W * ofRealIdentity τ' = ofRealIdentity τ * W * ofRealIdentity τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - ofRealIdentity τ' * k W hW +
        k W hW * ofRealIdentity τ' - k _ (mulMemSubmodule_2 hz hW)
    have k2Impl : ∀ Y Z, D * (ofRealIdentity τ * eNNRealIdentity (matrixInProof_33 v) Y * ofRealIdentity τ * Z).trace =
        (ofRealIdentity τ * eNNRealIdentity (matrixInProof_33 v) Y * (ofRealIdentity τ * eNNRealIdentity (matrixInProof_33 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← q3Impl, q2Impl _ (q0 _ (q1Impl Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ D0Impl.ne' ?_
    rw [k2Impl, trace_mul_comm, ← k2Impl, ← k1Impl _ (q1Impl Y), ← mul_assoc _ _ (matrixInProof_33 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * matrixInProof_33 γ⁻¹.1 * matrixInProof_33 γ.1 = x from fun x => by
      rw [mul_assoc, i1Impl, mul_one]]
  · have e : matrixInProof_33 v * matrixInProof_33 v = (D : ℝ) • matrixInProof_33 v := Matrix.ext fun p q => by
      rw [← singleEqMatrix (matrixInProof_33 v * matrixInProof_33 v), mulMemP, q2Impl _ (q1Impl _), Matrix.smul_apply, singleEqMatrix, Matrix.smul_apply]
    have := traceLeCard (P := (D : ℝ)⁻¹ • matrixInProof_33 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ D0Impl.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ D0Impl] at this
    rw [mulIdentity_21, mulIdentity_21, kroneckerMapEqTrace, kroneckerMapEqTrace, mul_assoc (matrixInProof_33 v), ← mul_assoc _ _ (matrixInProof_33 v), ← mul_kronecker_mul,
      ← transpose_mul, i1Impl, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this D0Impl.le]

theorem submoduleLePow_12 (h1 : coefficientNormImpl) (h3 : SubmoduleFinrankCondition) (h4 : ModelSequenceOfBlowupsCondition) (d1 : StdIntermediateFieldCondition) (z2Impl : ThetaFunctions.ContainsSpecialLinearCardCondition_21) (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ SiegelOptimalBounds.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), SubSubmoduleCondition 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, SubringIsHomogeneousOneData Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ submoduleInProof_2 𝔷) ∧ MatrixSubmoduleCondition (mulEqDiagonal 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, hAevalEqDFunLike, H⟩ := liftExistsNatGe g c hc R₀ hR hκ hcR
  obtain ⟨b, hCardEqPolynomialIdentity, Z⟩ := z2Impl (idealMvPowerSeries_2 g) _ (hR.E 1) (SiegelOptimalBounds.cardBound_14 hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, s3Impl, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, SiegelOptimalBounds.polynomialIdentity_2 (k := 13) hR (by have := SiegelOptimalBounds.up (k := 13) hCardEqPolynomialIdentity; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear hAevalEqDFunLike hCardEqPolynomialIdentity hcR hκ hR
  obtain ⟨𝔷, z1Impl, powMemAddSubmonoid⟩ := s3Impl (mulEqDiagonal 𝔫)
  have n' : SubSubmoduleCondition (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (submoduleIdentity_4 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (toRMemSubmodule hA.1), (powMemAddSubmonoid _).2 fun B hB => by
      have k := (powMemAddSubmonoid _).1 (toRMemSubmodule hA.2)
      linear_combination (norm := noncomm_ring) ofRealIdentity τ * k B hB - k B hB * ofRealIdentity τ -
        mulIdentity_32 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, b1Impl, b2Impl⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * derivationInProof _ + derivationInProof _ * A = 0
      rw [← zero_sub, derivationIdentity_5, oneApplyCastInjectiveEq, show derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, SubringIsHomogeneousOneData]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (z1Impl A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have x2Impl : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((z1Impl B).1 hB.2 A hA).symm, fun Y y1Impl y2 => (submoduleIdentity_4 h4 _ _).ge
    ⟨(s2 Y).2 y1Impl, (powMemAddSubmonoid Y).2 y2⟩, b1Impl, b2Impl.trans (up x2Impl (by positivity) (up x2Impl (by positivity)
      (up x2Impl (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem leRfl_18 (h1 : coefficientNormImpl) (h2 : TendstoFilterCondition) (h3 : SubmoduleFinrankCondition) (h4 : ModelSequenceOfBlowupsCondition) (h5 : LieSubmoduleCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (h12 : SymplecticGroupSubDepCondition)
    (leCiSupBddAboveRangeLe : SiegelOptimalBounds.ContainsSpecialLinearCondition_5) (d1 : StdIntermediateFieldCondition) (z2Impl : ThetaFunctions.ContainsSpecialLinearCardCondition_21) (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) (ta : ContainsSpecialLinearLieCondition_11) (tb : IntermediateFieldAlgebraicCondition_3) : ContainsSpecialLinearCardCondition_36 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, hValuePos_27, Ha⟩ := submoduleLePow_12 (g := g) h1 h3 h4 d1 z2Impl liftExistsNatGe hc hR hκ hcR
  obtain ⟨C1, hAevalEqDFunLike, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨C2Impl, hCardEqPolynomialIdentity, H2⟩ : ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 12 R₀ ∧ SiegelOptimalBounds.FlipConditionCondition g c C := ⟨_, le_rfl, leCiSupBddAboveRangeLe g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', hCardEqPolynomialIdentity_2, hc', w⟩ := cardFactorial_3 g c hc R₀ hR hκ hcR
  obtain ⟨fEqFinrank, hFinrankEqBy_7, H3Impl⟩ := hcCardFactorial (idealMvPowerSeries_2 g) c' hc' _ (hR.E 2) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_14 hR hκ)) hCardEqPolynomialIdentity_2
  rw [SiegelOptimalBounds.addIdentity_3] at hFinrankEqBy_7
  obtain ⟨k, hLeRflIdentity_8, hk⟩ : ∃ k : ℕ, k ≤ SiegelOptimalBounds.E 12 R₀ ∧ max (max C1 C2Impl) (max fEqFinrank 1) < 2 ^ k := ⟨_, le_rfl,
    SiegelOptimalBounds.xLtPow (max_le (max_le hAevalEqDFunLike hCardEqPolynomialIdentity) (max_le (SiegelOptimalBounds.castLeRBound hFinrankEqBy_7) (inv_one.symm.trans_le (hR.E 12).rBound_11)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, SiegelOptimalBounds.polynomialIdentity_2 (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := SiegelOptimalBounds.up (k := 14) hLeRflIdentity_8; have := SiegelOptimalBounds.cardLeMinpoly 14 hκ; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), fun τ X Y r => ?_⟩
  clear hValuePos_27 hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 hFinrankEqBy_7 hLeRflIdentity_8 hcR hκ hR
  obtain ⟨S, S1, S2Impl⟩ := countImpl ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : Pt g) =>
    ∃ 𝔩, SubSubmoduleCondition 𝔩 p ∧ AddSubmonoidFormIsHomogeneousData 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      IntermediateFieldMatrixSubmoduleData 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • ofRealIdentity p - eNNRealIdentity (matrixInProof_33 (of fun i j => d (some (.inl (i, j))))) (ofRealIdentity τ) ∈ submoduleInProof_2 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ ⟨lieInProof_138, q1Impl, q2Impl, q3Impl, -, q5⟩
    obtain rfl := le_antisymm (xLeMul h3 h5 p1 q1Impl p2 q2Impl) (xLeMul h3 h5 q1Impl p1 q2Impl p2)
    refine tb g 𝔩 _ q p q1Impl ⟨p1.1, ((submoduleInProof_2 𝔩).smul_mem_iff primrecGtPair).1 ?_⟩ q3Impl p3Impl
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem primrecGt q5)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ X := X.cast_nonneg
  have ContainsSpecialLinearPtsCondition : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, z1Impl, powMemAddSubmonoid, finCasesExacts, connInProof, connInProof_2⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, idealSpan⟩ := ((h5 g 𝔷 τ z1Impl).2.2.2.1 D).1 connInProof
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, cjImpl⟩ := a1 𝔫
  obtain ⟨-, a3, a4Impl⟩ := a2 _ _ cjImpl
  have n' := (a4Impl τ' hw.1).1 ((h9Impl g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', b1Impl, b2Impl⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := arithmeticActionInProof_6 h2 cjImpl hw.1 p
  refine S2Impl (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, b2Impl⟩, p', by simpa using connInProof.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := connInProof_2.trans (pow_le_pow_right₀ x1 a.le_succ)
    have e3Impl := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans e3Impl)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 z1Impl powMemAddSubmonoid hw r' idealSpan j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← mulIdentity_130, ← mulMemP, singleEqMatrix] at this
    · exact fin (b1Impl i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ xNeZeroIsHomogeneousXNotMem (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := submoduleIffLinearMap n'.2.1 (toRMemSubmodule p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toRDerivation] at s s'
      have e : (matrixInProof_33 (γ.1 * t * γ⁻¹.1))ᵀ * matrixInProof_17 (arithmeticActionImpl γ.1 τ') =
          -(matrixInProof_17 (arithmeticActionImpl γ.1 τ') * matrixInProof_33 (γ.1 * t * γ⁻¹.1)) := by
        rw [matrixInProof_17]
        linear_combination (norm := noncomm_ring) -(s * ofRealIdentity (arithmeticActionImpl γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (H3Impl _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans e3Impl))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (matrixInProof_17 _), nonsing_inv_mul_cancel_left _ _ u,
          ← mulIdentity_21, trace_neg, ← toRDerivation, toREqTrace, derivationEqTrace, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, mulInvRoot, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, mulInvRoot, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (matrixInProof_17 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - eNNRealIdentity (matrixInProof_33 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [mulIdentity_21, mulMemP, show matrixInProof_33 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (matrixInProof_33 γ.1)
      (matrixInProof_33 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, mulIdentity_130, transpose_transpose,
      toRIdentity h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine submoduleMembership_48 cjImpl ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (existsMvPolynomialAeval h1 h5 h10Impl h z1Impl powMemAddSubmonoid finCasesExacts idealSpan)

theorem powBoundInProof_1156 (h4 : ModelSequenceOfBlowupsCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h11Impl : LieSubmoduleSubmoduleCondition_3) (z2Impl : ThetaFunctions.ContainsSpecialLinearCardCondition_21) (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ SiegelOptimalBounds.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, MatrixIsSymmHermiteHermiteData c τ₁ → SubSubmoduleCondition 𝔫 τ → 𝔫 ≤ subDep τ → τ₁ ∈ submoduleSubmodule 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X →
      EncArrTopEncData τ₁ N₁ → ∃ N, EncArrTopEncData τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, hAevalEqDFunLike, H⟩ := liftExistsNatGe g c hc R₀ hR hκ hcR
  obtain ⟨b, hCardEqPolynomialIdentity, Z⟩ := z2Impl (idealMvPowerSeries_2 g) _ (hR.E 1) (SiegelOptimalBounds.cardBound_14 hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, SiegelOptimalBounds.polynomialIdentity_2 (k := 13) hR (by have := SiegelOptimalBounds.up (k := 13) hCardEqPolynomialIdentity; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear hAevalEqDFunLike hCardEqPolynomialIdentity hcR hκ hR
  have n1 := ((h9Impl g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : IntegralIdentityLogCondition 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [SubringIsHomogeneousOneData, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (ofRealIdentity τ₁) (ofRealIdentity τ) ▸ sub_mem
      (submoduleBound (lieInProof_138 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((submoduleIdentity_4 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (submoduleBound (lieInProof_138 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ X := X.cast_nonneg
  have inlInr_2 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have x2Impl : 2 ≤ x := by linarith
  have x1 := one_le_two.trans x2Impl
  have normEqCastGt := fun a => pow_nonneg (zero_le_one.trans x1) a
  have finsuppAntidiagIffDegree : ∀ {U : Set (matrixSymplecticGroup g ℚ)} {y : ℝ} {e a a' : ℕ}, ThetaFunctions.MatrixDerivationCondition U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → ThetaFunctions.MatrixDerivationCondition U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => finsuppAntidiagIffDegree (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) xNeZeroIsHomogeneousXNotMem
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := finsuppAntidiagIffDegree ((H 𝔨 τ₁ ((h11Impl g τ₁).2.1 𝔨 a1).1).1 N₁ r d') inlInr_2
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have s3Impl := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (normEqCastGt _)
    (up x2Impl (normEqCastGt _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have s4Impl := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert s3Impl using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (normEqCastGt _) (up x2Impl (normEqCastGt _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, b1Impl, b2Impl⟩ := (H 𝔥 τ ((h11Impl g τ).2.1 𝔥 ad).1).2 _ (normEqCastGt _)
    ((Z _ (normEqCastGt _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) s4Impl).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, b1Impl⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (ofRealIdentity τ₁) (ofRealIdentity τ) ▸ add_mem
      (submoduleBound hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ b2Impl.trans (up x2Impl (normEqCastGt _) le_rfl κ)

theorem powBoundInProof_896 (h2 : TendstoFilterCondition) (h4 : ModelSequenceOfBlowupsCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h11Impl : LieSubmoduleSubmoduleCondition_3) (h12 : SymplecticGroupSubDepCondition) (z2Impl : ThetaFunctions.ContainsSpecialLinearCardCondition_21) (subgroupInProof_2 : subgroupInProof_6)
    (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ))
    {R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ SiegelOptimalBounds.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, SubSubmoduleCondition 𝔫 τ → 𝔫 ≤ subDep τ → τ₁ ∈ submoduleSubmodule 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X →
      EncArrTopEncData τ₁ N₁ → ∃ N, EncArrTopEncData τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := powBoundInProof_1156 (g := g) h4 h9Impl h11Impl z2Impl liftExistsNatGe hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, cjImpl⟩ := a1 𝔫
  obtain ⟨-, a3, a4Impl⟩ := a2 _ _ cjImpl
  obtain ⟨ackBound_2, -, -, ackBound_3, -⟩ := a4Impl τ n.1
  have u : IsUnit (derivationInProof γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, b1Impl, b2Impl⟩ := H 𝔩 _ _ X N₁ r (ackBound_2 n) (fun A hA => by
    have e : derivationInProof γ.1 * ((derivationInProof γ.1)⁻¹ * (A * derivationInProof γ.1)) * (derivationInProof γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((cjImpl _).2 (e.symm ▸ hA)))) (ackBound_3.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((subgroupInProof_2 g γ τ₁).1 N₁ x)
  have := (subgroupInProof_2 g γ⁻¹ _).1 N b1Impl
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← mulIdentity_12, mulInvRoot, oneIdentity_5,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, b2Impl⟩

theorem cardBound_189 (h4 : ModelSequenceOfBlowupsCondition) (h11Impl : LieSubmoduleSubmoduleCondition_3) (d1 : StdIntermediateFieldCondition) (z2Impl : ThetaFunctions.ContainsSpecialLinearCardCondition_21) (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) (impLieMem : MinpolyIdentitySubDepCondition) : ContainsSpecialLinearLieCondition_7 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, hAevalEqDFunLike, H⟩ := liftExistsNatGe g c hc R₀ hR hκ hcR
  obtain ⟨b, hCardEqPolynomialIdentity, Z⟩ := z2Impl (idealMvPowerSeries_2 g) _ (hR.E 1) (SiegelOptimalBounds.cardBound_14 hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, s3Impl, s4Impl⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, SiegelOptimalBounds.polynomialIdentity_2 (k := 13) hR (by have := SiegelOptimalBounds.up (k := 13) hCardEqPolynomialIdentity; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun 𝔩 τ N X r h d hX smImpl => ?_⟩
  clear hAevalEqDFunLike hCardEqPolynomialIdentity hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := s3Impl (mulEqDiagonal (subDep τ))
  obtain ⟨𝔷, z1Impl, -⟩ := s3Impl (mulEqDiagonal 𝔢)
  obtain ⟨m1, -⟩ := s4Impl τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ ofRealIdentity τ * toR A = toR A * ofRealIdentity τ := fun A => (e1 A).trans
    ⟨fun h => (mulIdentity_32 (fun B hB => by rw [← toRIdentity_2, h B hB, toRIdentity_2]) m1.2.2).symm,
      fun h B hB => (mulIdentity_565 h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (z1Impl b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : IntegralIdentityLogCondition 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), submoduleBound (lieInProof_138 := 𝔥) (fun A hA => by
      obtain ⟨B, b1Impl, b2Impl⟩ := (impLieMem g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 b1Impl)
      exact Submodule.mem_sup.2 ⟨B, b1Impl, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 b2Impl, (z1Impl _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have xNeZeroIsHomogeneousXNotMem := N.cast_nonneg.trans hX
  have x2Impl : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans x2Impl
  have normEqCastGt := fun a => pow_nonneg (zero_le_one.trans x1) a
  have finsuppAntidiagIffDegree : ∀ {U : Set (matrixSymplecticGroup g ℚ)} {y : ℝ} {a a' : ℕ}, ThetaFunctions.MatrixDerivationCondition U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → ThetaFunctions.MatrixDerivationCondition U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace smImpl : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔢) X := by
    convert smImpl using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -ofRealIdentity τ * toR A = toR A * -ofRealIdentity τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔷) ((X + 2) ^ b) := by
    convert ((Z X xNeZeroIsHomogeneousXNotMem).2.2 𝔢.toSubmodule ⊥ smImpl fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (z1Impl A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔰) ((X + 2) ^ b) := by
    convert (Z X xNeZeroIsHomogeneousXNotMem).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * derivationInProof _ + derivationInProof _ * A = 0
    rw [← zero_sub, derivationIdentity_5, oneApplyCastInjectiveEq, show derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, SubringIsHomogeneousOneData]
  have t3Impl := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (finsuppAntidiagIffDegree (a := 1) smImpl xNeZeroIsHomogeneousXNotMem (by linarith)
    (Nat.le_add_left 1 b)) (finsuppAntidiagIffDegree t1 (normEqCastGt _) le_rfl b.le_succ)).2.1 (by positivity) (up x2Impl (normEqCastGt _) le_rfl b)
    (Nat.le_add_right _ b)
  have univPiFinset := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (finsuppAntidiagIffDegree t2 (normEqCastGt _) le_rfl
    (Nat.le_add_left b _)) t3Impl).2.1 (by positivity) (up x2Impl (normEqCastGt _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', b1Impl, b2Impl⟩ := (H 𝔥 τ ((h11Impl g τ).2.1 𝔥 ad).1).2 _ (normEqCastGt _) ((Z _ (normEqCastGt _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (finsuppAntidiagIffDegree ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) univPiFinset).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, b1Impl⟩, b2Impl.trans (up x2Impl (normEqCastGt _) le_rfl κ)⟩

theorem univPiFinset_2 (h2 : TendstoFilterCondition) (d1 : StdIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) : BaseContainsSpecialLinearCondition := fun g M c 𝒯 b hM R₀ hR hAevalEqDFunLike hCardEqPolynomialIdentity => by
  classical
  have MvPolynomialCondition_2 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (toLexInProof g M → toLexInProof g M)) ×ˢ
    Fintype.piFinset fun _ : toLexInProof g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have hCardEqPolynomialIdentity_2 : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, hCardEqPolynomialIdentity_2.trans (SiegelOptimalBounds.integralBoundEqMin hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a4Impl⟩ := f1 k (toLexInProof g M × toLexInProof g M) (fun p => matrixIdentity_3 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * spanBound M w.2 (w.1.1 p.2) / (w.1.2 p.1 * spanBound M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, padicAlgCl_21, v⟩ := m.val
      obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := z2Impl τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff MvPolynomialCondition_2.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 x2Impl using fun c : toLexInProof g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (spanBound M τ c) = κ / s * (ξ c / ζ (f c) * spanBound M (arithmeticActionImpl γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using z1Impl (f c)
        rw [x2Impl] at this
        rw [s2, show σ (spanBound M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticActionImpl γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset MvPolynomialCondition_2 _).2 (by rw [div_pow, x1, z1Impl, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [matrixIdentity_3, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero padicAlgCl_21 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => a4Impl (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end SiegelModularVarieties.MumfordTateBounds.T
