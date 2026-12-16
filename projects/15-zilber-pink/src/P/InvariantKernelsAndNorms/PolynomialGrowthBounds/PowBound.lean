import P.SiegelSubdomainBounds.SiegelReductionTheory.PNoncommRing
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AckAckAckLtAckMaxAddTwo
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds SiegelModularVarieties.MumfordTateBounds.T IntermediateField
open W (PowLePowRightOneLeTwoCondition CardCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : Pt g} {V : Fin m → matrixSymplecticGroup g ℤ}
theorem addBound_425 (g : ℕ) {c : ℝ} (hc : 0 < c) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.idealMvPolynomial_2 c)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.subringInProof_5 fun (C : ℕ) => ∀ (τ : Pt g) (A : matrixSymplecticGroup g ℤ) (N : ℕ), MatrixIsSymmHermiteHermiteData c τ → derivationInProof A ∈ subringMatrix_4 τ → traceLeMul A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  have io := PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval (PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.matrixInProof_73 (le_refl (g + g)))
  obtain ⟨c', hc', s4Impl⟩ := PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.s4Impl g c hc
  obtain ⟨C, cardGt⟩ := PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.cardGt (idealMvPowerSeries_2 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, j1Impl, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 τ r.1
  replace j1Impl : _ = _ := j1Impl
  have mvPolynomialInProof_22 : matrixInProof_33 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have jjImpl := J_squared (Fin g) ℝ
  have ad : ∀ A : matrixSymplecticGroup g ℤ, matrixInProof_33 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (matrixInProof_33 A)ᵀ * J _ ℝ) := fun A => by
    rw [← mvPolynomialInProof_22, show (matrixInProof_33 A)ᵀ = matrixInProof_33 Aᵀ from rfl, ← mulIdentity_21, ← mulIdentity_21]
    exact Matrix.map_neg _ (by simp) _
  have k1Impl : ∀ A : matrixSymplecticGroup g ℤ, derivationInProof A ∈ subringMatrix_4 τ → derivationInProof (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ subringMatrix_4 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [toRDerivation, transpose_mul, transpose_mul] at this
    change _ = _
    rw [toRDerivation, ad]
    have gcdCondition_10 : J (Fin g) ℝ * (ofRealIdentity τ)ᵀ + ofRealIdentity τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (ofRealIdentity τ)ᵀ * jjImpl + jjImpl * ofRealIdentity τ * J (Fin g) ℝ -
        J (Fin g) ℝ * j1Impl * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (matrixInProof_33 A)ᵀ * j1Impl - gcdCondition_10 * (matrixInProof_33 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have k2Impl : ∀ A : matrixSymplecticGroup g ℤ, derivationInProof A ∈ subringMatrix_4 τ → (matrixInProof_17 τ)⁻¹ * (matrixInProof_33 A)ᵀ * matrixInProof_17 τ = matrixInProof_33 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := k1Impl A h
    rw [toRDerivation] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (matrixInProof_33 (-_)) j2Impl.det_pos.ne'.isUnit, matrixInProof_17, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -jjImpl * (matrixInProof_33 A)ᵀ * J (Fin g) ℝ * ofRealIdentity τ
  refine (cardGt _ _ (N + 1) {A | derivationInProof A ∈ subringMatrix_4 τ ∧ traceLeMul A ≤ N} (s4Impl τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨k1Impl A a1, le_of_eq_of_le ?_ a2⟩, (k2Impl A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k2Impl A hA.1, ← mulIdentity_21, ← toRDerivation, T.toREqTrace, derivationEqTrace, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [traceLeMul, traceLeMul, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem powBoundInProof_798 (base : PureShimuraBounds.SizeBounds.SubringBaseCondition) (g : ℕ) {c : ℝ} (hc : 0 < c) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.idealMvPolynomial_2 c)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 4) PureShimuraBounds.SizeBounds.subringInProof_5 fun (κ : ℕ) => ∀ (τ : Pt g) m (V : Fin m → matrixSymplecticGroup g ℤ) (N : ℕ), MatrixIsSymmHermiteHermiteData c τ →
    (∀ k, derivationInProof (V k) ∈ subringMatrix_4 τ ∧ traceLeMul (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    ofRealIdentity τ ∈ Submodule.span ℝ (Set.range fun k => matrixInProof_33 (V k)) → ∃ N', EncArrTopEncData τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := addBound_425 g hc
  have io := PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval (PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.matrixInProof_73 (le_refl (g + g)))
  obtain ⟨b, Z⟩ := PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.z2Impl (idealMvPowerSeries_2 g)
  obtain ⟨κ, H⟩ := PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.liftExistsNatGe (liftExistsNatGe submoduleInProof_102 (minLtMin coefficientNormInProof_2 analyticAtValuationSubring submoduleInProof_102 matrixInProof_150 kroneckerMapInProof mvPolynomialInProof_101 hcMin) ThetaFunctions.Z.z1Impl) g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (submoduleIdentityLie g).2.1
  have ad : IntegralIdentityLogCondition (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (submoduleIdentity_4 submoduleIdentityLie _ _).ge ⟨a2, (s2 _).2 ((coefficientNormInProof_2 g).1 τ r.1).2.1⟩⟩
  have inlInr_2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have x2Impl : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans x2Impl
  have t2 : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔰) ((N + 2) ^ b) := by
    convert (Z N inlInr_2).2.1 _ (jSquaredOneApply coefficientNormInProof_2 base (inrLeCard coefficientNormInProof_2) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * derivationInProof _ + derivationInProof _ * A = 0
    rw [← zero_sub, derivationIdentity_5, T.oneApplyCastInjectiveEq, show derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, SubringIsHomogeneousOneData]
  obtain ⟨N', b1Impl, b2Impl⟩ := (H _ τ ((submoduleCoefficientNorm g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((starRingEndEqPadicAlgCl C 1 x2Impl).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, b1Impl⟩,
    b2Impl.trans (T.up x2Impl (by positivity) (T.up x2Impl (by positivity) le_rfl b) κ)⟩
end PureShimura.InvariantKernel.T
