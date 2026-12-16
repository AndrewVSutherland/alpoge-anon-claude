import P.PureShimuraVarieties.AdicGaloisImages.IsComplCast
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.PureShimuraVarieties.AdicGaloisImages.IsHomogeneousIdentity
import P.PureShimuraVarieties.AdicGaloisImages.JacPosDef

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages.ContinuousIdMapMatrixApplyTheory
open Matrix PureShimura.L
theorem cardEqNatDegree : PolynomialIsIntegralCondition := fun ℓ _ j h => monicEqNatDegree_9 ℓ j h
section
variable {n d : ℕ} {R : Type} [CommRing R] (L : LieLattice n) {μ : Fin d → FlipCondition d ℤ} (s1 : ∀ k l s, μ k s l = μ l s k)
  (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s)
def valuationStrictBound_2 : LieLattice (n * d) where
  c p := kroneckerMapEqTrace (L.c (eq n d p).1) (μ (eq n d p).2)
  alt p q r := (congrArg₂ (· * ·) (L.alt (eq n d p).1 (eq n d q).1 (eq n d r).1) (s1 (eq n d p).2 (eq n d q).2 (eq n d r).2)).trans
    (neg_mul _ _)
  jac _ _ := mulEqSum_7 L.jac s1 s2 _ _ _ _
theorem castTraceGt {u : MatrixMvPolynomialCondition d ℤ} (s3Impl : ∑ k, u k • μ k = 1) (x : MatrixMvPolynomialCondition n R) :
    ad (valuationStrictBound_2 L s1 s2) R (isAlgClosedIsLocalRing 1 (fun k => (u k : R)) *ᵥ x) = kroneckerMapEqTrace (ad L R x) 1 := castInProof_31 s3Impl x
theorem traceIdentity_74 : isKillingDistinct (valuationStrictBound_2 L s1 s2) R = kroneckerMapEqTrace (isKillingDistinct L R) (of fun k l => (((μ k * μ l).trace : ℤ) : R)) := Matrix.ext fun p q => by
  show (((kroneckerMapEqTrace (L.c (eq n d p).1) (μ (eq n d p).2) * kroneckerMapEqTrace (L.c (eq n d q).1) (μ (eq n d q).2)).trace : ℤ) : R) = _
  rw [matrixEqMul_37, traceIdentity_44, Int.cast_mul]
  rfl
end
theorem cardGtPts : IsAlgClosedCondition_2 := fun D f m _ r => by
  obtain ⟨μ, u, w, s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder, valuationSubringMembership⟩ := matrixEqAeval m r
  have pt : ∀ y ∈ pts D.L, isAlgClosedIsLocalRing 1 (fun k => (u k : ℝ)) *ᵥ y ∈ pts (valuationStrictBound_2 D.L s1 s2) := fun y h => by
    refine ⟨?_, ?_⟩ <;> rw [castTraceGt D.L s1 s2 s3Impl]
    · rw [pow_three, matrixEqMul_37, matrixEqMul_37, ← pow_three, h.1, mul_one, mul_one]
      exact map_neg (algebraMapMemV _) _
    · rw [matrixEqPow_17, traceIdentity_74, matrixEqMul_37, mul_one]
      exact posDefInProof_15 h.2 valuationSubringMembership
  refine ⟨⟨_, valuationStrictBound_2 D.L s1 s2, _, pt _ D.mem⟩, isAlgClosedIsLocalRing 1 u, kroneckerMapEqTrace 1 w, ⟨fun x => ?_, fun y h => ?_⟩, sumIdentity_412 s4Impl,
    ⟨m, (Polynomial.aeval_algHom_apply (matrixInProof_58 D.n _) w f).trans (by rw [cardGt, map_zero])⟩, sumGt_38 synthInstanceCheckSynthOrder⟩
  · show (isAlgClosedIsLocalRing 1 u).map Int.cast * _ = ad (valuationStrictBound_2 D.L s1 s2) ℚ ((isAlgClosedIsLocalRing 1 u).map Int.cast *ᵥ x) * (isAlgClosedIsLocalRing 1 u).map Int.cast
    rw [matrixCast_6, castTraceGt D.L s1 s2 s3Impl, mulIdentity_226, mulIdentity_599, one_mulVec, one_mul, mul_one]
  · have e : ((isAlgClosedIsLocalRing (1 : FlipCondition D.n ℤ) u).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = isAlgClosedIsLocalRing 1 fun k => (u k : ℝ) :=
      (Matrix.ext fun _ _ => Rat.cast_intCast _).trans (matrixCast_6 u)
    refine (congrArg (fun M => M *ᵥ y ∈ hermitianDomain (valuationStrictBound_2 D.L s1 s2) _) e).mpr ?_
    have k : Continuous fun x : MatrixMvPolynomialCondition D.n ℝ => isAlgClosedIsLocalRing 1 (fun k => (u k : ℝ)) *ᵥ x := continuous_const.matrix_mulVec continuous_id
    exact (isPreconnected_connectedComponentIn.image _ k.continuousOn).subset_connectedComponentIn (F := pts (valuationStrictBound_2 D.L s1 s2))
      ⟨_, mem_connectedComponentIn D.mem, rfl⟩ (Set.image_subset_iff.2 fun x q => pt x (connectedComponentIn_subset _ _ q)) ⟨y, h, rfl⟩

section
variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {R S : Type} [CommRing R] [CommRing S]
theorem mapMatrixIdentity_8 (f : R →+* S) (x : MatrixMvPolynomialCondition n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp [ad, Matrix.sum_apply]
theorem mulIdentity_1560 (f : R →+* S) {α : Matrix (Fin m) (Fin n) R} (h : ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α) (x) :
    α.map f * ad L S x = ad L' S (α.map f *ᵥ x) * α.map f := by
  refine natDegreeNeEval (mulLeftLinearMap _ S (α.map f) ∘ₗ matrixInProof_14 L S) (mulRightLinearMap _ S (α.map f) ∘ₗ matrixInProof_14 L' S ∘ₗ (α.map f).mulVecLin) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, mapMatrixIdentity_8] at this
  rwa [show f ∘ (α *ᵥ Pi.single i 1) = α.map f *ᵥ (f ∘ Pi.single i 1) from funext (f.map_mulVec α _), singleIdentity_94] at this
theorem mulIdentity_1460 (f : R →+* S) {Ω : FlipCondition n R} (h : ∀ x, Ω * ad L R x = ad L R x * Ω) (x) : ad L S x * Ω.map f = Ω.map f * ad L S x := by
  refine natDegreeNeEval (LinearMap.mulRight S (Ω.map f) ∘ₗ matrixInProof_14 L S) (LinearMap.mulLeft S (Ω.map f) ∘ₗ matrixInProof_14 L S) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1)).symm
  simp only [Matrix.map_mul, mapMatrixIdentity_8, singleIdentity_94] at this
  exact this
theorem valueEqZero_120 {T : FlipCondition n R} (b : ∀ x, ad L R x * T = T * ad L R x) (x : MatrixMvPolynomialCondition n R) : ad L R (T *ᵥ x) = T * ad L R x :=
  mulVec_injective (funext fun z => by rw [mulVecDotProductEq, mulVec_mulVec, b, ← mulVec_mulVec, mulVecDotProductEq z, mulVec_neg, neg_neg, mulVec_mulVec])
end
theorem finrankBound : MvPolynomialExpCondition := fun ℓ _ j D D₁ f ι Ω θ T P B z ir G hq => by
  obtain ⟨S, u1, primrecGtUnpair⟩ := matrixEqPow_20 B.bas (Int.castRingHom ℚ_[ℓ])
  let _ := j.toAlgebra
  obtain ⟨Q, q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := sMemEval (θ := θ) (B.rel.1.map (Int.castRingHom ℚ_[ℓ])) ir ((polynomialEqEval_3 f θ).trans z)
    (B.rel.1.natDegree_map _) (polynomialEqZero_15 B.rel.2) u1 primrecGtUnpair
  have hm := mulIdentity_1560 (Rat.castHom ℚ_[ℓ]) B.hom.1
  have e0 : (ι.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℚ_[ℓ]) = ι.map (Int.castRingHom ℚ_[ℓ]) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ce := mulIdentity_1460 (Int.castRingHom ℚ_[ℓ]) B.cenImpl
  have q0 := q1Impl 0
  rw [e0] at hm
  rw [pow_zero, pow_zero, one_smul, Matrix.one_mul] at q0
  rw [show algebraMap ℚ_[ℓ] ℂ = j from rfl] at q0 q1Impl q2Impl q3Impl q4Impl q5
  choose P₁ hP using fun k => q5 (P k) (hq k)
  have mv : ∀ {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℚ_[ℓ]) x, j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := fun A x => funext (j.map_mulVec A x)
  have aevalMemSubmodule : ∀ x, Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q := fun x => by
    rw [← one_mulVec x, ← u1, Matrix.sum_mulVec]
    refine Finset.sum_induction _ (fun x => Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q) (fun x y a b => ?_) ?_ fun k _ => ?_
    · rw [addIdentity_2, Matrix.map_add _ (map_add j), Matrix.mul_add, a, b, show j ∘ (x + y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _,
        mulVec_add, addIdentity_2, Matrix.add_mul]
    · rw [valueEqZero, show j ∘ (0 : MatrixMvPolynomialCondition D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero, valueEqZero, Matrix.map_zero _ (map_zero j),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← mulVec_mulVec]
      generalize S k *ᵥ x = y
      rw [mv, mulVec_mulVec, q1Impl, smul_mulVec, one_mulVec, matrixMapSmulEq, ← mulVec_mulVec, valueEqZero_120 fun x => (Commute.pow_right (ce x) k).eq,
        Matrix.map_mul, ← Matrix.mul_assoc, q2Impl, Matrix.smul_mul, Matrix.smul_mul, q3Impl _ _ (hm y).symm (ce _), mapMatrixIdentity_8]
  have addBound : ∀ {A B C : FlipCondition D₁.n ℚ_[ℓ]} {A' B' C' : FlipCondition D.n ℂ}, Q * A.map j = A' * Q → Q * B.map j = B' * Q → Q * C.map j = C' * Q →
      A' * B' * C' = 0 → A * B * C = 0 := fun a b c e => q4Impl _ (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ Q, b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q, c, ← Matrix.mul_assoc, e, Matrix.zero_mul])
  refine ⟨P₁, ⟨sub_eq_zero.1 (q4Impl _ ?_), fun k n => q4Impl _ (by rw [hP, G.off k n, Matrix.zero_mul]), fun k l n => q4Impl _ (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, G.killingFormEqZero k l n, Matrix.zero_mul]),
    fun k l m x n => addBound (hP m) (aevalMemSubmodule _) (hP l) (by rw [mv, mulVec_mulVec, hP, ← mulVec_mulVec]; exact G.colIdentity k l m _ n)⟩,
    fun U h b submoduleInProof_8 k mvPolynomialInProof => ?_, fun g g₁ a b h k l n => addBound (hP l) (q3Impl g₁ g a b) (hP k) (h k l n)⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, map_sum, map_one, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one]
    simp only [RingHom.mapMatrix_apply, hP]
    rw [← Matrix.sum_mul, G.sum, Matrix.one_mul, sub_self]
  · have e : P₁ k *ᵥ ι.map (Int.castRingHom ℚ_[ℓ]) *ᵥ (Rat.castHom ℚ_[ℓ] ∘ b) = 0 := by
      rw [← e0]
      exact (congrArg (P₁ k *ᵥ ·) (funext ((Rat.castHom ℚ_[ℓ]).map_mulVec _ b)).symm).trans (h _ ⟨b, submoduleInProof_8, rfl⟩ k mvPolynomialInProof)
    have := congrArg (fun x => Q *ᵥ (j ∘ x)) e
    simp only [mv] at this
    rw [mulVec_mulVec, hP, mulVec_mulVec, Matrix.mul_assoc, q0, Matrix.mul_one,
      show j ∘ (0 : MatrixMvPolynomialCondition D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero] at this
    exact (congrArg (P k *ᵥ ·) (funext fun i => (map_ratCast j (b i)).symm)).trans this

end PureShimura.AdicGaloisImages.ContinuousIdMapMatrixApplyTheory
