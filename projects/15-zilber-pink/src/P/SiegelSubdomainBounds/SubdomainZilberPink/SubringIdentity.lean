import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.MixedShimuraVarieties.ThetaFormComparison.NumDivDenNatAbsMul
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.DvdOfMulRightDvdDvdOfMulLeftDvdMap
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ToRPi
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix PureShimura PureShimura.L
open SymplecticEmbeddingZilberPink (UniformlyEncardCondition)
open SymplecticEmbeddingZilberPink.B (continuousLinearMapProj_2 lowOnePoint mulIdentity_146 injectiveInProof_30 matrixIdentity_208 commuteInProof_5 commuteInProof_14 toRIdentity_6 toRIdentity_8)
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 ofRealIdentity toR matrixInProof_33 SubringIsHomogeneousOneData coefficientNormInProof_2 submoduleIdentityLie)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
open InvariantKernel (instValuationSubringMax traceLeMul)
variable {D : Dt} {g m R : ℕ} (c : UniformlyEncardCondition D.L D.y₀ g m) {y v : MatrixMvPolynomialCondition D.n ℝ} {σ : Pt g}
section
variable (K : Type) [Field K] [CharZero K]
def aevalMemSubmodule_2 : FlipCondition D.n K := of fun i j => ((c.ρ i * c.ρ j).trace : ℚ)
def subringIdentity : FlipCondition D.n K := (isKillingDistinct D.L K)⁻¹ * aevalMemSubmodule_2 c K
variable {K}
theorem coeffIdentity_73 (x x' : MatrixMvPolynomialCondition D.n K) : x ⬝ᵥ aevalMemSubmodule_2 c K *ᵥ x' = (continuousLinearMapProj_2 K c x * continuousLinearMapProj_2 K c x').trace := by
  rw [SymplecticEmbeddingZilberPink.B.castInProof_3, SymplecticEmbeddingZilberPink.B.castInProof_3, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, Finset.mul_sum, aevalMemSubmodule_2,
    of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (c.ρ i).map (Rat.cast : ℚ → K) * (c.ρ j).map Rat.cast = (c.ρ i * c.ρ j).map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom K)).symm, show ((c.ρ i * c.ρ j).map (Rat.cast : ℚ → K)).trace = ((c.ρ i * c.ρ j).trace : ℚ) from
    (AddMonoidHom.map_trace (Rat.castHom K) _).symm]
  ring
theorem matrixCastEq_2 : (aevalMemSubmodule_2 c K)ᵀ = aevalMemSubmodule_2 c K := Matrix.ext fun i j => congrArg Rat.cast (trace_mul_comm _ _)
theorem addEqZero_5 (x : MatrixMvPolynomialCondition D.n K) : (ad D.L K x)ᵀ * aevalMemSubmodule_2 c K = -(aevalMemSubmodule_2 c K * ad D.L K x) := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, coeffIdentity_73, coeffIdentity_73, mulIdentity_146, mulIdentity_146,
    sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (continuousLinearMapProj_2 K c u) (continuousLinearMapProj_2 K c v)]
theorem subringIdentityIdentity_29 : isKillingDistinct D.L K * subringIdentity c K = aevalMemSubmodule_2 c K := mul_nonsing_inv_cancel_left _ _ (detNeZero D.mem).isUnit
theorem aEqB_125 {A B : FlipCondition D.n K} (h : isKillingDistinct D.L K * A = isKillingDistinct D.L K * B) : A = B :=
  ((isUnit_iff_isUnit_det _).2 (detNeZero D.mem).isUnit).mul_left_cancel h
theorem subringIdentityIdentity_27 (x : MatrixMvPolynomialCondition D.n K) : subringIdentity c K * ad D.L K x = ad D.L K x * subringIdentity c K := aEqB_125 (by
  linear_combination (norm := noncomm_ring) subringIdentityIdentity_29 (K := K) c * ad D.L K x + addEqZero_5 c x - mulIdentity_13 (L := D.L) x * subringIdentity c K +
    (ad D.L K x)ᵀ * subringIdentityIdentity_29 (K := K) c)
theorem mulIdentity_622 {e : FlipCondition D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) (x : MatrixMvPolynomialCondition D.n K) : ad D.L K (e *ᵥ x) = e * ad D.L K x :=
  mulVec_injective (funext fun z => by
    change _ *ᵥ z = _ *ᵥ z
    rw [mulVecDotProductEq, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq z, mulVec_neg, neg_neg])
theorem mulIdentity_603 {e : FlipCondition D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) : eᵀ * isKillingDistinct D.L K = isKillingDistinct D.L K * e := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, traceIdentity, traceIdentity, mulIdentity_622 h, mulIdentity_622 h, h, mul_assoc]
end
theorem matrixEqSubringIdentity : matrixInProof_4 (subringIdentity c ℚ) = subringIdentity c ℝ := aEqB_125 (by
  rw [subringIdentityIdentity_29, show isKillingDistinct D.L ℝ = matrixInProof_4 (isKillingDistinct D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← mulIdentity_4, subringIdentityIdentity_29]; rfl)
theorem subringIdentityEqMatrix_2 (y : MatrixMvPolynomialCondition D.n ℝ) : (subringIdentity c ℝ)ᵀ * matrixInProof_17 D.L y = matrixInProof_17 D.L y * subringIdentity c ℝ := by
  rw [matrixInProof_17, matrixInProof_21]
  linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -mulIdentity_603 (subringIdentityIdentity_27 (K := ℝ) c) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) -
    (2 : ℝ) • (isKillingDistinct D.L ℝ * (subringIdentityIdentity_27 c y * ad D.L ℝ y + ad D.L ℝ y * subringIdentityIdentity_27 c y))
theorem matrixIdentity_931 (h : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : v ⬝ᵥ (matrixInProof_17 D.L y * subringIdentity c ℝ) *ᵥ v = -(continuousLinearMapProj_2 ℝ c (matrixInProof_21 D.L y *ᵥ v) * continuousLinearMapProj_2 ℝ c v).trace := by
  rw [matrixInProof_17, ← matrixIdentity_114 (yMemPts h), neg_mul, mul_assoc, subringIdentityIdentity_29, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose, coeffIdentity_73]
open scoped MatrixOrder in
theorem injectivePolynomial {ι : Type} [Fintype ι] [DecidableEq ι] {P N : Matrix ι ι ℝ} (p : P.PosSemidef) (n : N.PosSemidef) : 0 ≤ (N * P).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (p.mul_mul_conjTranspose_same A).trace_nonneg
theorem aEqZero_14 (v : MatrixMvPolynomialCondition D.n ℝ) : SubringIsHomogeneousOneData (continuousLinearMapProj_2 ℝ c v) := by simpa using SymplecticEmbeddingZilberPink.U.aevalIdentity_2 (c := c) submoduleIdentityLie v 0
theorem matrixSubringIdentity (h : y ∈ D.X) (o : c.subringMvPolynomial_3 σ y) : (matrixInProof_17 D.L y * subringIdentity c ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, show (matrixInProof_17 D.L y)ᵀ = _ from (matrixPosDef (yMemPts h)).1, subringIdentityEqMatrix_2]
  have p := ((coefficientNormInProof_2 g).1 σ o.1.1).2.2.1
  have := injectivePolynomial p.inv.transpose.posSemidef (p.posSemidef.conjTranspose_mul_mul_same (continuousLinearMapProj_2 ℝ c v))
  rw [mul_assoc _ _ (continuousLinearMapProj_2 ℝ c v), mul_assoc, conjTranspose_eq_transpose_of_trivial, SiegelModularVarieties.MumfordTateBounds.T.countableLeIntermediateField coefficientNormInProof_2 o.1.1 (aEqZero_14 c v),
    SymplecticEmbeddingZilberPink.U.polynomialMvPolynomial coefficientNormInProof_2 o, neg_mul, trace_neg] at this
  rwa [star_trivial, matrixIdentity_931 c h]
theorem cardBound_234 (b : ContainsSpecialLinearImpl R) (h : g ≤ R) : Fintype.card (idealMvPowerSeries_2 g) ≤ E 1 R := SiegelOptimalBounds.integralBoundEqMin b (by
  simpa using (Le.add (.subInProof_2 h) (.subInProof_2 h) : Le 99 R _))
theorem ProjectiveVarietiesCondition_4.algebraicIndependentEqZero {ι : Type} [Fintype ι] {j : ℕ} {A : Matrix ι ι ℚ} (b : ContainsSpecialLinearImpl R) (l : Fintype.card ι ≤ R) (h : ProjectiveVarietiesCondition_4 j R A) :
    subgroupInProof_24 (j + 3) R A.trace := subgroupInProof_24.mprInProof b (.subInProof_2 l) fun i => h i i
variable {c}
theorem subringIdentity_20 (lin : CardCondition_2) (n : CondSuccCondition D R) (s : MatrixCondition_22 c R) : ProjectiveVarietiesCondition_4 11 (E 2 R) (subringIdentity c ℚ) := by
  obtain ⟨b, ⟨n1, n2Impl⟩, -⟩ := n
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  have k : ∀ i, ProjectiveVarietiesCondition_4 0 R ((D.L.c i).map (Int.cast : ℤ → ℚ)) := fun i x y => .subInProof_2 (mulHeightLeFinrank (n2Impl i x y) (lt_of_lt_of_le (by norm_num) b)) le_rfl
  obtain ⟨G, g1, g2⟩ := lin _ _ (E 1 R) (isKillingDistinct D.L ℚ) (b.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 l) (SiegelOptimalBounds.cardLeMinpoly 1 l) fun i j => by
    convert subgroupInProof_24.polynomialIdentity_2 (k := 0) b (((k i).mul b l (k j)).algebraicIndependentEqZero b l) using 1
    simp [isKillingDistinct, trace, mul_apply]
  have u := (detNeZero (R := ℚ) D.mem).isUnit
  rw [SiegelOptimalBounds.addIdentity_3] at g2
  rw [subringIdentity, inv_eq_left_inv (B := G) (aEqB_125 (by rw [← mul_assoc, g1, mul_one]))]
  have r : ∀ i, ProjectiveVarietiesCondition_4 0 (E 2 R) (c.ρ i) := fun i x y => .subInProof_2 (s.2.2.1 i x y) (SiegelOptimalBounds.rBound _ _)
  exact ProjectiveVarietiesCondition_4.mul (b.E 2) (SiegelOptimalBounds.cardLeMinpoly 2 l) (fun i j => .subInProof_2 (g2 i j) le_rfl) fun i j =>
    ((r i).mul (b.E 2) (SiegelOptimalBounds.up (cardBound_234 b s.1)) (r j)).algebraicIndependentEqZero (b.E 2) (SiegelOptimalBounds.up (cardBound_234 b s.1))
theorem denProdPos (b : ContainsSpecialLinearImpl R) (h : g ≤ R) {A : matrixSymplecticGroup g ℚ} (a : ∀ i j, matrixInProof_38 R (A i j)) : InvariantKernel.TrdegOverCondition (E 2 R) A :=
  ⟨∏ p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (A p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, (Finset.prod_le_pow_card _ _ R fun p _ => (a _ _).2).trans
    (SiegelOptimalBounds.polynomialIdentity_2 b (by
      rw [Finset.card_univ, Fintype.card_prod]
      exact Le.pow (.subInProof_2 (SiegelOptimalBounds.rBound _ _)) (.mul (.subInProof_2 (cardBound_234 b h)) (.subInProof_2 (cardBound_234 b h))))),
    fun i j => Finset.dvd_prod_of_mem (fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩

theorem convexOnIcc : CardConditionCoreConditionCondition := fun lin D g m c R n s q τ q0 bal natDegreeEqQ => by
  have b := n.1
  have b2Impl := b.E 2
  have l2Impl := SiegelOptimalBounds.up (k := 2) (cardBound_234 b s.1)
  choose d d0 d1 d2 using fun k => denProdPos b s.1 (s.2.2.2 k)
  choose Z hZImpl using fun k => InvariantKernel.T.clear (d2 k)
  have cardIdentity_2 : ∀ k, matrixInProof_33 (Z k) = lowOnePoint ℝ c (Pi.single k (d k)) := fun k => by
    rw [← SiegelModularVarieties.MumfordTateBounds.T.toRDerivation, show SiegelModularVarieties.derivationInProof (Z k) = _ from hZImpl k, SiegelModularVarieties.MumfordTateBounds.T.toRIdentity_3, lowOnePoint, Fintype.linearCombination_apply_single, Rat.cast_natCast]
    rfl
  refine ⟨_, le_rfl, ⟨⟨by simp, rfl, fun x => by simp, fun y hy => by rwa [show Matrix.map _ _ = _ from matrixEqOne, one_mulVec]⟩, mul_one _,
    ⟨1, one_pos, le_trans (by norm_num) (b.E 3), fun i j => by rw [one_apply]; split_ifs <;> simp⟩,
    fun k => (denProdPos b s.1 (s.2.2.1 k)).imp fun _ h => ⟨h.1, SiegelOptimalBounds.up h.2.1, h.2.2⟩, by exact_mod_cast q0⟩,
    fun x x' _ _ => ⟨aEqZero_14 c x, (mulIdentity_146 c x x').symm⟩, ⟨lowOnePoint ℝ c c.t, Set.range Z, ?_, ?_, fun y hy => ⟨(natDegreeEqQ y hy.1).1.1, (natDegreeEqQ y hy.1).2⟩⟩,
    fun y hy v _ => ⟨fun p => by rw [InvariantKernel.R.matrixNegMulVecEq hy.1 p, Rat.cast_natCast]; exact bal y hy.1 v p, fun e => ?_⟩⟩
  · rw [← Finset.univ_sum_single c.t, map_sum]
    refine sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (c.t k / d k) (Submodule.subset_span ⟨_, ⟨k, rfl⟩, cardIdentity_2 k⟩))
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 k).ne')]
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, InvariantKernel.R.matrixIff_12.1 (by simpa [cardIdentity_2] using SymplecticEmbeddingZilberPink.U.aevalIdentity_2 (c := c) submoduleIdentityLie 0 _), ?_, fun x _ => by rw [cardIdentity_2]; exact commuteInProof_5 c _ x⟩
    · have a : ProjectiveVarietiesCondition_4 1 (E 2 R) (SiegelModularVarieties.derivationInProof (Z k)) := (show SiegelModularVarieties.derivationInProof (Z k) = _ from hZImpl k) ▸ ProjectiveVarietiesCondition_4.smul (.subInProof_2 (B := d k) ⟨by simp, d0 k⟩ (d1 k))
        fun i j => .subInProof_2 (s.2.2.2 k i j) (SiegelOptimalBounds.rBound _ _)
      have j : ProjectiveVarietiesCondition_4 1 (E 2 R) (J (Fin g) ℚ) := by
        rintro (i | i) (j | j)
        exacts [subgroupInProof_24.computableGt_2 False .ackMembership, (ProjectiveVarietiesCondition_4.ackMembership i j).existsCharZeroIsAlgClosed, ProjectiveVarietiesCondition_4.ackMembership i j, subgroupInProof_24.computableGt_2 False .ackMembership]
      have := (neg_le_abs _).trans (arithmeticActionLeC (subgroupInProof_24.polynomialIdentity_2 b ((((j.mul b2Impl l2Impl fun x y => a y x).mul b2Impl l2Impl j.mono).mul b2Impl l2Impl a.mono).algebraicIndependentEqZero b2Impl l2Impl)))
      rw [← Int.cast_le (R := ℚ), traceLeMul, Int.cast_neg, ← SiegelModularVarieties.MumfordTateBounds.T.derivationEqTrace, SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12, SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12, SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12,
        SiegelModularVarieties.MumfordTateBounds.T.oneApplyCastInjectiveEq, Int.cast_natCast]
      exact this
    · rintro _ ⟨k', rfl⟩
      exact InvariantKernel.R.aIdentity_20 (by rw [SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_21, SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_21, cardIdentity_2, cardIdentity_2]; exact commuteInProof_14 c _ _)
  · have p := matrixPosDef (yMemPts hy.1)
    have := InvariantKernel.R.singleEqProdIdentity p (matrixSubringIdentity c hy.1 (natDegreeEqQ y hy.1)) v
    rw [matrixIdentity_931 c hy.1, matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero, ← sq,
      nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit, ← matrixEqSubringIdentity,
      show (matrixInProof_4 (subringIdentity c ℚ)).trace = ((subringIdentity c ℚ).trace : ℚ) from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_abs_self _).trans (arithmeticActionLeC (subgroupInProof_24.polynomialIdentity_2 b
      ((subringIdentity_20 lin n s).algebraicIndependentEqZero b2Impl (SiegelOptimalBounds.cardLeMinpoly 2 (by simpa using n.2.1.1)))))) (InvariantKernel.R.submoduleCardGtLe hy.1 v))

end PureShimuraBounds.B
