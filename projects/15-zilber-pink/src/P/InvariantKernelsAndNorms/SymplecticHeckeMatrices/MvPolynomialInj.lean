import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SumDotProductMulVecSum
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 toRDerivation up)
open W (submoduleAddSubmonoid)
open PureShimura.InvariantKernel.T (starRingEndEqPadicAlgCl clear)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y v : MatrixMvPolynomialCondition D.n ℝ} {T : ℝ}
  {m : ℕ} {V : FlipCondition D.n ℤ} {R : Fin D.n → matrixSymplecticGroup g ℤ}
theorem matrixGtMemPts (nu : MvPolynomialTopCondition_10) (mvPolynomialInProof_15 : MatrixSubringCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : memPts D.n), D.n ≤ n →
    submonoidEnd_2 (g := g) D l r τ B q → Zd l r m V R → y ∈ subgroupRingAut D (matrixInProof_6 l) → submoduleAddSubmonoid D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, instValuationSubringMax D y (cardIdentity_2 (P.1ᵀ i)) ≤ T) → ∃ U, DimFinrankCondition D l y (T ^ c) U := by
  obtain ⟨c₀, mvPolynomialInProof_15⟩ := PureShimuraBounds.SizeBounds.valuationBound_33 mvPolynomialInProof_15 n
  obtain ⟨c₁, -, nu⟩ := nu n
  refine ⟨1 + (6 * c₀ + (1 + (6 * c₀ + 3))), fun D g l r τ B q m V R y Z T P n1 h z hy ⟨_, s, N, submoduleMatrix, U, u1, primrecGtUnpair, inlInr_2, wittVector⟩ t t1 t2 t3Impl hP => ?_⟩
  obtain ⟨c, c1, mvPolynomialInProof_15⟩ := mvPolynomialInProof_15 D.n n1
  have cs := fun v w => ((nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2 v w).2
  have differentiableOnIdentity := evalIdentityGen u1 primrecGtUnpair s
  choose b b1Impl b2Impl using fun i => wittVector (P.1ᵀ i)
  replace b1Impl : ∀ i, cardIdentity_2 (b i) ∈ submoduleInProof_2 U := fun i => submoduleMembership (b1Impl i)
  have b3Impl : ∀ i, ∀ x ∈ submoduleInProof_2 U, ((N : ℝ) • cardIdentity_2 (P.1ᵀ i) - cardIdentity_2 (b i)) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 := fun i x m => LinearMap.mem_ker
    (f := dotProductBilin ℝ ℝ ((N : ℝ) • cardIdentity_2 (P.1ᵀ i) - cardIdentity_2 (b i)) ∘ₗ (isKillingDistinct D.L ℝ).mulVecLin).1 (submoduleIff.2 (fun x m => by
      have := congrArg (Rat.cast : ℚ → ℝ) (b2Impl i x m)
      change ((N : ℝ) • cardIdentity_2 (P.1ᵀ i) - cardIdentity_2 (b i)) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal x = 0
      simpa [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, dotProduct, mulVec, isKillingDistinct] using this) m)
  have N2 : (N : ℝ) ≤ T := (Nat.cast_le.2 submoduleMatrix).trans t3Impl
  have b4Impl : ∀ i, instValuationSubringMax D y (cardIdentity_2 (b i)) ≤ T ^ 3 := fun i => by
    have e := b3Impl i _ (b1Impl i)
    have := cs (cardIdentity_2 (P.1ᵀ i)) (cardIdentity_2 (b i))
    rw [sub_dotProduct, smul_dotProduct, ← neg_eq_iff_eq_neg.2 (traceIdentityMulVecNegEq (differentiableOnIdentity y u1.2.2 _ (b1Impl i))), smul_eq_mul] at e
    refine (submoduleCardGtLe hy.1 (cardIdentity_2 (b i))).eq_or_lt.elim (fun o => o ▸ by positivity) fun o => le_of_mul_le_mul_right ?_ o
    calc _ = N ^ 2 * (cardIdentity_2 (P.1ᵀ i) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ cardIdentity_2 (b i)) ^ 2 := by
          linear_combination (instValuationSubringMax D y (cardIdentity_2 (b i)) - N * (cardIdentity_2 (P.1ᵀ i) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ cardIdentity_2 (b i))) * e
      _ ≤ T ^ 2 * (T * instValuationSubringMax D y (cardIdentity_2 (b i))) := by
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right (hP i) o.le)
      _ = _ := by ring
  obtain ⟨ρ, e0⟩ : ∃ ρ : Fin D.n → MatrixMvPolynomialCondition D.n ℤ, ∀ j i, (ρ j i : ℝ) = m * cardIdentity_2 (P.1ᵀ j) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (matrixInProof_6 l *ᵥ cardIdentity_2 (b i) - cardIdentity_2 (b i)) :=
    ⟨fun j i => P.1ᵀ j ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ V *ᵥ b i - 2 * m * P.1ᵀ j ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ b i, fun j i => by
      rw [Int.cast_sub, Int.cast_mul, ← cardIdentityIdentity_3, ← cardIdentityIdentity_3, cardIdentityCast, show V.map _ = _ from z.hV]
      simp only [smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      push_cast
      ring⟩
  have w : ∀ x : MatrixMvPolynomialCondition D.n ℝ, (∀ s ∈ Set.range ρ, cardIdentity_2 s ⬝ᵥ x = 0) ↔ matrixInProof_6 l *ᵥ ∑ i, x i • cardIdentity_2 (b i) = ∑ i, x i • cardIdentity_2 (b i) := fun x => by
    have : ∀ j, cardIdentity_2 (ρ j) ⬝ᵥ x = m * cardIdentity_2 (P.1ᵀ j) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (matrixInProof_6 l *ᵥ ∑ i, x i • cardIdentity_2 (b i) - ∑ i, x i • cardIdentity_2 (b i)) := fun j => by
      rw [mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_smul, ← smul_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, ← e0, mul_comm, cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast]
    simp only [Set.forall_mem_range, this, mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')]
    refine ⟨fun k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (dotProduct_eq_zero _ fun v => ?_)),
      fun k j => by rw [k, sub_self, mulVec_zero, dotProduct_zero]⟩
    obtain ⟨c, rfl⟩ := vEqCardIdentity P v
    rw [dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, k, smul_zero]
  obtain ⟨v, v1, v2, -⟩ := mvPolynomialInProof_15 ⌊T ^ 4⌋₊ (Set.range ρ) (by
    rintro _ ⟨j, rfl⟩ i
    have k : ∀ u, instValuationSubringMax D y u ≤ T ^ 3 → |cardIdentity_2 (P.1ᵀ j) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ u| ≤ T ^ 2 := fun u h =>
      powBoundInProof_85 t ((cs _ _).trans (mulLePow_12 (i := 1) (j := 3) t ((hP j).trans_eq (pow_one T).symm) h (submoduleCardGtLe hy.1 u)))
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, e0, abs_mul, Nat.abs_cast, mulVec_sub, dotProduct_sub]
    exact mulLePow_12 t (t2.trans_eq (pow_one T).symm) ((abs_sub _ _).trans ((add_le_add (k _ ((matrixIdentity_412 h hy _).trans_le (b4Impl i))) (k _ (b4Impl i))).trans
      (subInProof_7 t 2))) (abs_nonneg _))
  have v3 : ∀ j i, |(v j i : ℝ)| ≤ T ^ (6 * c₀) := fun j i => le_trans (by exact_mod_cast (v1 j).1 i)
    ((up t (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) c).trans (idealBound t (by omega)))
  have gLePow : ∀ j, cardIdentity_2 (∑ i, v j i • b i) ∈ submoduleInProof_2 U := fun j => Set.mem_of_eq_of_mem (cardIdentityIdentity_10 (v j) b)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (b1Impl i))
  have isDedekindDomainHeightOneSpectrum : ∀ j, cardIdentity_2 (∑ i, v j i • b i) = ∑ i, cardIdentity_2 (v j) i • cardIdentity_2 (b i) := fun j => (cardIdentityIdentity_10 _ _).trans (by simp only [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast])
  refine ⟨Set.range fun j => ∑ i, v j i • b i, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := vEqCardIdentity P y
    have m1 := sub_mem (Submodule.smul_mem _ (N : ℝ) u1.2.2) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (b1Impl i))
    have e : (N : ℝ) • y = ∑ i, c i • cardIdentity_2 (b i) := sub_eq_zero.1 (vEqZero_12 hy.1 (by
      rw [traceIdentityMulVecNegEq (differentiableOnIdentity y u1.2.2 _ m1), neg_eq_zero]
      nth_rw 1 [hc]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, b3Impl i _ m1, smul_zero]))
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 inlInr_2.ne')).1 (Set.mem_of_eq_of_mem e (Submodule.mem_comap
      (f := Fintype.linearCombination ℝ fun i => cardIdentity_2 (b i)).1 (Submodule.span_le.2 ?_ (v2 c ((w c).2 (by rw [← e, mulVec_smul, hy.2]))))))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, isDedekindDomainHeightOneSpectrum j⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨(isDedekindDomainHeightOneSpectrum j).symm ▸ (w _).1 fun s hs => ?_, differentiableOnIdentity y u1.2.2 _ (gLePow j), ?_, Set.forall_mem_range.2 fun i => differentiableOnIdentity _ (gLePow j) _ (gLePow i)⟩
  · simpa [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, dotProduct] using congrArg (Int.cast : ℤ → ℝ) ((v1 j).2 s hs)
  have constantCoeffEqAdd : ∀ (f : Fin D.n → ℝ) k, (∀ i, |f i| ≤ T ^ k) → |∑ i, v j i * f i| ≤ T ^ (1 + (6 * c₀ + k)) := fun f k h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
      (mulLePow_12 t (v3 j i) (h i) (abs_nonneg _))).trans (by
        rw [nsmul_eq_mul, Finset.card_fin]; exact mulLePow_12 t (t1.trans_eq (pow_one T).symm) le_rfl (by positivity)))
  rw [traceIdentityMulVecNegEq (differentiableOnIdentity y u1.2.2 _ (gLePow j)), cardIdentityIdentity_10]
  simp only [mulVec_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact (neg_le_abs _).trans (constantCoeffEqAdd _ _ fun i => constantCoeffEqAdd _ _ fun i' => powBoundInProof_85 t ((cs _ _).trans (mulLePow_12 t (b4Impl i) (b4Impl i') (submoduleCardGtLe hy.1 _))))
theorem mvPolynomialInj (k : ModelClosedConditionCondition) : MatrixSubringCondition_37 := fun fractionRingAlgebraMap nu morSubalgebraEndGt mvPolynomialInProof_15 n g q => by
  obtain ⟨c, mvPolynomialTop_3⟩ := mvPolynomialTop_3 fractionRingAlgebraMap morSubalgebraEndGt n g q
  obtain ⟨c', tr⟩ := matrixGtMemPts nu mvPolynomialInProof_15 n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 k1Impl h => ⟨differentiableAtGtTop h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z hZImpl => ?_⟩⟩⟩
  · have e := yEqToCols ((Matrix.mul_assoc _ _ _).trans (matrixEqZero_63 h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (matrixInProof_36 (τ y) * ((1 - zMod_7 r (D.co y x)) * fromRows (1 : Pt g) (0 : Pt g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (rNeAlgebraMap h hx hy).1 (rNeAlgebraMap h hx hy).2).2, Matrix.one_mul, matrixInProof_36, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, mvPolynomialTop_3⟩ := mvPolynomialTop_3 D l r τ B n1 s1 k1Impl h
  obtain ⟨⟨t, t1, t2, t3Impl, univPiFinset⟩, mvPolynomialTop_3⟩ := mvPolynomialTop_3 Z
  obtain ⟨P, δ, mvPolynomialTop_3⟩ := mvPolynomialTop_3 y hy hZImpl
  refine ⟨⟨δ, fun i j => (mvPolynomialTop_3.hJImpl i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 t3Impl mvPolynomialTop_3.hP
  obtain ⟨U', u1, primrecGtUnpair⟩ := submoduleEqMatrix_2 h z hy u t t2 univPiFinset
  exact ⟨U', u1, fun A a => ⟨matrixIff_12.1 (primrecGtUnpair A a).1, by exact_mod_cast (primrecGtUnpair A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (primrecGtUnpair A a).2.2.2⟩⟩
end PureShimura.InvariantKernel.R
