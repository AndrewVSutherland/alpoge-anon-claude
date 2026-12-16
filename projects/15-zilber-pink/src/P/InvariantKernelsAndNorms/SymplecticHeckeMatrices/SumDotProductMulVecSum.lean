import P.SiegelSubdomainBounds.SiegelReductionTheory.MapJInvLeIffOneLeMul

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

theorem aIdentity_20 {κ : Type} {A A' : Matrix κ κ ℤ} (h : matrixInProof_33 A = matrixInProof_33 A') : A = A' :=
  Matrix.ext fun i j => Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)
theorem cardIdentityIdentity_10 {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (b : κ → MatrixMvPolynomialCondition a ℤ) : cardIdentity_2 (∑ i, c i • b i) = ∑ i, (c i : ℝ) • cardIdentity_2 (b i) :=
  funext fun j => by simp [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt]
theorem evalIdentityGen {U : CoeffConstantZeroCondition D.n} (a : D.IntegralIdentityLogCondition U y) (b : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subDep y) (s : D.sd y = 0) :
    ∀ u ∈ submoduleInProof_2 U, ∀ u' ∈ submoduleInProof_2 U, ad D.L ℝ u *ᵥ u' = 0 := by
  have c := submoduleMembership_3 (L := D.L) fun x m x' m' => submoduleMembership (b x m x' m')
  have z : submoduleInProof_2 (D.subDep y) ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 ((finrankEqMinpolyIdentity (submoduleSpanInduction (subDep_2 a.1))).trans (congrArg (2 * ·) s))
  have k : ∀ u ∈ submoduleInProof_2 U, ad D.L ℝ y *ᵥ u = 0 := fun u m => z.le ⟨c y a.2.2 u m, u, rfl⟩
  have e : D.subDep y ≤ D.cenImpl U := sInf_le ⟨fun x m x' m' => cenIff.2 fun w n => by
    rw [arithmeticEqMvPolynomial, cenIff.1 m w n, cenIff.1 m' w n, valueEqZero, zero_mulVec, mulVec_zero, add_zero],
    submoduleIff_4.2 fun u m => by rw [mulVecDotProductEq, k u m, neg_zero]⟩
  refine fun u m u' m' => vEqZero_12 a.1 ?_
  rw [traceIdentityMulVecNegEq (k (ad D.L ℝ u *ᵥ u') (lieSub_2 a.2.1 u m u' m')), vecMulTransposeDotProductMulVecEq, submoduleIff_4.1 (submoduleIff_2.2 e (c u m u' m')) u m, mulVec_zero, dotProduct_zero,
    neg_neg]
variable (D l) in
def DimFinrankCondition (y : MatrixMvPolynomialCondition D.n ℝ) (T : ℝ) (U : Set (MatrixMvPolynomialCondition D.n ℤ)) : Prop := y ∈ Submodule.span ℝ (cardIdentity_2 '' U) ∧ ∀ u ∈ U, matrixInProof_6 l *ᵥ cardIdentity_2 u = cardIdentity_2 u ∧
  ad D.L ℝ y *ᵥ cardIdentity_2 u = 0 ∧ instValuationSubringMax D y (cardIdentity_2 u) ≤ T ∧ ∀ u' ∈ U, ad D.L ℝ (cardIdentity_2 u) *ᵥ cardIdentity_2 u' = 0
theorem tor (nu : PrimrecPrimrecRelCondition_2) (mvPolynomialInProof_15 : ContainsSpecialLinearCardCondition_4) (n : ℕ) : ∃ c : ℕ, ∀ (D : Dt) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : memPts D.n), D.n ≤ n →
    submonoidEnd_2 (g := g) D l r τ B q → Zd l r m V R → y ∈ subgroupRingAut D (matrixInProof_6 l) → submoduleAddSubmonoid D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, instValuationSubringMax D y (cardIdentity_2 (P.1ᵀ i)) ≤ T) → ∃ U, DimFinrankCondition D l y (T ^ c) U := by
  obtain ⟨c₀, mvPolynomialInProof_15⟩ := valuationIdentity_2 mvPolynomialInProof_15 n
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
theorem submoduleEqMatrix_2 (h : submonoidEnd_2 D l r τ B q) (z : Zd l r m V R) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) {U : Set (MatrixMvPolynomialCondition D.n ℤ)} {k : ℕ} (u : DimFinrankCondition D l y (T ^ k) U)
    (t : 2 ≤ T) (t1 : m ≤ T) (t2 : B + q ≤ T) : ∃ U' : Set (matrixSymplecticGroup g ℤ), ofRealIdentity (τ y) ∈ Submodule.span ℝ (matrixInProof_33 '' U') ∧ ∀ A ∈ U',
      SubringIsHomogeneousOneData (matrixInProof_33 A) ∧ ofRealIdentity (τ y) * matrixInProof_33 A = matrixInProof_33 A * ofRealIdentity (τ y) ∧ ((traceLeMul A : ℤ) : ℝ) ≤ T ^ (1 + (2 + k)) ∧ ∀ A' ∈ U', A * A' = A' * A := by
  obtain ⟨Z, z1Impl, z2Impl⟩ := cenImpl h
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  have k1Impl : ∀ a ∈ U, ∀ A ∈ Z, A * algebraMapEqSingle R a = algebraMapEqSingle R a * A := fun a m A m' => aIdentity_20 (by
    rw [mulIdentity_21, mulIdentity_21, z.hR, mul_smul_comm, smul_mul_assoc, (z1Impl A m').2.2.2 _ (u.2 a m).1])
  refine ⟨_, (z2Impl y hy).2 m V R z U u.1, ?_⟩
  rintro A (⟨a, m, rfl⟩ | m)
  · obtain ⟨a1, a2, a3, a4Impl⟩ := u.2 a m
    obtain ⟨b1Impl, b2Impl⟩ := z.dNotMemAdjoin h hy a1
    have c : ofRealIdentity (τ y) * matrixInProof_33 (algebraMapEqSingle R a) = matrixInProof_33 (algebraMapEqSingle R a) * ofRealIdentity (τ y) := by rw [z.hR, mul_smul_comm, smul_mul_assoc, valuationSubringGtMax h hy a1 a2]
    refine ⟨b1Impl, c, (matrixIdentity_117 (mvPolynomialPolynomial_3 h hy) b1Impl c).ge.trans (b2Impl.trans (mulLePow_12 t (t2.trans_eq (pow_one T).symm) (mulLePow_12 t (pow_le_pow_left₀
      (Nat.cast_nonneg _) t1 2) a3 (submoduleCardGtLe hy.1 _)) (mul_nonneg (sq_nonneg _) (submoduleCardGtLe hy.1 _)))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    · have := (h.lie _ _ a1 (u.2 a' m').1).2
      rw [a4Impl a' m', castInProof_3, castInProof_3, castInProof_3, map_zero, sub_eq_zero] at this
      exact aIdentity_20 (by rw [mulIdentity_21, mulIdentity_21, z.hR, z.hR, smul_mul_smul_comm, smul_mul_smul_comm, this])
    · exact (k1Impl a m A' m').symm
  · refine ⟨(z1Impl A m).2.1, (z2Impl y hy).1 A m, le_trans (by exact_mod_cast (z1Impl A m).2.2.1) (le_trans (a := (B : ℝ)) (by linarith)
      (le_self_pow₀ (one_le_two.trans t) (by omega))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    exacts [k1Impl a' m' A m, (z1Impl A m).1 A' m']
theorem inj (h : submonoidEnd_2 D l r τ B q) : Set.InjOn τ (subgroupRingAut D (matrixInProof_6 l)) := fun x hx y hy e => by
  have d := aevalDistinct h hx hy
  rw [e, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at d
  have f : matrixInProof_6 l *ᵥ (x - y) = x - y := by rw [mulVec_sub, hx.2, hy.2]
  have b := mvPolynomialIdentity_40 h hx f
  rw [d, mul_zero, zero_mul, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at b
  have t := (h.totalDegreeEqTrace x hx _ (closedConditionIdentity_3 h hx.2 f)).1 ⟨_, rfl⟩
  rw [castInProof_3, b, zero_pow two_ne_zero, trace_zero, eq_comm, mul_eq_zero_iff_left (by exact_mod_cast h.inv.2.2.2.2.ne')] at t
  replace t := vEqZero_12 hx.1 t
  rw [mulVec_sub, valueEqZero_5, zero_sub, neg_eq_zero] at t
  exact xIdentity_90 hy.1 hx.1 hy.1 ((coeffEqZero t).trans (coeffEqZero (valueEqZero_5 y)).symm)

theorem mvPolynomialIdeal_5 (k : ModelClosedConditionCondition) : SubmonoidEndMatrixCondition_2 := fun fractionRingAlgebraMap nu morSubalgebraEndGt mvPolynomialInProof_15 n g q => by
  obtain ⟨c, idealInProof_2⟩ := idealInProof_2 fractionRingAlgebraMap morSubalgebraEndGt n g q
  obtain ⟨c', tr⟩ := tor nu mvPolynomialInProof_15 n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 k1Impl h => ⟨differentiableAtGtTop h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z hZImpl => ?_⟩⟩⟩
  · have e := yEqToCols ((Matrix.mul_assoc _ _ _).trans (matrixEqZero_63 h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (matrixInProof_36 (τ y) * ((1 - zMod_7 r (D.co y x)) * fromRows (1 : Pt g) (0 : Pt g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (rNeAlgebraMap h hx hy).1 (rNeAlgebraMap h hx hy).2).2, Matrix.one_mul, matrixInProof_36, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, idealInProof_2⟩ := idealInProof_2 D l r τ B n1 s1 k1Impl h
  obtain ⟨⟨t, t1, t2, t3Impl, univPiFinset⟩, idealInProof_2⟩ := idealInProof_2 Z
  obtain ⟨P, δ, idealInProof_2⟩ := idealInProof_2 y hy hZImpl
  refine ⟨⟨δ, fun i j => (idealInProof_2.hJImpl i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 t3Impl idealInProof_2.hP
  obtain ⟨U', u1, primrecGtUnpair⟩ := submoduleEqMatrix_2 h z hy u t t2 univPiFinset
  exact ⟨U', u1, fun A a => ⟨matrixIff_12.1 (primrecGtUnpair A a).1, by exact_mod_cast (primrecGtUnpair A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (primrecGtUnpair A a).2.2.2⟩⟩

end PureShimura.InvariantKernel.R
