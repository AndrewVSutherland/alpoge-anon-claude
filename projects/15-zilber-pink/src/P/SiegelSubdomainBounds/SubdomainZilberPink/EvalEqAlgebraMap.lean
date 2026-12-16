import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.OnePosOneMul

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem matrixEqDet_38 (k : ModelClosedConditionCondition) (h : submonoidEnd_2 D l r τ B q) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) {p b : ℕ} (e : (2 * q : ℝ) * b = p) :
    ∃ 𝒥, D.OpensDifferentiableAtToMulData 𝒥 ∧ ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 x‖ ^ 2 * cardEqT D x ^ p = ((τ x).map im).det ^ b := by
  obtain ⟨f, f1, f2⟩ := hkerImpl h k (grpOver (τ y))
  have mvPolynomialInProof := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(cardEqT D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.castGt (kroneckerMapEqTrace D y) x ^ p,
    AutomorphicForms.P.powGt ((mvPolynomialInProof_2.differentiableAtGtTop D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((mvPolynomialInProof_2.differentiableAtGtTop D).pow_mem f1 b)) (castGt_2 _) mvPolynomialInProof p, fun x hx => ?_⟩
  obtain ⟨ρ, ackBound_4, -, n1, n2Impl⟩ := castGtEqGrpOver h hx hy
  have y0Impl := (mvPolynomialPolynomial_3 h hy).2.det_pos
  have g0Impl := mvPolynomialIdentity_8 hy.1
  have k1Impl := norm_pos_iff.2 (mvPolynomialInProof x hx.1)
  replace n2Impl := congrArg (· ^ b) n2Impl
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast ackBound_4.le, e, Real.rpow_natCast] at n1 n2Impl
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.castGt (kroneckerMapEqTrace D y) x‖ ^ 2) ^ p * n2Impl - (‖(τ x - grpOver (τ y)).det‖ ^ 2) ^ b * n1
theorem toSubringMatrix_2 (sp : PosDefSubmoduleCondition) {ι : Type} [Fintype ι] [DecidableEq ι] {Q A : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℤ)} (hQ : Q.PosDef)
    (hA : A ^ 3 = -A) (hs : A ∈ Submodule.span ℝ (matrixInProof_33 '' U))
    (hU : ∀ u ∈ U, (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixInProof_33 u)ᵀ * Q = -(Q * matrixInProof_33 u)) : ContinuousDifferentiableCondition comapIffValuation_2.toSubring (I • matrixInProof_12 A) := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixInProof_33 '' U)
  choose V v1 v2 using f1
  obtain ⟨T, hT⟩ := (Set.finite_range fun p : _ × ι × ι => |(V p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ((aMemSubmodule_4 sp _).choose_spec ι Q A (Set.range V) 1 1 (max T 2) le_rfl (le_max_right _ _) (mul_one _) hQ hA (by
    rwa [← Set.range_comp, show matrixInProof_33 ∘ V = f from funext v2, f2]) ?_).1
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i j => by rw [one_mul, mul_one]; exact le_max_of_le_left (hT ⟨(k, i, j), rfl⟩),
    Set.forall_mem_range.2 fun k' => (hU _ (v1 k)).1 _ (v1 k'), (hU _ (v1 k)).2⟩
theorem evalEqAlgebraMap (k : ModelClosedConditionCondition) (sp : PosDefSubmoduleCondition) : PureShimuraBounds.B.SubmonoidEndIntermediateField_3 := fun D g r τ B q y u h ⟨hy, u1, primrecGtUnpair⟩ => by
  have fx : ∀ v : MatrixMvPolynomialCondition D.n ℝ, matrixInProof_6 1 *ᵥ v = v := fun v => by rw [show matrixInProof_6 1 = 1 from matrixEqOne, one_mulVec]
  replace hy : y ∈ subgroupRingAut D (matrixInProof_6 1) := ⟨hy, fx y⟩
  obtain ⟨𝒥, a, e⟩ := matrixEqDet_38 k h hy (p := 2 * q) (b := 1) (by simp)
  replace e := fun x hx => (e x hx).trans (one_mul _).symm
  refine ⟨𝒥, ⟨a, differentiableAtGtTop h k⟩, ⟨1, one_pos, e⟩, fun γ m δ c1 c2 c3Impl x hx => ?_⟩
  obtain ⟨B₀, hB⟩ := AutomorphicForms.P.fieldIdentity (D := D)
  obtain ⟨C', P⟩ := existsAddSubmonoid h hB k a one_pos e
  obtain ⟨A, hA⟩ := T.clear (α := of u) fun i j => Finset.dvd_prod_of_mem (fun p : Fin D.n × Fin D.n => (u p.1 p.2).den)
    (Finset.mem_univ (i, j))
  have inlInr_2 : ((∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Rat.den_pos _).ne'
  generalize ∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den = N at hA inlInr_2
  have z : ∀ k, cardIdentity_2 (A k) = (N : ℝ) • isAdicCompleteIdeal (u k) := fun k => funext fun i => by
    simpa [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hA k) i)
  have z1Impl : ∀ k l, ad D.L ℝ (cardIdentity_2 (A k)) *ᵥ cardIdentity_2 (A l) = 0 := fun k l => by
    rw [z, z, matrixMapSmulEq, smul_mulVec, mulVec_smul, matrixIdentityMapNegEq_2, u1]; ext; simp [isAdicCompleteIdeal]
  have z2Impl : y ∈ Submodule.span ℝ (cardIdentity_2 '' Set.range A) := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact (Submodule.smul_mem_iff _ inlInr_2).1 (Submodule.subset_span ⟨_, ⟨k, rfl⟩, z k⟩)) primrecGtUnpair
  have powMemAddSubmonoid : ∀ k, ad D.L ℝ y *ᵥ cardIdentity_2 (A k) = 0 := fun k => by
    rw [mulVecDotProductEq, neg_eq_zero]
    exact LinearMap.mem_ker (f := (ad D.L ℝ (cardIdentity_2 (A k))).mulVecLin).1 (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact z1Impl k l) z2Impl)
  obtain ⟨m', V, R, cardIdentityEqZero, -⟩ := cardIdentityEqZero h
  obtain ⟨T, hT⟩ := (Set.finite_range fun k => instValuationSubringMax D y (cardIdentity_2 (A k))).bddAbove
  obtain ⟨U', w1Impl, w2Impl⟩ := submoduleEqMatrix_2 h cardIdentityEqZero hy (T := max (max T 2) (max m' (B + ((q : ℚ) : ℝ)))) (k := 1) (U := Set.range A) ⟨z2Impl, by
    rintro _ ⟨k, rfl⟩
    exact ⟨fx _, powMemAddSubmonoid k, (hT ⟨k, rfl⟩).trans (by simp), Set.forall_mem_range.2 (z1Impl k)⟩⟩ (by simp) (by simp) (by simp)
  obtain ⟨j1Impl, -, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)
  refine comapAlgebraMap_2 h hB P hy ?_ (toSubringMatrix_2 sp j2Impl (by rw [pow_three, j1Impl, mul_neg_one]) w1Impl fun A a => ⟨(w2Impl A a).2.2.2, ?_⟩) ⟨(γ, δ), m, c1, c2, c3Impl⟩ hx
  · rw [homogeneousComponentEqBind, comapIdentityEqOfRealHom]
    refine toSubringMatrix_2 sp (U := ad D.L ℤ '' Set.range A) (matrixPosDef (yMemPts hy.1)) (yMemPts hy.1).1
      (Submodule.mem_comap (f := matrixInProof_14 D.L ℝ).1 (Submodule.span_le.2 ?_ z2Impl)) ?_
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (cardIdentityIdentity a).symm⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact aIdentity_20 (by rw [mulIdentity_21, mulIdentity_21, ← cardIdentityIdentity, ← cardIdentityIdentity, ← sub_eq_zero, ← mulIdentity_3, z1Impl, valueEqZero])
    · have := mulIdentity_3 (L := D.L) y (cardIdentity_2 (A k))
      rw [powMemAddSubmonoid, valueEqZero] at this
      rw [← cardIdentityIdentity, PureShimura.L.matrixInProof_17, matrixInProof_21]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (isKillingDistinct D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        mulIdentity_13 (L := D.L) (cardIdentity_2 (A k)) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have : _ = _ := (w2Impl A a).1
    rw [SiegelModularVarieties.matrixInProof_17]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * ofRealIdentity (τ y) - J (Fin g) ℝ * (w2Impl A a).2.1

end PureShimura.InvariantKernel.R
