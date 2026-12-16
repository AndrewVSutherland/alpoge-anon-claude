import P.SpecialClosureComplexity.AdicRootDecompositions.NilZeroMulVec
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.CoeffConstantZeroCondition
open Matrix NumberField genSubgroupEquiv
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21 mulVecDotProductEq matrixMapSmulEq subIdentity addIdentity_2 sumIdentity_2 valueEqZero traceIdentityTraceMulCommEq mulIdentity_13)
open E (snocLast)
open InvariantKernel (matrixInProof_8 instValuationSubringMax)
open W (aevalIff_2)
section
variable {n m : ℕ} {L : LieLattice n} {L₁ : LieLattice m} {T : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (R : MemLineSpanInclData L T) {e ε π : FlipCondition n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : MatrixCenDecData L L₁ J J' ε) {Y : MatrixMvPolynomialCondition m ℂ} {u : MatrixMvPolynomialCondition n ℂ}
include p
end
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁)
theorem valuePosDivPos [PureShimuraBounds.T.Sc] (oneLtLog : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition) (normBoundInProof_10 : NumberFieldPrimeCondition_8) (polynomialIdentityLog : MatrixSubalgebraCondition) (idealSpan_3 : ContinuousFderivCondition) : PureShimura.AdicIndexBounds.T.MonotoneCharZeroCondition := by
  intro c c₁
  refine (oneLtLog c₁).instMaxInProof fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e nlImpl pa smImpl
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := fderivIdentity_3 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := integralBound_2 κ.b s.detBound.1.fa.2.2.1
  have q0 := κ.b.toAffinePoint.2.1
  have rangeInclusionDep : matrixInProof_8 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (comapIdentity (isAdicCompleteIdeal y')) := algebraMapIdentity_2 (Rat.castHom ℂ) y'
  have oneLeMulOfOneLeOfOneLe : IsNilpotent (ad κ.D₁.L ℂ (comapIdentity (isAdicCompleteIdeal y'))) := rangeInclusionDep ▸ nlImpl.map (Rat.castHom ℂ).mapMatrix
  have ce := xEqZero_4 s.R' p (ez s idealSpan_3) oneLeMulOfOneLeOfOneLe (rangeInclusionDep ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y')) = κ.b.J'.map σ *ᵥ comapIdentity (isAdicCompleteIdeal y') := fun σ =>
    (mulVecDotProductEq_7 σ _ (comapIdentity (isAdicCompleteIdeal y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => valuationBound_14 s.R' (p.map σ) (r := isAdicCompleteIdeal y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.toAffinePoint.2.2.1.2.2.2.1 _ s.rtImpl.2.1.pt.1.1)) (by
      rw [SubalgebraSubgroupFactorizationData.x', aevalIff_2, L.comapIdentityEqOfReal, show Matrix.map _ Complex.ofReal = (idealEqTop ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [idealEqTop],
        mulVec_mulVec, ← valuationSubringGtMul, mulIdentity_23 p κ.b.jjImpl.2.2.2.1]
      exact xMembership_12 s.R' (p.map σ).e (L.toCMemIntegralBound.2 fun φ =>
        L.toRMemSubmodule.1 s.rtImpl.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (existsEncArr s κ.b.rat.1 σ) (existsEncArr s κ.b.rat.2.1 σ) k (s.rtImpl.2.1.pr k).2.2.2.2.1
  have sumLeMul : ∀ (l : PrImpl) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (xiImpl D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ comapIdentity (isAdicCompleteIdeal y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [WeilRestrictionEmbeddings.factorizationIdentity_2 _ h]; exact one_le_pow₀ (expLeY l)
    have isIntegralZMod : subringInProof (subIffIdeal l) 1 (Rat.castHom ℚ_[l] ∘ zeroLocusGt y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have eyImpl : Rat.castHom ℚ_[l] ∘ y' = (existsCastSubmatrix l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ zeroLocusGt y) := e ▸ mulVecDotProductEq_7 _ _ _
    rw [show comapIdentity (isAdicCompleteIdeal y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, primeWittVector_2, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine powBoundInProof_755 κ polynomialIdentityLog m (by positivity) ce (fun z => subringInProof_39 (sp l m k ((κ.on l m).2.2.1 ▸ primeWittVector_2) _ z ?_) ?_) σ j
      · rw [eyImpl, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ matrixInProof_25.inlIdentity kK.1.2.1.1 isIntegralZMod one_pos.le one_pos.le
      · rw [pow_mul', ← WeilRestrictionEmbeddings.factorizationIdentity_2 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine valuationLePow κ polynomialIdentityLog _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [eyImpl]
      refine (matrixInProof_25.inlIdentity ((tr.2.2 l).1 m).1 isIntegralZMod (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← normIdentity_8 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have inlInr_6 : ∀ k, (κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      fderivIdentity (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * xiImpl D.L (s.R'.π j) (κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (inlInr_6 k)
        (fderivIdentity (A := isKillingDistinct D.L ℂ) (fun _ _ => intCast_mem _ _) (fderivIdentity (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.rtImpl.2.1.pr j).2.2.1 a b)) inlInr_6) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * xiImpl D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ comapIdentity (isAdicCompleteIdeal y')) := fun φ => by
      obtain ⟨σ, h⟩ := SpecialClosureComplexity.expAevalIdentity.existsCountableFinBasis (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.rtImpl.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [dotProductMulVecEq_2, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ instValuationSubringMax κ.D₁ κ.x' (isAdicCompleteIdeal y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := normBoundInProof_10 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * instValuationSubringMax κ.D₁ κ.x' (isAdicCompleteIdeal y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (sumLeMul ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) smImpl Module.finrank_pos.ne').not_ge this)
  have t := zModIff s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y') = 0 := L.xEqZero_2 D.mem (aEqB_20 s.R' (fun b w => by rw [zero_mulVec, (s.R'.mulEqDiagonal_2 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.mulEqDiagonal_2 _ t).2 k).1, nil' p oneLeMulOfOneLeOfOneLe (s.R'.continuousLinearMapProj k).1 ((s.R'.mulEqDiagonal_2 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (qBound_2 κ.b fun σ => by rw [← sY, u, WeilRestrictionEmbeddings.valueEqZero_36]) k))
  have : zeroLocusGt y = 0 := by rw [← one_mulVec (zeroLocusGt y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end PureShimura.AdicIndexBounds.CoeffConstantZeroCondition
