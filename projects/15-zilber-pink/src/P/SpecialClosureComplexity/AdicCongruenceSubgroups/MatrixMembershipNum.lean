import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FractionRingMvPolynomialCarrier
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open E (snocLast)
open InvariantKernel (matrixInProof_8)
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] (v : Val K)
variable {L v} {g : GL (Fin n) K} {h : MatrixMvPolynomialCondition n K} {r : ℝ}
end
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
end
variable {l : ℕ} [Fact l.Prime] {v : valuationSubringInProof l}
theorem matrixMembershipNum [PureShimuraBounds.T.Sc] (matrixMembership : T.FinrankValuationConditionCondition) (hE : PtsMatrixCondition) : PureShimura.AdicIndexBounds.T.MvPolynomialFactorizationCondition := by
  intro c c₁
  obtain ⟨N, hN⟩ := matrixMembership c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, ePImpl, -, -, num, prodEqZero⟩ := κ.on l m
  rw [ePImpl]
  generalize κ.d l m = d at prodEqZero
  have hε := s.detBound.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : MvPolynomialTotalDegreeCondition κ.b (τ.v l) d.e₁ := ⟨prodEqZero.on.1, fun σ n => (prodEqZero.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have tendstoGtAtTop := (τ.pl l m).2.2.2.1
  have ok : SubringLamCondition κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← aevalMatrixEq (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : matrixValuationSubring (τ.v l) k ∈ subgroupEquiv_4 τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (matrixInProof_25 (subIffIdeal l) 1 k₁ ∧ matrixInProof_25 (subIffIdeal l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], FractionRingMvPolynomialCarrier κ.D₁.L (subIffIdeal l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have i1Impl : matrixInProof_25 (subIffIdeal l) 1 k₁ := a1 ▸ matrixInProof_331 κ.b one_pos.le (mvPolynomialIffMatrix_3.1 hk).2.1.1
    refine ⟨⟨i1Impl, by rw [a1, subIdentity_90]; exact matrixInProof_331 κ.b (abs_nonneg _) (mvPolynomialIffMatrix_3.1 hk).2.1.2⟩, fun h heightLeExp => ?_⟩
    have z : Zd κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 heightLeExp with rfl | rfl
      exacts [d.ty.1.cardIdentityEqZero.1, d.ty.2]
    refine valuationBoundAdjoinSingletonEq κ.b hε a2 i1Impl (h₀ := τ.h) (fun σ => ?_) (matrixIff_22.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((iffAevalIffSubIff _).2 z)
      (subringIff_7.2 (d.valuationLePow.1 h (by rcases List.mem_pair.1 heightLeExp with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 heightLeExp with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, prodEqZero.on.2.2.1 ▸ b⟩
      · by_cases n : subringInProof_3 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← valuationStrictBound, d.cut.2.2.2.2, valueEqZero_36, mulVec_zero])
        · exact (prodEqZero.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos tendstoGtAtTop, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) tendstoGtAtTop.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have algebraMapIdentity_6 : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, primrecGtUnpair⟩ := H k hk p0 k₁.1 (by rw [algebraMapIdentity_6])
  obtain ⟨w1Impl, w2Impl⟩ := H k⁻¹ (inv_mem hk) (map_inv (matrixValuationSubring (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [algebraMapIdentity_6]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← algebraMapIdentity_6] at a2
  obtain ⟨⟨⟨morMvPolynomialGt, valuationLtOne_3⟩, pt⟩, -⟩ := p0
  replace valuationLtOne_3 := fun σ : valuationSubringArithmeticAction => mulIff_2.1 valuationLtOne_3 _ ⟨σ, rfl⟩
  replace pt := fun a m => aIdentity_7.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (matrixValuationSubring (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (iffSubmoduleMemIInf.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨mvPolynomialIffMatrix_3.2 ⟨g₁, u1, w1Impl⟩, mulIff_2.2 ?_⟩, aIdentity_7.2 ?_⟩, matrixIff_22.2 ⟨⟨u1.1, primrecGtUnpair _ (by simp)⟩, w1Impl.1, w2Impl _ (by simp)⟩⟩,
    matrixIff_22.2 ⟨⟨u1.1, primrecGtUnpair _ (by simp)⟩, w1Impl.1, w2Impl _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.mulIdentity_322 (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [ofRealIdentity_4, ofRealIdentity_4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, prodEqZero.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, prodEqZero.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (valuationLtOne_3 (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine aEqB_10 (τ.v l).κ (aEqB_47 κ.b fun σ => ?_)
      have := mulIff_3.1 ((s.detBound.1.ww.2.2.2.2.2.2.2 _ (generalLinearGroupMembership (σ.symm : ℂ →+* ℂ) morMvPolynomialGt)).1 (mulIff_3.2 (aEqB_10 σ (by
        rw [ofRealIdentity_4, ofRealIdentity_4]; exact (existsPolyLie σ (matrixValuationSubring (τ.v l) k).1).symm ▸ valuationLtOne_3 σ))) fun a m => aIdentity_7.2 (subMemSubmodule_2 σ (by
        rw [valuationStrictBound]; exact (existsPolyLie σ (matrixValuationSubring (τ.v l) k).1).symm ▸ pt _ (integralBoundBound σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← existsPolyLie σ (k.1.map _), ← ofRealIdentity_4, ← ofRealIdentity_4]; exact congrArg (Matrix.map · σ) this
      rw [ofRealIdentity_4, ofRealIdentity_4, matrixIdentity_126, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.mulIdentity_9.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.mulIdentity_9.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have e3Impl : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [valuationSubringInProof_28, valuationStrictBound, mulVec_sub, mulVec_mulVec, prodEqZero.on.2.1, ← mulVec_mulVec, prodEqZero.on.2.2.2]
    have := t.mulIdentityMatrixEq (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [valuationStrictBound, mulVec_mulVec, a3, ← mulVec_mulVec, e3Impl]
      rcases τ.evalEqSuccAbove.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.detBound.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
