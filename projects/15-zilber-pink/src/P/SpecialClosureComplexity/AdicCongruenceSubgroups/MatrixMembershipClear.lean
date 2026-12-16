import P.SpecialClosureComplexity.AdicRootDecompositions.ToValRat
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.genSubgroupEquiv
open Matrix NumberField Finset
open Module (finrank)
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21 matrixCastEq comapIdentityEqOfRealHom matrixMapNegEq)
open E (snocLast)
open InvariantKernel (matrixInProof_8)
section
variable {n m : ℕ} {L : LieLattice n} {L₁ : LieLattice m} {ι κ μ : Type} {F : snocLast}
end
section
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁)
end
theorem matrixMembershipClear [PureShimuraBounds.T.Sc] (polynomialIdentityLog : MatrixSubalgebraCondition) (matrixMembership_15 : PureShimura.AdicIndexBounds.T.SubringMatrixCondition_8) (constantCoeffEqAlgebraMap : UltrafilterDerivationCondition_2) (normBoundInProof_10 : NumberFieldPrimeCondition_8) (idealSpan_3 : ContinuousFderivCondition) : PureShimura.AdicIndexBounds.T.aevalIdentityEqArithmeticAction := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := matrixMembership_15 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta hLamEqHa hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta hLamEqHa
  have rtImpl := s.rtImpl.2.1
  have jp := integralBound_2 κ.b s.detBound.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (cardBound idealSpan_3 τ (sumMemMulMem (sumMemMulMem κ.b.rat.2.1 (matrixInProof_598 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, sumEqA_2 s.R' hy, zero_mulVec] using this
  have ar := fun σ => valuationBound_14 κ constantCoeffEqAlgebraMap (a * a'⁻¹) (mul_mem ta.1 (inv_mem hLamEqHa.1)).1.1.1 σ j
  by_contra ne
  have x0 : xiImpl κ j (a * a'⁻¹) ≠ 0 := fun z => ne (aEqB_2 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * matrixInProof_8 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, mulIdentity_293 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, sumEqA_2 s.R' (xMembership_12 s.R' jp.e (sumMemT s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.toAffinePoint.2.1
  have p0 := ta.2.1
  have := s.rtImpl.1.pt.2.2.1
  have := rtImpl.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have hToVal : ∀ j, IntegralBoundLieCondition (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((rtImpl.pr j).2.2.1 p r))
  have prodApply : IntegralBoundLieCondition (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have hLeSupRightIdentity_2 : IntegralBoundLieCondition (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = xiImpl κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (hToVal j) hLeSupRightIdentity_2) (matrixInProof_598 _)) prodApply) (subMemOneApply hToVal)) hLeSupRightIdentity_2) (matrixInProof_598 _)) prodApply p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have hEquiv : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (xiImpl κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have hMap_4 : 1 ≤ q₁ + q₂ + H := by omega
  have := normBoundInProof_10 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right hMap_4 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.rtImpl.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := subgroupEquiv_2 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, hEquiv, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : PrImpl, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (polynomialIdentityLog 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, normEqPow_5]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, tendstoGtAtTop, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (expLeY l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.rtImpl.2.2
    refine logLeFinrank _ _ s.rtImpl.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (xiImpl κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [hEquiv, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, lamSubmodule⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (lamSubmodule fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := subgroupEquiv_2 _ φ
    have psImpl : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := psImpl _ q0
    have lamSubmodule := psImpl _ p0
    have matrixInProof_966 := fun j => matrixInProof_180 σ polynomialIdentityLog (τ.v l).toVal (rtImpl.pr j).2.1 κ.num.1 q0
    have rangeInProof_5 := matrixInProof_180 σ polynomialIdentityLog (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have matrixInProof_969 := matrixInProof_180 σ polynomialIdentityLog (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have b0Impl := matrixInProof_316 ((one_le_inv₀ u₁).2 (n1 _)) matrixInProof_966
    have G : ∀ a a', κ.subringInProof_7 q₂ a → κ.subringInProof_7 q₂ a' → matrixInProof_25 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (matrixInProof_8 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← matrixIdentity_126 (τ.v l), map_mul, map_inv, normIdentity_8]
        exact matrixToVal_2 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := traceLeR ((((((((matrixInProof_966 j).mul matrixInProof_969 (by positivity) (by positivity)).mul (G a a' ta hLamEqHa) (by positivity) (by positivity)).mul rangeInProof_5
      (by positivity) (by positivity)).mul b0Impl (by positivity) (by positivity)).mul matrixInProof_969 (by positivity) (by positivity)).mul
      (G a' a hLamEqHa ta) (by positivity) (by positivity)).mul rangeInProof_5 (by positivity) (by positivity)) (by positivity)
    rw [← e, hEquiv, mul_right_comm, map_mul, map_mul, xiImpl, traceIdentity_11, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [valuationSubringGtMul, matrixIdentity_80, aevalInProof, matrixEqOne_19, rootMultiplicityEqD, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end PureShimura.AdicIndexBounds.genSubgroupEquiv
