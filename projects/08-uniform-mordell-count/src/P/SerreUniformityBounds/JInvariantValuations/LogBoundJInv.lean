module
public import P.SerreUniformityBounds.JInvariantValuations.CorollariesCondition3
public import P.SerreUniformityBounds.JInvariantValuations.Arithmetic
public import P.SerreUniformityBounds.JInvariantValuations.XRepCenter
public import P.SerreUniformityBounds.JInvariantValuations.Corollaries
public import P.EllipticGaloisImages.WeierstrassAffinePoints.RangeMembershipMapAdd
public import P.SerreUniformityBounds.JInvariantValuations.ImLmEqReLm

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups
open Corollaries.AddOrderOfEqPrimeZmultiplesTheory

private theorem logBound_691 (p : ℕ) (hp : corollariesInProof_4 ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ corollariesInProof_4 :=
    corollariesEqArithmetic_2 ▸ powBoundInProof_556 160 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

open Classical in
private theorem finiteDimensionalEqAddSubgroup {F : Type} [Field F] [NumberField F] (hTB : FInProof_2)
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (he : InjectiveRangeCondition W p e)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p))
    (hr : ∀ σ v, pointsAlgebraicClosure W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range ≤ 60) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ 60 ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 →
        pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T := by
  obtain ⟨L, hFiniteDimensionalEqIntermediate, -, hL⟩ := Arithmetic.Variants.ModularFormHeights.hbasisAlgebraicClosure hTB F W p hΔ hp3
  set N := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf r.range with hN
  set q := (QuotientGroup.mk' N).comp r.rangeRestrict with hq
  have hkerImpl : ∀ σ, σ ∈ q.ker ↔ r σ ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    intro σ
    rw [MonoidHom.mem_ker, hq, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf, MonoidHom.coe_rangeRestrict]
  have hLamIdentity_4 : L.fixingSubgroup ≤ q.ker := by
    intro σ hσ
    rw [hkerImpl]
    have hfix := (hL σ).1 hσ
    have h1 : r σ = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      apply he.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_one, Matrix.one_mulVec, ← hr]
      apply hfix
      rw [← map_nsmul, valueEqZero_734, map_zero]
    rw [h1]
    exact Subgroup.one_mem _
  have hopen : IsOpen (q.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono hLamIdentity_4 L.fixingSubgroup_isOpen
  let H : ClosedSubgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = q.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (hfix ▸ hopen)
  refine ⟨_, hfin, ?_, fun σ hσ T hT => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
    have : Finite (↥r.range ⧸ N) := inferInstance
    calc Nat.card q.range ≤ Nat.card (↥r.range ⧸ N) := Subgroup.card_le_card_group _
      _ = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range := rfl
      _ ≤ 60 := hidx
  · rw [hfix, hkerImpl] at hσ
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hσ
    obtain ⟨v, rfl⟩ := he.2 T hT
    refine addSubgroupMembership_22 W p e σ (r σ) (hr σ) v μ ?_
    rw [← hμ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]

theorem logBoundJInv : CorollariesCondition_429 := by
  classical
  intro hTB conjInProof_3 hValueEqZero_19 subgroupSubgroupEquiv_5 hIn injectiveAlgebraMap_27 hTS hSc hNS argumentInProof_10 F _ _ W p hΔ hp hcTImpl hpd hbig
  obtain ⟨hL, hPowEqOneLePow_24⟩ := logBound_691 p hcTImpl
  have hh : 0 ≤ ht (jInv W) := by unfold ht; positivity
  have hL1Impl : 1 ≤ log p := by linarith
  have hL3 : log p ^ 3 ≤ log p ^ 21 := pow_le_pow_right₀ hL1Impl (by norm_num)
  have hlength : log p ≤ log p ^ 3 := le_self_pow₀ hL1Impl (by norm_num)
  have hCoeffEqCoeffMap : 1 ≤ log p ^ 3 := one_le_pow₀ hL1Impl
  have frameInProof_5 : 1000 * log p ^ 3 ≤ log p ^ 4 := by
    rw [pow_succ]
    exact mul_comm (log p ^ 3) 1000 ▸ mul_le_mul_of_nonneg_left hL (by positivity)
  have hp2 : (2 : ℝ) ^ 200 ≥ 2000 := by norm_num
  have hpr : (2 : ℝ) / (p + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpr' : 2 / ((p : ℝ) + 1) * ht (jInv W) ≤ 1 / 1000 * ht (jInv W) :=
    mul_le_mul_of_nonneg_right hpr hh
  have hpr2 : (1 : ℝ) / p ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hJInvIdentity_4 : 1 / (p : ℝ) * ht (jInv W) ≤ 1 / 1000 * ht (jInv W) :=
    mul_le_mul_of_nonneg_right hpr2 hh
  have hPBound : 5 ≤ p := by
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have valuationWithZero_4 := argumentInProof_10 F W p hΔ hp hcTImpl hpd hbig
  have hL2 : log p ^ 2 ≤ log p ^ 3 := pow_le_pow_right₀ hL1Impl (by norm_num)
  by_cases hc : W.c₄ = 0 ∨ W.c₆ = 0
  · exact Or.inl (jInvLeLog_2 W p hΔ hPowEqOneLePow_24 hc)
  push Not at hc
  obtain ⟨hc4Impl, hc6Impl⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hTB F W p hΔ (by omega)
  obtain ⟨r, hr⟩ := rangeMembershipMapAdd F W p e he
  set G := r.range with hGdef
  have hG : ∀ σ, ∃ g ∈ G, ∀ v, pointsAlgebraicClosure W σ (e v) = e (g.1 *ᵥ v) :=
    fun σ => ⟨r σ, ⟨σ, rfl⟩, hr σ⟩
  have hG' : ∀ g ∈ G, ∃ σ, ∀ v, pointsAlgebraicClosure W σ (e v) = e (g.1 *ᵥ v) := by
    rintro g ⟨σ, rfl⟩
    exact ⟨σ, hr σ⟩
  obtain ⟨hHPBound_2, hHPBound_5, hHPBound_3⟩ := injectiveAlgebraMap_27 F W p hΔ hc4Impl hc6Impl hp hPBound
  have theta : (ht (jInv W) ≤ log p ^ 21 ∨ NumberFieldIsCyclotomicExtension W p (if p % 3 = 2 then 2 else 10)) →
      (p % 3 = 1 → ht (jInv W) ≤ log p ^ 3 ∨
        heightOneSpectrumValuation_15 W p 3 ≤ 59 * (ht (jInv W) / 5000 + log p ^ 3)) →
      ht (jInv W) ≤ log p ^ 21 ∨
        logarithmicRadical (jInv W / 1728) ≤ 47 / 48 * ht (jInv W) + log p ^ 4 := by
    have hp3 : p % 3 ≠ 2 → p % 3 = 1 := by
      intro h2
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    rintro (h1 | h1) h3
    · exact Or.inl h1
    · by_cases hCase_4 : p % 3 = 2
      · simp only [hCase_4, ↓reduceIte] at h1
        have := hHPBound_5 h1
        right; linarith
      · simp only [hCase_4, ↓reduceIte] at h1
        rcases h3 (hp3 hCase_4) with h4 | h4
        · exact Or.inl (h4.trans hL3)
        · have := hHPBound_3 h1
          right; linarith
  by_cases hdivImpl : p ∣ Nat.card G
  · rcases conjInProof_3 p G hdivImpl with ⟨v, hv0Impl, hvImpl⟩ | hSLImpl
    · obtain ⟨isOpenInProof_32, hTs⟩ := addOrderOfEqAddSubgroup W p e he G hG v hv0Impl hvImpl
      have hE : ∀ k, k = 2 ∨ k = 3 → ht (jInv W) ≤ log p ^ 3 ∨
          heightOneSpectrumValuation_15 W p k ≤ ((({e v} : Finset (AlgebraMapCarrier W)).card : ℕ) : ℝ) *
            (ht (jInv W) / 5000 + log p ^ 3) := fun k hk =>
        jInvLeLog hTB subgroupSubgroupEquiv_5 hIn W p k {e v} hΔ hc4Impl hc6Impl hp hcTImpl hk (by simp [isOpenInProof_32])
          (fun τ _ _ => ⟨e v, by simp, hTs τ⟩)
      rcases hE 2 (Or.inl rfl) with h2 | h2
      · exact Or.inl (h2.trans hL3)
      rcases hE 3 (Or.inr rfl) with h3 | h3
      · exact Or.inl (h3.trans hL3)
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h2 h3
      right; linarith
    · exfalso
      apply hbig
      refine ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hG' _ (hSLImpl g)
      exact ⟨σ, fun v => by simpa using hσ v⟩
  · rcases hValueEqZero_19 p G hPBound hdivImpl with ⟨J, hJt, hJdImpl, hJImpl⟩ | ⟨hidx, -⟩
    · by_cases hspImpl : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hspImpl
        obtain ⟨T, isOpenInProof_32, coefficientNormInProof, hPowEqPolynomial, coefficientNormMvPolynomial⟩ := xRepIdentity_9 W p hPBound e he G hG J hJt hJdImpl hJImpl a ha
        refine theta (hTS F W p T hΔ hp hcTImpl (by omega) isOpenInProof_32 coefficientNormInProof hPowEqPolynomial) fun _ => ?_
        rcases jInvLeLog hTB subgroupSubgroupEquiv_5 hIn W p 3 {T 0} hΔ hc4Impl hc6Impl hp hcTImpl (Or.inr rfl)
          (by simp [isOpenInProof_32]) (fun τ h3 _ => ⟨T 0, by simp, coefficientNormMvPolynomial τ h3⟩) with h4 | h4
        · exact Or.inl h4
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h4
          right; linarith
      · push Not at hspImpl
        rcases hNS F W p hΔ hp hcTImpl (by omega) (matrixTraceTranspose W p e he G hG J hJt hJImpl hspImpl)
          with h1 | h1
        · exact Or.inl h1
        · have e1 : (23 / 24 + 1 / (p : ℝ)) * ht (jInv W) =
              23 / 24 * ht (jInv W) + 1 / p * ht (jInv W) := by ring
          right; linarith
    · exfalso
      have relIndexInProof_2 : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      obtain ⟨K, hFiniteDimensionalIdentity_2, hScInProof_8, hKs⟩ := finiteDimensionalEqAddSubgroup hTB W p hΔ (by omega) e he r hr relIndexInProof_2
      have hPBound_4 : 20 ≤ p := by
        have : (20 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have mulRingNorm := hSc F W p K hΔ hp hPBound_4 hFiniteDimensionalIdentity_2 hKs
      have hK : 12 * finrank F K * finrank ℚ F ≤ 12 * 60 * finrank ℚ F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hScInProof_8)
      omega

end Corollaries
