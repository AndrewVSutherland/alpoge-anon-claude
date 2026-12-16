module
public import P.GaloisPrimeEstimates.TelescopingSums.AlgebraMapCardCondition
public import P.GaloisPrimeEstimates.TelescopingSums.InlMemCone
public import P.GaloisPrimeEstimates.TelescopingSums.AddIdentity
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace TilesIsGaloisTheory

namespace ProdLeftTilesTheory

theorem expIdentityGtW90 (hH : NeZeroMeasurableConditionCondition L) (hR : PrimesCardCondition L) :
    ∃ cF : ℕ, ∀ {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {adjoinMembership : κ → ℕ}
      [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : UltrafilterTendstoAtTopRepData, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.scInProof.T → w.RpowNonnegCondition cF s D.g →
    ∀ (J : ∀ α, w.MulSemiringActionCarrier s (D.M α) (fun τ' => (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof)) (α : κ) (Y : MixedSampleSpace → expIdentity w.D (D.M α)), IsUniformLocal Y →
      conePairing (w.pderivIdentity (J α) Y) (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) D.N₀ (w.submoduleInProof_5 1 Y o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.inlMemCone hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ adjoinMembership _ powIdentityMembership _ D hcF hk hc s hsn hsY hsTImpl hAddLeFoldl J α Y hYLePow
  have coefficientNormInProof : (1 : ℝ) ≤ D.sc.T := le_trans (by norm_num) D.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < D.sc.T := lt_of_lt_of_le (by norm_num) D.sc.tEqLeSelfPowLe
  have hsT' : s.T = D.sc.T ^ k := hsTImpl.trans D.dualCondition_2.2.2.2.2.1
  have hTleImpl : D.sc.T ≤ s.T := by rw [hsT']; exact le_self_pow₀ coefficientNormInProof (by omega)
  have realInProof_40 : k * cf ≤ c := le_trans (Nat.mul_le_mul_left k hcF) (le_trans (Nat.le_succ _) hc)
  obtain ⟨⟨⟨_, _⟩, _, _, hPowBound_72, _⟩, _⟩ := D.logBound
  have hAddBound_15 : 1 ≤ D.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have logInProof_149 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have hq1Impl : (1 : ℝ) ≤ (D.q₀ : ℕ) := by exact_mod_cast D.q₀.2.one_lt.le
  have hu1 : (1 : ℝ) ≤ D.u α := by
    refine le_trans ?_ (D.hCardBound_2 α)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ coefficientNormInProof)
      (Real.one_le_rpow hq1Impl (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  obtain ⟨isIntegralInProof_182, hitImpl, htKImpl⟩ := D.tiles α
  obtain ⟨C, hC⟩ := addIdentity_54 (D.finiteTypeEqSpec α) D.σ (n := s.n) D.monotoneLe_2 isIntegralInProof_182 hitImpl htKImpl (D.hOneIdentity_8 α) (D.hValueEqZero_6 α)
    (by rw [hsn]; exact D.hLe_23 α) s.nBound
  have hValuePos_4 : Real.exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
    rw [D.hEqInProof_12]
    refine D.hExpLeMul.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le hT0Impl hTleImpl
    linarith
  have hst : ∀ τ', (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof =
      (C.S ((D.finiteTypeEqSpec α).n + 1) τ').of_applyInProof := by
    intro τ'
    funext m μ
    unfold DepTauCardDepData.of_applyInProof
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC τ', C.commRingCatIdentity]
    rfl
  have : NeZero (D.N₀ * D.u α) := instNeZero D α
  let J' : w.MulSemiringActionCarrier s (D.N₀ * D.u α) (fun τ' => ((C.mono hValuePos_4).S ((D.finiteTypeEqSpec α).n + 1) τ').of_applyInProof) :=
    fun τ' => Classical.choose (ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.AtTopMeasureCondition.existsSc w (J α τ') (hst τ'))
  have hJ' : ∀ τ', (J' τ').Y = (J α τ').Y := fun τ' =>
    Classical.choose_spec (ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.AtTopMeasureCondition.existsSc w (J α τ') (hst τ'))
  have hPderivIdentityIdentity : w.pderivIdentity J' Y = w.pderivIdentity (J α) Y := by
    unfold PairMemDomUpperData.pderivIdentity
    simp only [hJ']
  rw [← hPderivIdentityIdentity]
  refine hcf w s D.g hAddLeFoldl D.p₀ ?_ ?_ ((D.finiteTypeEqSpec α).n + 1) 1 D.σ ?_ (C.mono hValuePos_4) D.N₀ (D.u α) ?_ ?_ ?_ ?_ ?_ J' Y hYLePow
  · rw [D.hEqInProof_12]; exact D.hPrimeDiscrEqOne
  · rw [D.hEqInProof_12]; exact D.hSubalgebraBound.trans hTleImpl
  · have := D.hLe_23 α
    omega
  · show 1 ≤ ∏ Q ∈ D.Qs, (Q : ℕ)
    exact Nat.succ_le_of_lt (Finset.prod_pos fun (Q : Nat.Primes) _ => Q.2.pos)
  · rw [D.hEqInProof_12]
    show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
    exact Nat.Coprime.prod_left fun Q hQ =>
      (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.hValuationConditionDistinct Q hQ).2.1 (Subtype.ext h)
  · rw [D.hEqInProof_12]
    refine le_trans ?_ (D.hCardBound_2 α)
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [hsT', ← pow_mul]
    exact pow_le_pow_right₀ coefficientNormInProof realInProof_40
  · rw [hsY, hsn, hsT']
    have h0 := D.hPowLeProd
    have hstepImpl : (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
      calc (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2))
          ≤ ((D.g.β * D.sc.T) ^ k) ^ (cf * (D.sc.n + 2)) := by
            refine pow_le_pow_left₀ (mul_nonneg D.g.hValuePos.le (pow_nonneg hT0Impl.le _)) ?_ _
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by omega)) (pow_nonneg hT0Impl.le _)
        _ = (D.g.β * D.sc.T) ^ (k * (cf * (D.sc.n + 2))) := by rw [← pow_mul]
        _ ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
            pow_le_pow_right₀ logInProof_149 (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ realInProof_40)
    have hN : ((D.N₀ : ℕ) : ℝ) ≤ ((D.N₀ * D.u α : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    have hA : 0 ≤ (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) :=
      pow_nonneg (mul_nonneg D.g.hValuePos.le (pow_nonneg hT0Impl.le _)) _
    rcases le_or_gt 0 (D.sc.Y ^ D.sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hstepImpl hY) (le_trans h0 hN)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY.le hA) (Nat.cast_nonneg _)
  · have hm0 : 1 ≤ w.m0 := Nat.one_le_iff_ne_zero.2 (neZeroInProof_2 D).out
    have hv₁ : 1 ≤ D.v₁ := Nat.one_le_iff_ne_zero.2 (instNeZero_3 D).out
    have hv' : 1 ≤ D.v' α := Nat.one_le_iff_ne_zero.2 (instNeZero_2 D α).out
    have e : powIdentityMembership = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α * D.v₁ * D.v' α :=
      (D.hAdjoinMembershipIdentity α).trans (congrArg (· * D.v' α) (D.hAdjoinMembershipEqProd α))
    have hle : D.N₀ * D.u α ≤ powIdentityMembership := by
      refine le_of_le_of_eq ?_ e.symm
      calc D.N₀ * D.u α = 1 * D.N₀ * D.u α * 1 * 1 := by ring
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ * D.v' α :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 le_rfl) le_rfl) hv₁) hv'
    have hpos : (0 : ℝ) < ((D.N₀ * D.u α : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have differentiableOnEqExp : Real.log ((D.N₀ * D.u α : ℕ) : ℝ) ≤ Real.log (powIdentityMembership : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hle)
    calc (Fintype.card w.D : ℝ) * Real.log ((D.N₀ * D.u α : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (powIdentityMembership : ℝ) := mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)
      _ ≤ D.z := D.hCardLeZ_2
      _ ≤ D.sc.T := D.mulLeDim
      _ ≤ s.T := hTleImpl


theorem haveINeZero_7 (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership)
    (hX : IsUniformLocal (fun o i => X i o)) (i : κ × Fin D.N) : IsUniformLocal (submoduleExpIdentity_11 D X i) := by
  haveI := neZeroInProof_2 D
  have hA : ∀ j : κ × Fin D.N, adjoinMembership j.1 = w.m0 * D.M j.1 * D.v₁ := fun j => by
    rw [D.hAdjoinMembershipEqProd j.1]
    show _ = w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u j.1) * D.v₁
    ring
  have hq : ∀ j : κ × Fin D.N, powIdentityMembership = adjoinMembership j.1 * D.v' j.1 := fun j => D.hAdjoinMembershipIdentity j.1
  have ht := ZeroFreeHalfPlane.Field.expIdentityZMod (M := fun j : κ × Fin D.N => D.M j.1)
    (v' := fun j : κ × Fin D.N => D.v' j.1) (adjoinMembership := fun j : κ × Fin D.N => adjoinMembership j.1) hA hq hX
  have hi := (iffCardSubmoduleIndep.1 ht).1 i
  exact (indepIff (E := submoduleExpIdentity_11 D X i)
    (E' := fun o => zModExpIdentity w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o))).1 hi |>.1

end ProdLeftTilesTheory

theorem expIdentityGtMatrix (hH : NeZeroMeasurableConditionCondition L) (hR : PrimesCardCondition L) :
    ∃ cF : ℕ, ∀ {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {adjoinMembership : κ → ℕ}
      [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : UltrafilterTendstoAtTopRepData, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.scInProof.T → w.RpowNonnegCondition cF s D.g →
    ∀ (J : ∀ α, w.MulSemiringActionCarrier s (D.M α) (fun τ' => (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof)) (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership), IsUniformLocal (fun o i => X i o) →
    ∀ i : κ × Fin D.N,
      conePairing (w.pderivIdentity (J i.1) (submoduleExpIdentity_11 D X i)) (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) D.N₀ (w.submoduleInProof_5 1 (submoduleExpIdentity_11 D X i) o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := ProdLeftTilesTheory.expIdentityGtW90 hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ adjoinMembership _ powIdentityMembership _ D hcF hk hc s hsn hsY hsTImpl hAddLeFoldl J X hX i
  exact hcf D hcF hk hc s hsn hsY hsTImpl hAddLeFoldl J i.1 (submoduleExpIdentity_11 D X i) (ProdLeftTilesTheory.haveINeZero_7 D X hX i)

end TilesIsGaloisTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
