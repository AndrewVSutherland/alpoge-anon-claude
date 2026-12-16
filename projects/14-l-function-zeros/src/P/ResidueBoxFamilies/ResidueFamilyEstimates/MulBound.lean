module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.LogMeasureWeights.LatticeResidueCounting.DistLeMul
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.RpowLeRpowOfExponentGeBinEntropyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem binEntropyBound_5 {Γ Δ : Type} [Fintype Γ] {D : MixedSampleSpace → Γ} {β : MixedSampleSpace → Δ} (hD : Loc D) (hβ : Loc β)
    (f : Δ → Γ) :
    H D ≤ H β + Real.binEntropy (eventProbability fun o => D o ≠ f (β o)) +
      (eventProbability fun o => D o ≠ f (β o)) * Real.log (Fintype.card Γ) := by
  have h1 := subLeBinEntropy_2 hD hβ f Finset.univ fun _ => Finset.mem_univ _
  have h2 : H D ≤ H (pairVariables D β) := logIdentityCardBoundLe (hD.evalEqZero hβ) fun o o' h => congrArg Prod.fst h
  rw [Finset.card_univ] at h1
  linarith

theorem distLeMul_53 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (ha1Impl : ∀ m μ, a m μ ≤ 1) {E E' : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') :
    dist (w.coneImpl P n a E) (w.coneImpl P n a E') ≤ 4 * √(H fun o => E o - E' o) := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h7
  · rw [(w.core P).isometryInProof.dist_eq]
    have hm := ZeroFreeHalfPlane.Cone.distLeMul_5 (w.sys P h7) ha (ϱ := 1) (fun μ _ => ha1Impl 0 μ) hE hEImpl
    simpa using hm
  · rw [dist_self]; positivity

theorem distLeMul_31 {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) (ha1Impl : ∀ α m μ, a α m μ ≤ 1)
    {E E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) (hEImpl : IsUniformLocal fun o α => E' α o) :
    dist (boxSum Finset.univ fun α => w.coneImpl P n (a α) (E α))
        (boxSum Finset.univ fun α => w.coneImpl P n (a α) (E' α)) ≤
      4 * √(H fun o => (fun α => E α o) - fun α => E' α o) := by
  have mkRep : ∀ F : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (boxSum Finset.univ fun α => w.coneImpl P n (a α) (F α)) =
      (w.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P hP) n a fun o α => F α o) := fun F => by
    unfold ZeroFreeHalfPlane.Cone.lNeCard
    simp only [PairMemDomUpperData.coneImpl, dif_pos hP]
    exact (ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_16 _ _ _ _).symm
  rw [mkRep E, mkRep E', (w.core P).isometryInProof.dist_eq]
  have hm := ZeroFreeHalfPlane.Cone.distLeMul_19 (w.sys P hP) ha (ϱ := 1) (fun α μ _ => ha1Impl α 0 μ) hE hEImpl
  simpa using hm

theorem mulBoundInProof_102 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    {X X' : MixedSampleSpace → ∀ α, ZMod (Q α)} (hX : Loc X) (hX' : Loc X') {τ S : ℝ} (inlInProof_57 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hpr : eventProbability (fun o => X o ≠ X' o) ≤ τ) (hS : ∑ α, Real.log (Q α) ≤ S) :
    √(H fun o => if X o = X' o then none else some (X o, X' o)) ≤ 2 * toFunToLex τ S := by
  classical
  have hβ : Loc fun o => if X o = X' o then none else some (X o, X' o) :=
    (hX.evalEqZero hX').comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have valuationEval_2 : (eventProbability fun o => (if X o = X' o then none else some (X o, X' o)) ≠ none) = eventProbability fun o => X o ≠ X' o :=
    ExportDependsOnTheory.propextSubmoduleEq fun o => by split_ifs with h <;> simp [h]
  have hAevalGtElim : ∀ α, (Q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α)
  have hHAIdentity : ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∏ α, (Q α : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  have hLogLeAdd_3 : Real.log ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∑ α, Real.log (Q α) := by
    rw [hHAIdentity, Real.log_prod fun α _ => hAevalGtElim α]
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hc1 : (1 : ℝ) ≤ ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hLogEqBy_323 : Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) ≤ 1 + 2 * S := by
    rw [Fintype.card_option, Fintype.card_prod]
    push_cast
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hc] at hLogLeAdd_3 hc1 ⊢
    have hc0 : 0 < c := by linarith
    have h1 : Real.log (c * c + 1) ≤ Real.log (2 * (c * c)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (mul_pos hc0 hc0).ne', Real.log_mul hc0.ne' hc0.ne', hLogLeAdd_3] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hF := binEntropyBound_2 hβ none
  rw [valuationEval_2] at hF
  have hp0 := ExportDependsOnTheory.valueNonneg_6 fun o => X o ≠ X' o
  have hb := binEntropyLePow hp0 (ExportDependsOnTheory.oneBound_8 _)
  have hr : (eventProbability fun o => X o ≠ X' o) ^ ((3 : ℝ) / 4) ≤ τ ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hp0 hpr (by norm_num)
  have hL0Impl : 0 ≤ Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) :=
    Real.log_natCast_nonneg _
  have hpL : (eventProbability fun o => X o ≠ X' o) * Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)))))
      ≤ τ + 2 * (τ * S) :=
    calc _ ≤ τ * (1 + 2 * S) := mul_le_mul hpr hLogEqBy_323 hL0Impl inlInProof_57
      _ = τ + 2 * (τ * S) := by ring
  have hCardEqBy_20 : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    rcases inlInProof_57.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
  have hk2Impl : toFunToLex τ S ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by
    unfold toFunToLex; rw [Real.sq_sqrt (by positivity)]
  have h4 : (2 * toFunToLex τ S) ^ 2 = 4 * toFunToLex τ S ^ 2 := by ring
  have hle : H (fun o => if X o = X' o then none else some (X o, X' o)) ≤ (2 * toFunToLex τ S) ^ 2 := by
    have ltTransPolynomialIdentityLt : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg inlInProof_57 _
    have hSMembership_3 : 0 ≤ τ * S := mul_nonneg inlInProof_57 hS0
    rw [h4, hk2Impl]; linarith
  calc _ ≤ √((2 * toFunToLex τ S) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * toFunToLex τ S := Real.sqrt_sq (by unfold toFunToLex; positivity)

end ArtinLSeries.ResidueFamilyEstimates.RpowLeRpowOfExponentGeBinEntropyTheory
