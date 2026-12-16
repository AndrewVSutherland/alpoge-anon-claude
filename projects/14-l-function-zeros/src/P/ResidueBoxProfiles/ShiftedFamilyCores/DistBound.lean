module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LocLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.CoreRpowAddTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory
open ArithmeticProofFramework.PrimePowerModules IsCompleteCAT0 ArtinLSeries.TableGenTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem distBound_239 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, MeasurableCondition sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (eqvInProof_52 : IsUniformLocal (pairVariables X A))
    (P : Nat.Primes) (errInProof_14 : P ∈ sc.ω.S)
    (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : IsUniformLocal E)
    (hEX : ∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    dist ((w.core P).evalEqZero_2 (projFixedByStabilizer X (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A)))
      ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v)) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
  set t := coreInProof_24 (w := w) P sc.n (artinLSeriesMatrix ρ₀ g) E v with ht
  set p := coreInProof_27 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with coreInProof_106
  have hA : IsUniformLocal A := ExportDependsOnTheory.submoduleHASubmodule eqvInProof_52
  have hX : Loc X := eqvInProof_52.1.comp Prod.fst
  have modInProof : Indep A X := (IsUniformLocal.pEqZero eqvInProof_52).symm
  have ha : ∀ φ, MeasurableConditionCondition sc.n (artinLSeriesMatrix ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have hLamBound_3 : ∀ φ i, ∀ μ ∈ windowRange (P : ℕ), artinLSeriesMatrix ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have homogeneousComponentMemMove : ∀ g' : mixedRenamingGroup, moveVar g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, locUnfold_2 P sc.n h7 _ ha v hE g', dist_comm]
    refine (distInProof_5 P sc.n h7 _ ha hLamBound_3 v hE (hE.locInProof g')).trans ?_
    have hs := locLeMul_2 hscImpl P errInProof_14 hnm X hX E hE hEX g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := submoduleMatrixLePow X homogeneousComponentMemMove
  obtain ⟨coprimeCard, hCoeffMemComap⟩ := matrixCondition_60 (w := w) P ρ₀ hA
  have hproj : projFixedByStabilizer X (q ⊞₂ p) = q := by
    rw [boxMidIdentityEq, projectionToBaseCongrMatrixEq modInProof (fun _ _ h => h) coprimeCard hCoeffMemComap hqX, InjInjectivePadicValNatData.vIdentity_5 hqX]
  have hd : dist (projFixedByStabilizer X (t ⊞₂ p)) t ≤ 2 * η := by
    calc dist (projFixedByStabilizer X (t ⊞₂ p)) t ≤ dist (projFixedByStabilizer X (t ⊞₂ p)) (projFixedByStabilizer X (q ⊞₂ p)) + dist (projFixedByStabilizer X (q ⊞₂ p)) t :=
          dist_triangle _ _ _
      _ ≤ dist (t ⊞₂ p) (q ⊞₂ p) + dist q t := by
          exact add_le_add (ShareDistSmulTheory.distBound_12 (W := (w.core P).W') X (t ⊞₂ p) (q ⊞₂ p)) (le_of_eq (by rw [hproj]))
      _ ≤ (dist t q + dist p p) + dist q t := add_le_add (distBound _ _ _ _) le_rfl
      _ ≤ 2 * η := by rw [dist_self, dist_comm]; linarith
  rw [(w.core P).isometryInProof.dist_eq]
  refine hd.trans ?_
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have he := sc.valuePos
  set u := sc.T ^ (1 / 1000 : ℝ) with starProjectionInProof
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hIdealGtElim : u * u ≤ sc.T := by
    rw [starProjectionInProof, ← Real.rpow_add (by linarith)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    have : Fintype.card Φ ≤ Fintype.card (Φ × Fin (r + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    exact_mod_cast this
  have hMulEqGcongr : (ϱ : ℝ) ≤ u := by rw [coreInProof_106]; push_cast; exact hρ
  have h1 := ArtinLSeries.ResidueFamilyEstimates.HinnerInvEqOneDivTheory.mulBoundInProof_42 hscImpl
  have h13 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hprodImpl : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
    (mul_le_mul hΦ hMulEqGcongr (by positivity) hu0).trans hIdealGtElim
  have : 2 * η = 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
  rw [this]
  have expInProof_148 : 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 16 * (sc.T * sc.e) := by
    rw [mul_assoc]; gcongr
  have hTe : 0 ≤ sc.T * sc.e := by positivity
  have h1Impl : 1000 * (sc.T * sc.e) ≤ ResidueFamilyEstimates.oneInProof sc 1 := by rw [← mul_assoc]; exact h1
  linarith


end ArtinLSeries.ShiftedCoefficientFamilies.CoreRpowAddTheory
