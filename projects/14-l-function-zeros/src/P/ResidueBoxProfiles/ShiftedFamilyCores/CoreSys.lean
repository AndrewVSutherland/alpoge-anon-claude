module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LocLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.SqrtMulSelfRevTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory
open ArithmeticProofFramework.PrimePowerModules IsCompleteCAT0 ArtinLSeries.TableGenTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem addBound_509 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := powEqMatrix x y
  have hi := (abs_le.1 (matrixLeMul x y)).2
  have h2 : radius (x ⊞₂ y) ^ 2 ≤ (radius x + radius y) ^ 2 := by
    rw [h]; nlinarith [valueNonneg x, valueNonneg y]
  exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity [valueNonneg x, valueNonneg y]) two_ne_zero).1 h2

private theorem spanLeSum_6 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (addBound_509 _ _).trans (add_le_add le_rfl ih)

private theorem cardBound_247 {A : MixedSampleSpace → ∀ α, ZMod (Q α)} (hA : IsUniformLocal A) {z : ℝ} (hz : ∀ α, Real.log (Q α) ≤ z) :
    H A ≤ Fintype.card (Φ × Fin (r + 1)) * z := by
  rw [IsUniformLocal.H hA, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
  calc ∑ α, Real.log (Q α) ≤ ∑ _α : Φ × Fin (r + 1), z := Finset.sum_le_sum fun α _ => hz α
    _ = Fintype.card (Φ × Fin (r + 1)) * z := by simp

theorem coreInProof_73 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, MeasurableCondition sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (differentiableOnEqExp : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (eqvInProof_52 : IsUniformLocal (pairVariables X A))
    (P : Nat.Primes) (errInProof_14 : P ∈ sc.ω.S)
    (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : IsUniformLocal E)
    (hEX : ∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    radius (coreInProof_24 (w := w) P sc.n (artinLSeriesMatrix ρ₀ g) E v) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      radius (coreInProof_27 (w := w) P ρ₀ A) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      -(ResidueFamilyEstimates.oneInProof sc 3 * radius (coreInProof_27 (w := w) P ρ₀ A)) ≤
        conePairing (coreInProof_24 (w := w) P sc.n (artinLSeriesMatrix ρ₀ g) E v) (coreInProof_27 (w := w) P ρ₀ A) := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
  set t := coreInProof_24 (w := w) P sc.n (artinLSeriesMatrix ρ₀ g) E v with ht
  set p := coreInProof_27 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with coreInProof_106
  set u := sc.T ^ (1 / 1000 : ℝ) with starProjectionInProof
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) ≤ sc.T := zero_le_one.trans coefficientNormInProof
  have hu1 : 1 ≤ u := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu3 : u ^ 3 ≤ sc.T ^ (1 / 200 : ℝ) := by
    rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hu2 : u ^ 2 ≤ sc.T ^ (1 / 200 : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu3
  have hIdealGtElim : u * u ≤ sc.T := by
    rw [starProjectionInProof, ← Real.rpow_add (zero_lt_one.trans_le coefficientNormInProof)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hMulEqGcongr : (ϱ : ℝ) ≤ u := by rw [coreInProof_106]; push_cast; exact hρ
  have hcard : (Fintype.card (Φ × Fin (r + 1)) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    rw [hcard]
    have h0 : (0 : ℝ) ≤ Fintype.card Φ := by positivity
    nlinarith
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
  have zeroRe_2 : H A ≤ u * u :=
    (cardBound_247 hA differentiableOnEqExp).trans (mul_le_mul_of_nonneg_right hnm hu0)
  have logHeightInProof_10 : ∀ {Γ : Type} (Z : MixedSampleSpace → Γ), Loc Z → IsDeterminedBy Z A → radius (entropyFiltration (w.core P).W' Z) ≤ u := by
    intro Γ Z hZImpl hZord
    rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy hZImpl]
    calc √(H Z) ≤ √(u * u) := Real.sqrt_le_sqrt ((logIdentityCardBoundLe hA.1 hZord).trans zeroRe_2)
      _ = u := Real.sqrt_mul_self hu0
  have hpn : radius p ≤ u ^ 2 := by
    rw [hp]
    unfold coreInProof_27
    refine (addBound_509 _ _).trans ?_
    rw [valuationIdentity_3]
    have h1 : radius (boxSum (Finset.range r) fun i => entropyFiltration (w.core P).W' fun o => zMod_37 i (A o)) ≤ r * u := by
      refine (spanLeSum_6 _ _).trans ?_
      calc ∑ i ∈ Finset.range r, radius (entropyFiltration (w.core P).W' fun o => zMod_37 i (A o))
          ≤ ∑ _i ∈ Finset.range r, u :=
            Finset.sum_le_sum fun i _ => logHeightInProof_10 _ (hA.1.comp (zMod_37 i)) (fun o o' h => congrArg (zMod_37 i) h)
        _ = r * u := by simp
    have h2 := logHeightInProof_10 A hA.1 (fun o o' h => h)
    calc radius (boxSum (Finset.range r) fun i => entropyFiltration (w.core P).W' fun o => zMod_37 i (A o)) +
          ρ₀ * radius (entropyFiltration (w.core P).W' A) ≤ r * u + ρ₀ * u := by gcongr
      _ = ((r : ℝ) + ρ₀) * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have hLogLeS : (sc.n : ℝ) * Real.log P ≤ u := by
    have hPY := (sc.existsComputableEffectiveCase P errInProof_14).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.prop.pos
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := by gcongr
      _ ≤ u := hscImpl.2.1
  have hsq : √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by
    have hx1 : 1 ≤ ((r : ℝ) + 1) * u := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    calc √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P)
        ≤ √((((r : ℝ) + 1) * u) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fintype.card_fin, mul_assoc]
          push_cast
          calc ((r : ℝ) + 1) * (sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by gcongr
            _ ≤ (((r : ℝ) + 1) * u) ^ 2 := by nlinarith
      _ = ((r : ℝ) + 1) * u := Real.sqrt_sq (by positivity)
  have honeImpl : ∀ φ, radius (coneRev (w.sys P h7) sc.n (artinLSeriesMatrix ρ₀ g φ) (fun o l => E o (φ, l)) v) ≤
      ϱ * (((r : ℝ) + 1) * u) := by
    intro φ
    have hZImpl := addGt_30 P sc.n hE φ
    cases v with
    | none =>
      refine (ZeroFreeHalfPlane.Cone.sqrtBound_2 (w.sys P h7) (fun i => ha φ (Fin.rev i))
        (fun i μ hμ => hLamBound_3 φ (Fin.rev i) μ hμ) hZImpl).trans ?_
      gcongr
    | some z =>
      refine (ZeroFreeHalfPlane.Cone.sqrtBound_2 (w.sys P h7) (ha φ) (hLamBound_3 φ) (aevalIdentityGt P sc.n hZImpl z)).trans ?_
      gcongr
  have subIff_4 : radius t ≤ u ^ 3 := by
    rw [ht]
    unfold coreInProof_24
    simp only [h7, ↓reduceDIte]
    refine (spanLeSum_6 _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ => honeImpl φ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Φ : ℝ) * (ϱ * (((r : ℝ) + 1) * u)) = (Fintype.card Φ * ((r : ℝ) + 1)) * ϱ * u := by ring
      _ ≤ u * u * u := by
          gcongr
          rw [← hcard]; exact hnm
      _ = u ^ 3 := by ring
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have homogeneousComponentMemMove : ∀ g' : mixedRenamingGroup, moveVar g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, locUnfold_2 P sc.n h7 _ ha v hE g', dist_comm]
    refine (distInProof_5 P sc.n h7 _ ha hLamBound_3 v hE (hE.locInProof g')).trans ?_
    have hs := locLeMul_2 hscImpl P errInProof_14 hnm X hX E hE hEX g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := submoduleMatrixLePow X homogeneousComponentMemMove
  have hqp : 0 ≤ conePairing q p := by
    rw [hp]
    unfold coreInProof_27
    refine le_trans ?_ (matrixBound q _ _)
    have h1 : ∀ i, conePairing q (entropyFiltration (w.core P).W' fun o => zMod_37 i (A o)) = 0 := fun i =>
      (matrixIdentity_19 (modInProof.symm.mono (fun o o' h => h) (fun o o' h => congrArg (zMod_37 i) h)) hqX).2
    have h2 : conePairing q (entropyFiltration (w.core P).W' A) = 0 := (matrixIdentity_19 modInProof.symm hqX).2
    have h3 := matrixBound_2 q (Finset.range r) fun i => entropyFiltration (w.core P).W' fun o => zMod_37 i (A o)
    simp only [h1, Finset.sum_const_zero] at h3
    rw [matrixIdentity_2, h2, mul_zero]
    linarith
  have lamInProof_91 : η ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    have he := sc.valuePos
    have hprodImpl : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
      (mul_le_mul hΦ hMulEqGcongr (by positivity) hu0).trans hIdealGtElim
    have h1 := ArtinLSeries.ResidueFamilyEstimates.HinnerInvEqOneDivTheory.mulBoundInProof_42 hscImpl
    have h13 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
      unfold ResidueFamilyEstimates.oneInProof
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have h8Impl : η = 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
    rw [h8Impl]
    have hPowEqOnePow : 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 8 * (sc.T * sc.e) := by
      rw [mul_assoc]; gcongr
    have hTe : 0 ≤ sc.T * sc.e := by positivity
    have h1Impl : 1000 * (sc.T * sc.e) ≤ ResidueFamilyEstimates.oneInProof sc 1 := by rw [← mul_assoc]; exact h1
    linarith
  have hdist : dist t q ≤ ResidueFamilyEstimates.oneInProof sc 3 := by rw [dist_comm]; exact hqt.trans lamInProof_91
  refine ⟨subIff_4.trans hu3, hpn.trans hu2, ?_⟩
  have hd := (abs_le.1 (matrixLeDist_2 p t q)).1
  rw [matrixIdentity p q] at hd
  rw [matrixIdentity t p]
  have hpn0 := valueNonneg p
  nlinarith

end ArtinLSeries.ShiftedCoefficientFamilies.SqrtMulSelfRevTheory
