module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes
public import P.ResidueBoxProfiles.ShiftedFamilyCores.ZModLePow
public import P.ResidueBoxProfiles.ShiftedFamilyCores.RevMotive
public import P.ResidueBoxProfiles.ShiftedFamilyCores.AddLePow
public import P.ResidueBoxProfiles.ShiftedFamilyCores.ZModLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.RpowSubLeMulInvIffTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory ArtinLSeries.Pair

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem powBoundInProof_1208 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 8 := by
  have e5 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [e5]
  have b1Impl := mulNotMemNonunits_2 (c := 16) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

private theorem addLePow_136 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 3)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have e3Impl : -((1 / 3 : ℝ) ^ 3) = -(1 / 27) := by norm_num
  rw [e3Impl]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add hT0Impl, Real.rpow_sub hT0Impl, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le, mul_assoc, ← Real.rpow_add hT0Impl]
    norm_num
  have b1Impl := mulNotMemNonunits_2 (c := 3) hT (u := -(1 / 2)) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have b2Impl := mulNotMemNonunits_2 (c := 9) hT (u := 2 / 1000 - 1) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have b3Impl := mulNotMemNonunits_2 (c := 48) hT (u := 3 / 1000 - 21) (v := -(1 / 27)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

theorem zModBound_21 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α))
    (hst : ∀ α, MeasurableCondition sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (differentiableOnEqExp : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (eqvInProof_52 : IsUniformLocal (pairVariables X A)) :
    sc.ω.EvalGtNcardCondition (ResidueFamilyEstimates.oneInProof sc 5 / 8) fun P =>
      ∀ E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
        (∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w.A.reduceFiltration P (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A)))
          ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A)) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  classical
  obtain ⟨coefficientNormInProof_3, logInProof_151, hE2Nonneg⟩ := hscImpl
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) coefficientNormInProof_3
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hXIdentity_2
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with hAEqAdd_2
  have ha1Impl : 1 ≤ a := Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3) (by norm_num)
  have hNa : (N : ℝ) ≤ a := hnm
  have hwt : ∀ α : Φ × Fin (r + 1), (ArtinLSeries.Pair.wt ρ₀ α : ℝ) ≤ a := fun α => by
    refine le_trans ?_ hρ
    simp only [ArtinLSeries.Pair.wt, NNReal.coe_add, NNReal.coe_natCast]
    gcongr
    exact_mod_cast Nat.sub_le r α.2
  have hr1 : (r : ℝ) + 1 ≤ 2 * a := by
    have : (r : ℝ) ≤ a := le_trans (by simp) hρ
    linarith
  have inlInProof_57 := sc.valuePos_2
  have hPY : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ a := fun P hP => by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 (sc.existsComputableEffectiveCase P hP).2
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ a := logInProof_151
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω
    (powGtDist_2 ⟨coefficientNormInProof_3, logInProof_151, hE2Nonneg⟩ v ρ₀ hρ J differentiableOnEqExp hnm X A eqvInProof_52)
    (zModLeDist_3 ⟨coefficientNormInProof_3, logInProof_151, hE2Nonneg⟩ v J hnm X A eqvInProof_52)) (by simpa [ResidueFamilyEstimates.oneInProof] using powBoundInProof_1208 coefficientNormInProof_3) ?_
  rintro P errInProof_14 ⟨hcomapImpl, submoduleMatrix_8⟩ E hE hEX
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
  obtain ⟨E₁, hIndepIdentity_75, hPair_5, hPair_6⟩ := zModLePow_3 X A eqvInProof_52 E hE hEX
  obtain ⟨hCoeffMemExpBound, hA, -⟩ := indepIff.1 hIndepIdentity_75
  have analyticAtInProof_74 := matrixZModZModGt v hIndepIdentity_75
  obtain ⟨hI, hU⟩ := submoduleIndepBoxZModGt analyticAtInProof_74
  let κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ sc.n) := fun α z => (((z.val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  let E' : Φ × Fin (r + 1) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n) := fun α o => zMod_90 v (E₁ o) α + κ α (A o α)
  have hInfinitePlaceIdentity : ∀ α, IsUniformLocal (E' α) := fun α => by
    obtain ⟨hF, -, hi⟩ := indepIff.1 (hU α)
    exact (Indep.mvPolynomialDvdAeval hF hi fun c => Equiv.addRight (κ α c)).1
  have hSubmoduleBound_2 : ∀ α, eventProbability (fun o => E' α o ≠ submoduleInProof_2 _ (lieLeNorm fun o' => zMod_23 (A o') (polynomialIdentityGt_2 v (lift (X o'))) α) o) ≤
      3 * (sc.T ^ 4)⁻¹ := fun α => by
    have h := zModLePow_13 v hvImpl X A eqvInProof_52 E₁ (q₀ := ∑ β, (Q' β : ℝ))
      (fun β => Finset.single_le_sum (fun β _ => Nat.cast_nonneg (Q' β)) (Finset.mem_univ β)) hPair_6 α
    refine le_trans h (addLePow_112 coefficientNormInProof_3 hAEqAdd_2 hE2Nonneg sc.valuePos sc.hPowBound_2 ?_ ?_)
    · have hMulBound_29 : 0 ≤ sc.τ / sc.T := by positivity
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_right hNa hMulBound_29) (by positivity) (by positivity)
    · have hValueEqZero_29 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hsum : ((r : ℝ) + 1) * 3 ^     r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by
        rw [Finset.mul_sum]
        calc ∑ β, ((r : ℝ) + 1) * 3 ^ r * (Q' β : ℝ) ≤ ∑ _β : Φ × Fin (r + 1), Q α * (sc.T ^ (10 : ℕ))⁻¹ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [le_mul_inv_iff₀ (by positivity)]
              nlinarith [hQ α β]
          _ = N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by simp [hXIdentity_2]
      have h10Impl : (sc.T ^ (10 : ℕ))⁻¹ = sc.T ^ (-(10 : ℝ)) := by
        rw [Real.rpow_neg hT0Impl.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ hValueEqZero_29]
      calc ((r : ℝ) + 1) * 3 ^ r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := hsum
        _ ≤ a * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by gcongr
        _ = a * sc.T ^ (-(10 : ℝ)) * Q α := by rw [h10Impl]; ring
  have hPowBound_4 : ∀ α, dist (w.A.reduceFiltration P ((J α).Y fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α))
      (w.coneImpl P sc.n (g α) (E' α)) ≤ 3 / sc.T := fun α => submoduleMatrix_8 α (E' α) (hInfinitePlaceIdentity α) (hSubmoduleBound_2 α)
  have hasCompactSupportInProof_5 := (iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA
  have hA' : ∀ α, Loc fun o => A o α := fun α => (hasCompactSupportInProof_5.1 α).1
  have hSpanGtArtinLSeries : boxSum Finset.univ (fun α => ArtinLSeries.Pair.wt ρ₀ α • w.coneImpl P sc.n (g α) (E' α)) ⊞₂
        normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (ArtinLSeries.Pair.wt ρ₀) =
      (w.core P).evalEqZero_2 (boxSum Finset.univ (fun α => spanRange (w.sys P h7) sc.n (ArtinLSeries.Pair.wt ρ₀ α • g α) (E' α)) ⊞₂
        normLeBoundedContinuousFunction (w.core P).W' (fun α o => A o α) (ArtinLSeries.Pair.wt ρ₀)) := by
    rw [Core.coneIdentityMatrixEq, ZeroFreeHalfPlane.spanIdentity_10 (w.core P), ZeroFreeHalfPlane.unfoldSpanIdentityEq _ (w.core P) hA']
    congr 1
    congr 1
    funext α
    simp only [PairMemDomUpperData.coneImpl, h7, ↓reduceDIte]
    rw [Cone.matrixMatrixMembershipMem (w.sys P h7) (hst α) _ (hInfinitePlaceIdentity α), Core.isometryDistEqEq]
  have hPowEqPowLePowRight_22 := spanIdentity_131 (w := w) P h7 sc.n ρ₀ hst hg (fun o => zMod_90 v (E₁ o)) A hI hU κ
  have hCoreIdentity_35 := coreInProof_71 (w := w) P h7 sc.n v ρ₀ hst E₁ hCoeffMemExpBound A hA
  have ht' : ((r : ℝ) + 1) * (2 * N * (sc.τ / sc.T)) ≤ sc.T ^ (-(84 : ℝ)) := by
    have hMulBound_29 : 0 ≤ sc.τ / sc.T := by positivity
    refine le_trans ?_ (mulLePow_56 coefficientNormInProof_3 hAEqAdd_2 hE2Nonneg sc.valuePos sc.hPowBound_2 inlInProof_57)
    have : 2 * (N : ℝ) * (sc.τ / sc.T) ≤ 2 * a * (sc.τ / sc.T) := by gcongr
    exact mul_le_mul hr1 this (by positivity) (by positivity)
  have hPowEqRpowLeOneOfOneLeOfNonpos_2 : sc.T ^ (-(84 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3) (by norm_num)
  have hD := distCore_2 (w := w) P sc.n v (artinLSeriesMatrix ρ₀ g) (fun φ i => measurableCondition_2 (hst (φ, i)) _)
    (ϱ := a) (fun φ i m μ => by
      simp only [artinLSeriesMatrix, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have h1 : ((g (φ, i) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hg (φ, i) m μ
      have h2 := hwt (φ, i)
      simp only [ArtinLSeries.Pair.wt] at h2
      have h3 : (0 : ℝ) ≤ ((g (φ, i) m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith [NNReal.coe_nonneg ((((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀))])
    E₁ E hCoeffMemExpBound hE (t := 2 * N * (sc.τ / sc.T)) (by positivity) (le_trans ht' hPowEqRpowLeOneOfOneLeOfNonpos_2) hPair_5
  have h12 : dist (boxSum Finset.univ (fun α => ArtinLSeries.Pair.wt ρ₀ α •
        w.A.reduceFiltration P ((J α).Y fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α)) ⊞₂
          normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (ArtinLSeries.Pair.wt ρ₀))
      (boxSum Finset.univ (fun α => ArtinLSeries.Pair.wt ρ₀ α • w.coneImpl P sc.n (g α) (E' α)) ⊞₂
        normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (ArtinLSeries.Pair.wt ρ₀)) ≤ a * a * 3 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (distBound_7 _ _ _).trans ?_
    calc ∑ α ∈ Finset.univ, dist (ArtinLSeries.Pair.wt ρ₀ α •
            w.A.reduceFiltration P ((J α).Y fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α))
            (ArtinLSeries.Pair.wt ρ₀ α • w.coneImpl P sc.n (g α) (E' α))
        ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), a * (3 / sc.T) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [RadialMetricAction.distIdentity]
          exact mul_le_mul (hwt α) (hPowBound_4 α) dist_nonneg (by linarith)
      _ = N * (a * (3 / sc.T)) := by simp [hXIdentity_2]
      _ ≤ a * (a * (3 / sc.T)) := by gcongr
      _ = a * a * 3 / sc.T := by ring
  have memComplSingletonIff_7 : dist ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E₁ v ⊞₂ coreInProof_27 P ρ₀ A))
      ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A)) ≤
      dist ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E₁ v))
        ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v)) := by
    rw [Core.coneIdentityMatrixEq, Core.coneIdentityMatrixEq]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have hSpanGtArtinLSeries_2 : boxSum Finset.univ (fun α => ArtinLSeries.Pair.wt ρ₀ α • w.coneImpl P sc.n (g α) (E' α)) ⊞₂
        normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (ArtinLSeries.Pair.wt ρ₀) =
      (w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E₁ v ⊞₂ coreInProof_27 P ρ₀ A) :=
    hSpanGtArtinLSeries.trans ((congrArg (w.core P).evalEqZero_2 hPowEqPowLePowRight_22).trans (congrArg (w.core P).evalEqZero_2 hCoreIdentity_35.symm))
  have hLogLeS : 0 ≤ (sc.n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hk := powBoundInProof_642 coefficientNormInProof_3 hAEqAdd_2 (by positivity) ht' hLogLeS (hPY P errInProof_14)
  have hCardEqMul : (Fintype.card Φ : ℝ) ≤ a := by
    refine le_trans ?_ hNa
    rw [hXIdentity_2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [show (0 : ℝ) ≤ Fintype.card Φ from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
  have hz : (Fintype.card Φ : ℝ) * (4 * a * (r + 1) *
      toFunToLex ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P)) ≤ 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by
    have hValueNonneg_22 : 0 ≤ toFunToLex ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P) := Real.sqrt_nonneg _
    calc (Fintype.card Φ : ℝ) * (4 * a * (r + 1) * toFunToLex ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P))
        ≤ a * (4 * a * (2 * a) * (2 * sc.T ^ (-(21 : ℝ)))) := by gcongr
      _ = 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by ring
  rw [hSpanGtArtinLSeries_2] at h12
  have hfin := addLePow_136 coefficientNormInProof_3 hAEqAdd_2 hcomapImpl h12 (le_trans (le_trans memComplSingletonIff_7 hD) hz)
  have htriImpl := dist_triangle4 (w.A.reduceFiltration P (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A)))
    (boxSum Finset.univ (fun α => ArtinLSeries.Pair.wt ρ₀ α •
        w.A.reduceFiltration P ((J α).Y fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α)) ⊞₂
          normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (ArtinLSeries.Pair.wt ρ₀))
    (boxSum Finset.univ (fun α => ArtinLSeries.Pair.wt ρ₀ α • w.coneImpl P sc.n (g α) (E' α)) ⊞₂
        normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (ArtinLSeries.Pair.wt ρ₀))
    ((w.core P).evalEqZero_2 (coreInProof_24 P sc.n (artinLSeriesMatrix ρ₀ g) E v ⊞₂ coreInProof_27 P ρ₀ A))
  rw [hSpanGtArtinLSeries_2] at htriImpl
  have e3Impl : ResidueFamilyEstimates.oneInProof sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e3Impl]
  exact htriImpl.trans hfin


end ArtinLSeries.ShiftedCoefficientFamilies.RpowSubLeMulInvIffTheory
