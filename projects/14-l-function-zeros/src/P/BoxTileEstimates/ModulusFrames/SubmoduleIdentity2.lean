module
public import P.BoxTileEstimates.ModulusFrames.SpanUniv
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.ResidueConePoints.CoordinateUpdates.UpdateHconv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AddLeLog2
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.GaloisPrimeEstimates.DigitExpansions.UnfoldEqOrLtLe
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem zModIdentity_261 {q submoduleInProof_35 q' P Ω : ℕ} [NeZero q] [NeZero submoduleInProof_35] [NeZero q'] (x₁ : ZMod q) (e : ZMod submoduleInProof_35)
    (x' : ZMod q') (hP : P ∣ submoduleInProof_35) (mvPowerSeriesPderiv : Ω ∣ q) (hgood : ¬ Ω ≤ x₁.val % Ω + submoduleInProof_35 * q') :
    (((x₁ + (e.val : ZMod q) + ((submoduleInProof_35 * x'.val : ℕ) : ZMod q)).val : ZMod P),
        (x₁ + (e.val : ZMod q) + ((submoduleInProof_35 * x'.val : ℕ) : ZMod q)).val / Ω) =
      ((((x₁.val + e.val : ℕ)) : ZMod P), x₁.val / Ω) := by
  have he : e.val < submoduleInProof_35 := ZMod.val_lt e
  have hx' : x'.val < q' := ZMod.val_lt x'
  have hx₁ : x₁.val < q := ZMod.val_lt x₁
  have hs : e.val + submoduleInProof_35 * x'.val < submoduleInProof_35 * q' := by
    have : submoduleInProof_35 * x'.val + submoduleInProof_35 ≤ submoduleInProof_35 * q' := by
      calc submoduleInProof_35 * x'.val + submoduleInProof_35 = submoduleInProof_35 * (x'.val + 1) := by ring
        _ ≤ submoduleInProof_35 * q' := Nat.mul_le_mul_left _ hx'
    omega
  have hValuePos_45 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · subst h; simp at hgood
    · exact h
  have hmodImpl := Nat.div_add_mod' x₁.val Ω
  have hr := Nat.mod_lt x₁.val hValuePos_45
  have ha : x₁.val / Ω < q / Ω := Nat.div_lt_div_of_lt_of_dvd mvPowerSeriesPderiv hx₁
  have hq : q / Ω * Ω = q := Nat.div_mul_cancel mvPowerSeriesPderiv
  have hle : (x₁.val / Ω + 1) * Ω ≤ q := by
    calc (x₁.val / Ω + 1) * Ω ≤ q / Ω * Ω := Nat.mul_le_mul_right _ ha
      _ = q := hq
  have hsum : x₁.val + (e.val + submoduleInProof_35 * x'.val) < q := by
    have : (x₁.val / Ω + 1) * Ω = x₁.val / Ω * Ω + Ω := by ring
    omega
  have hcast : x₁ + (e.val : ZMod q) + ((submoduleInProof_35 * x'.val : ℕ) : ZMod q) =
      ((x₁.val + (e.val + submoduleInProof_35 * x'.val) : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hvalImpl : (x₁ + (e.val : ZMod q) + ((submoduleInProof_35 * x'.val : ℕ) : ZMod q)).val = x₁.val + (e.val + submoduleInProof_35 * x'.val) := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  rw [hvalImpl]
  refine Prod.ext ?_ ?_
  · have h0 : ((submoduleInProof_35 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff submoduleInProof_35 P).2 hP
    simp only
    push_cast
    rw [h0]; ring
  · simp only
    have hx : x₁.val + (e.val + submoduleInProof_35 * x'.val) = (x₁.val % Ω + (e.val + submoduleInProof_35 * x'.val)) + Ω * (x₁.val / Ω) := by
      have := Nat.mod_add_div x₁.val Ω
      omega
    rw [hx, Nat.add_mul_div_left _ _ hValuePos_45, Nat.div_eq_of_lt (by omega), zero_add]

private theorem univLeCard_5 {q Ω L : ℕ} [NeZero q] (mvPowerSeriesPderiv : Ω ∣ q) (hValuePos_45 : 0 < Ω) :
    (((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℕ) : ℝ) / (Fintype.card (ZMod q) : ℝ) ≤
      (L : ℝ) / Ω := by
  classical
  set f : Fin (q / Ω) × Fin L → ZMod q := fun p => ((p.1.val * Ω + (Ω - L) + p.2.val : ℕ) : ZMod q)
  have hsub : (Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hxq : x.val < q := ZMod.val_lt x
    have hr := Nat.mod_lt x.val hValuePos_45
    refine ⟨(⟨x.val / Ω, Nat.div_lt_div_of_lt_of_dvd mvPowerSeriesPderiv hxq⟩, ⟨x.val % Ω - (Ω - L), by omega⟩), ?_⟩
    simp only [f]
    have hmodImpl := Nat.div_add_mod' x.val Ω
    have : x.val / Ω * Ω + (Ω - L) + (x.val % Ω - (Ω - L)) = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ZMod.card, div_le_div_iff₀ hq0Impl (by exact_mod_cast hValuePos_45)]
  have h1 : ((q / Ω : ℕ) : ℝ) * Ω = q := by exact_mod_cast Nat.div_mul_cancel mvPowerSeriesPderiv
  calc ((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℝ) * Ω
      ≤ ((q / Ω * L : ℕ) : ℝ) * Ω := by gcongr
    _ = L * q := by rw [← h1]; push_cast; ring_nf

private theorem locGt_4 {Γ Δ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) (f : Γ → Δ) : Loc (fun ω => f (V ω)) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun ω ω' h => congrArg f (hI h)⟩

private theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B :=
  measureReal_mono (fun ω hω => h ω hω)

private theorem distLeMul_101 {K : Type} [Field K] (W : GaussianGeometry K) {P q Ω : ℕ} [NeZero P] [NeZero q]
    {V : MixedSampleSpace → ((ZMod P × ZMod q) × (ZMod P × ZMod q))} (hV : Loc V) {τ T : ℝ}
    (hpr : eventProbability (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω) ≠ ((V ω).2.1, (V ω).2.2.val / Ω)) ≤ τ)
    (hτ : τ ≤ 1 / 2) (hT : Real.log ((P : ℝ) * q) ≤ T) :
    dist (entropyFiltration W fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) (entropyFiltration W fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) ≤
      2 * binEntropyBound τ T := by
  let g : ZMod P × ZMod q → ZMod P × Fin q := fun p =>
    (p.1, ⟨p.2.val / Ω, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt p.2)⟩)
  have e1 : entropyFiltration W (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) = entropyFiltration W (fun ω => g (V ω).1) :=
    MeasurableIndicatorConstIffMemMapTheory.updateEq (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  have e2 : entropyFiltration W (fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) = entropyFiltration W (fun ω => g (V ω).2) :=
    MeasurableIndicatorConstIffMemMapTheory.updateEq (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  rw [e1, e2]
  refine distLeMul_3 W (locGt_4 hV (fun v => g v.1)) (locGt_4 hV (fun v => g v.2)) ?_ hτ ?_
  · refine le_trans (unfoldMeasureRealMonoLe_2 fun ω h => ?_) hpr
    intro h'; apply h
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h' ⊢; exact h'
  · simpa [Fintype.card_prod, ZMod.card] using hT

private theorem locGt_19 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    Loc (fun ω => (Z ω, Z' ω)) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨I ∪ I', fun ω ω' hh => ?_⟩
  exact Prod.ext (hI fun i hi => hh i (by simp [hi])) (hI' fun i hi => hh i (by simp [hi]))

private theorem zModSubmoduleGt {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' submoduleInProof_35 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (submoduleInProof_35 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
    (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)) (hU : IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    IsUniformLocal (fun ω k => submoduleZMod_41 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.submoduleIndep hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (submoduleZMod_41 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, submoduleZMod_41]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact submoduleIndepEquivGt h1

private theorem powBoundInProof_1179 {T β Ω L Q : ℝ} {c' : ℕ} (hc : 40 ≤ c') (hT : 100 ≤ T) (hβ : 1 ≤ β) (mvPowerSeriesPderiv : 0 < Ω)
    (hL : 0 ≤ L) (h1 : L * (β * T) ^ (2 * c') ≤ Q) (h2 : Q ≤ 2 * T ^ c' * Ω) :
    L / Ω ≤ ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have isPreconnectedInProof_12 : (0 : ℝ) < T ^ c' := by positivity
  have hA : T ^ (2 * c') ≤ (β * T) ^ (2 * c') :=
    pow_le_pow_left₀ hT0Impl.le (by nlinarith) _
  have hLogBound_47 : L * (T ^ c' * T ^ c') ≤ 2 * T ^ c' * Ω := by
    calc L * (T ^ c' * T ^ c') = L * T ^ (2 * c') := by rw [two_mul, pow_add]
      _ ≤ L * (β * T) ^ (2 * c') := mul_le_mul_of_nonneg_left hA hL
      _ ≤ Q := h1
      _ ≤ 2 * T ^ c' * Ω := h2
  have hPowEqBy_777 : L * T ^ c' ≤ 2 * Ω := by
    have : T ^ c' * (L * T ^ c') ≤ T ^ c' * (2 * Ω) := by nlinarith
    exact le_of_mul_le_mul_left this isPreconnectedInProof_12
  have zModCastHom_3 : (2 : ℝ) ^ 17 ≤ T ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
  have hbig : 2 * (2 * T) ^ 16 ≤ T ^ c' := by
    calc 2 * (2 * T) ^ 16 = 2 ^ 17 * T ^ 16 := by ring
      _ ≤ T ^ 24 * T ^ 16 := by gcongr
      _ = T ^ 40 := by ring
      _ ≤ T ^ c' := pow_le_pow_right₀ coefficientNormInProof hc
  rw [div_le_iff₀ mvPowerSeriesPderiv, show ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 * Ω = Ω / (2 * T) ^ 16 by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hbig hL]

private theorem factorialLeExp_3 {T S z β M : ℝ} (hT : 100 ≤ T) (hS : 1 ≤ S) (hz : 0 ≤ z) (hCoeffMemS : z ≤ S)
    (mvPolynomialInProof_11 : S ^ 4 ≤ T) (hβ : 0 < β) (hM0Impl : 0 ≤ M) (hM : M ≤ S * T) :
    2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) ≤ M * β / (2 * S ^ 2) := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hsq : √T ≤ T := by
    rw [Real.sqrt_le_left hT0Impl.le]; nlinarith
  have hSqrtEqMulNonneg : 0 ≤ √T := Real.sqrt_nonneg T
  have hkeyImpl : √T * M * z * (2 * S ^ 2) ≤ T ^ 4 := by
    calc √T * M * z * (2 * S ^ 2) ≤ T * (S * T) * S * (2 * S ^ 2) := by gcongr
      _ = 2 * S ^ 4 * T ^ 2 := by ring
      _ ≤ 2 * T * T ^ 2 := by gcongr
      _ ≤ T ^ 4 := by nlinarith [pow_pos hT0Impl 2, pow_pos hT0Impl 3]
  have hL : 2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) =
      M * β * (√T * M * z / T ^ 4) := by
    field_simp
  have h1 : √T * M * z / T ^ 4 ≤ 1 / (2 * S ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hL]
  calc M * β * (√T * M * z / T ^ 4) ≤ M * β * (1 / (2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * β / (2 * S ^ 2) := by ring

theorem submoduleIdentity_118 (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (ch : Finset σ) (q' submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (submoduleInProof_35 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α) →
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
      (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)), IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.rootInProof_3 (Q j) (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X'))
        (w.fderivBound N (expInProof_25 sc g) Ω (Q j) (A j) (submoduleZMod_41 ch X₁ E X')) ≤
      w.rootInProof_3 (Q j) (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X')) (w.spanUniv_30 (expInProof_25 sc g) Ω (Q j) (A j) X₁ E) +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
  refine ⟨40, fun c' hc' w _ sc g S z hM σ _ _ N a q Ω _ hF J ch q' submoduleInProof_35 _ _ m Q A _ hLogLePow_11 hFilterSubsetIdentity hNBound_4 hq'
    X₁ E X' hU j => ?_⟩
  have : NeZero ((Q j : ℕ)) := ⟨(Q j).2.ne_zero⟩
  set X := submoduleZMod_41 ch X₁ E X' with hAlgebraMapEqEval
  set W := w.A.toGaussianGeometry with hW
  set t := expInProof_25 sc g with ht
  set s := Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A j with hs
  set T2Impl : ℝ := 2 * sc.T with hT2Impl
  set e0 : ℝ := 1 / T2Impl ^ 3 with he0
  set τ₀ : ℝ := (e0 / T2Impl) ^ 4 with isSymmInProof_32
  have evalInProof_31 : IsUniformLocal (fun ω k => X k ω) := zModSubmoduleGt ch X₁ E X' hU
  have hVolumeIcoIdentity : ∀ k, IsUniformLocal (X₁ k) := fun k => volumeIco (submoduleIndepEquivGt hU) k
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c' := by omega
  have logInProof_149 : sc.T ^ c' ≤ g.β := hM.logBound.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) logInProof_149
  have hS1 : 1 ≤ S := by linarith [hM.hOneLeZ, hM.mulLeDim]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by omega)) hM.hPowBound_19
  have mvPolynomialInProof_11 : S ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.hPowBound_19
  have hValuePos_45 : ∀ α, 0 < Ω α := by
    intro α
    rcases Nat.eq_zero_or_pos (Ω α) with h | h
    · have := hF.hDvd α
      rw [h, zero_dvd_iff] at this
      exact absurd this (NeZero.ne (q α))
    · exact h
  have hτ : ∀ α ∈ ch, (submoduleInProof_35 α * q' α : ℝ) / Ω α ≤ τ₀ := by
    intro α hα
    exact powBoundInProof_1179 (Q := (q α : ℝ)) hc' hT hAddBound_15 (by exact_mod_cast hValuePos_45 α) (by positivity) (hq' α hα)
      (hF.hMulLeExp_2 α)
  have hByIdentity_805 : τ₀ ≤ 1 / 2 := by
    have hu0 : 0 ≤ e0 / T2Impl := by positivity
    have hu : e0 / T2Impl ≤ 1 / 2 := by
      rw [he0, hT2Impl, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ 2 * sc.T by linarith) 3]
    calc τ₀ = (e0 / T2Impl) ^ 4 := rfl
      _ ≤ e0 / T2Impl := pow_le_of_le_one hu0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := hu
  have differentiableOnEqExp : ∀ α, Real.log (((Q j : ℕ) : ℝ) * q α) ≤ T2Impl := by
    intro α
    have hP0 : (0 : ℝ) < ((Q j : ℕ) : ℝ) := by exact_mod_cast (Q j).2.pos
    have hq0Impl : (0 : ℝ) < (q α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [Real.log_mul hP0.ne' hq0Impl.ne']
    have h1 : Real.log ((Q j : ℕ) : ℝ) ≤ sc.T :=
      (Real.log_le_log hP0 (hLogLePow_11 j).2).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : Real.log (q α) ≤ sc.T := (hF.hCardBound α).trans (hM.mulLeDim.trans hST)
    rw [hT2Impl]; linarith
  have hk : ∀ k ∈ s, dist (entropyFiltration W fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1))
      (entropyFiltration W fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) ≤
      2 * binEntropyBound τ₀ T2Impl := by
    intro k hk
    have hkA : k.1 ∈ A j := (Finset.mem_filter.1 hk).2
    have hDivLtDivOfLtOfDvd : k.1 ∈ ch := hFilterSubsetIdentity j hkA
    have hdvd : (Q j : ℕ) ∣ submoduleInProof_35 k.1 := by
      rw [hNBound_4 _ hDivLtDivOfLtOfDvd, univFilter_6]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkA⟩)
    refine distLeMul_101 (V := fun ω => ((((X k ω).val : ZMod (Q j : ℕ)), X k ω),
      ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), X₁ k ω))) W ?_ ?_ hByIdentity_805 (differentiableOnEqExp k.1)
    · exact locGt_4 (locGt_19 evalInProof_31.1 hU.1) (fun p => ((((p.1 k).val : ZMod (Q j : ℕ)), p.1 k),
        ((((p.2 k).1.val + (p.2 k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (p.2 k).1)))
    · refine le_trans (unfoldMeasureRealMonoLe_2 (B := fun ω => X₁ k ω ∈
        (Finset.univ.filter fun x : ZMod (q k.1) => Ω k.1 ≤ x.val % Ω k.1 + submoduleInProof_35 k.1 * q' k.1)) fun ω hNeInProof => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hgood
        apply hNeInProof
        have := zModIdentity_261 (X₁ k ω) (E k ω) (X' k ω) hdvd (hF.hDvd k.1) hgood
        simp only [X, submoduleZMod_41, hDivLtDivOfLtOfDvd, ↓reduceIte]
        exact this
      · refine (ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.cardBound_28 (hVolumeIcoIdentity k) _).trans ?_
        refine (univLeCard_5 (hF.hDvd k.1) (hValuePos_45 k.1)).trans ?_
        have := hτ k.1 hDivLtDivOfLtOfDvd
        push_cast at this ⊢
        exact this
  have hLocIdentity_17 : ∀ k, Loc (fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1)) := fun k =>
    locGt_4 evalInProof_31.1 (fun v => (((v k).val : ZMod (Q j : ℕ)), (v k).val / Ω k.1))
  have hLocIdentity_48 : ∀ k, Loc (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) :=
    fun k => locGt_4 hU.1 (fun v => ((((v k).1.val + (v k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (v k).1.val / Ω k.1))
  have hx0 : (w.fderivBound N t Ω (Q j) (A j) X).firstMoment = 0 :=
    w.spanEqZero_2 s (fun _ => t.toNNReal) _ (fun k _ => valueEqZero_44 W (hLocIdentity_17 k))
  have hMulNeZeroDistinct : (w.spanUniv_30 t Ω (Q j) (A j) X₁ E).firstMoment = 0 :=
    w.spanEqZero_2 s (fun _ => t.toNNReal) _ (fun k _ => valueEqZero_44 W (hLocIdentity_48 k))
  have hy0 : (w.spanUniv_7 N J X).firstMoment = 0 := by
    have : w.spanUniv_7 N J X = w.spanUniv_6 (fun k : σ × Fin N => J k.1) (fun _ => 1) X := by
      simp only [PairMemDomUpperData.spanUniv_7, PairMemDomUpperData.spanUniv_6, PairMemDomUpperData.spanUniv_2, one_smul]
    rw [this]
    exact w.spanUnivEqZero _ _ evalInProof_31
  have hCardIdentity_43 : radius (w.spanUniv_7 N J X) ≤ 2 * √sc.T * (Fintype.card (σ × Fin N) : ℝ) :=
    cardBound_17 w sc (fun k : σ × Fin N => J k.1) X evalInProof_31
  have hAddEqSqrtNonneg : 0 ≤ binEntropyBound τ₀ T2Impl := Real.sqrt_nonneg _
  have hdist : dist (w.fderivBound N t Ω (Q j) (A j) X) (w.spanUniv_30 t Ω (Q j) (A j) X₁ E) ≤
      (Fintype.card (σ × Fin N) : ℝ) * ((t.toNNReal : ℝ) * (2 * binEntropyBound τ₀ T2Impl)) := by
    unfold PairMemDomUpperData.fderivBound PairMemDomUpperData.spanUniv_30
    refine (distBound_7 _ _ _).trans ((Finset.sum_le_sum (g := fun _ => (t.toNNReal : ℝ) * (2 * binEntropyBound τ₀ T2Impl)) fun k mulIdentity_8 => ?_).trans ?_)
    · exact (RadialMetricAction.distIdentity _ _ _).le.trans (mul_le_mul_of_nonneg_left (hk k mulIdentity_8) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_univ _
  have hCardEqBy : binEntropyBound τ₀ T2Impl ≤ 2 * e0 / T2Impl :=
    mulBoundInProof_23 (by rw [hT2Impl]; linarith) (by positivity)
      (by rw [he0]; exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by rw [hT2Impl]; linarith) (by norm_num))) (by positivity) le_rfl
  have hl := distHy (w.A.pl (Q j)) hy0 hy0 hx0 hMulNeZeroDistinct
  rw [dist_self, zero_mul, add_zero] at hl
  have hlt := (abs_le.1 hl).2
  have ht0Impl : 0 ≤ t := by rw [ht, expInProof_25]; have := g.hValuePos; positivity
  have htle : (t.toNNReal : ℝ) ≤ 2 * z * g.β := by
    rw [Real.coe_toNNReal _ ht0Impl, ht, expInProof_25]
    have hn : (sc.n : ℝ) ≤ z := hM.addBound_6
    have := g.hValuePos
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn this.le) hM.expBound_4 (Real.exp_pos _).le
            (mul_nonneg (by linarith [hM.hOneLeZ]) this.le)
      _ = 2 * z * g.β := by ring
  have hM0Impl : (Fintype.card (σ × Fin N) : ℝ) = ((Fintype.card σ * N : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hMle : ((Fintype.card σ * N : ℕ) : ℝ) ≤ S * sc.T := by
    push_cast
    have hN : (N : ℝ) ≤ sc.T := hF.expBound_3.trans (by
      calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _)
    exact mul_le_mul hF.card_le hN (by positivity) (by linarith)
  have hprodImpl : radius (w.spanUniv_7 N J X) * dist (w.fderivBound N t Ω (Q j) (A j) X) (w.spanUniv_30 t Ω (Q j) (A j) X₁ E) ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
    rw [hM0Impl] at hCardIdentity_43 hdist
    refine (mul_le_mul hCardIdentity_43 hdist dist_nonneg (by positivity)).trans ?_
    refine le_trans ?_ (factorialLeExp_3 hT hS1 (by linarith [hM.hOneLeZ]) hM.mulLeDim mvPolynomialInProof_11 g.hValuePos (by positivity) hMle)
    have hf2 : 2 * binEntropyBound τ₀ T2Impl ≤ 2 * (2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T)) := by
      have : 2 * e0 / T2Impl = 2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T) := by rw [he0, hT2Impl]
      linarith
    gcongr
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM.hOneLeZ])) g.hValuePos.le
  unfold PairMemDomUpperData.rootInProof_3 at hlt ⊢
  linarith

end ArtinLSeries
