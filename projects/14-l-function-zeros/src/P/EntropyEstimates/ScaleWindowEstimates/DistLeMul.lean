module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

theorem distLeMul_10 {sc : UltrafilterTendstoAtTopRepData} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q' a) {submoduleInProof_35 : ℕ} (hNBound_4 : 1 ≤ submoduleInProof_35)
    (hcop : ∀ P ∈ sc.ω.S, Nat.Coprime submoduleInProof_35 P) {Δ : Type} [Fintype Δ] {c : MixedSampleSpace → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : MixedSampleSpace → ZMod q'} (hX' : IsUniformLocal X')
    (indepInProof_47 : Indep X' c) (κ : Δ → ℤ) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X)
    (hpr : eventProbability (fun o => lieLeNorm X o ≠ κ (c o) + submoduleInProof_35 * lieLeNorm X' o) ≤ sc.τ / 4) :
    dist (J.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry c) (J'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry c) ≤ 50 * sc.e := by
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hConstantCoeffEqZero_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry c))
        (w.A.reduceFiltration P (J'.Y X') ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry c)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J'.names X' hX'
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    obtain ⟨E', hInfinitePlaceIdentity, hAlgebraMapToAlgebra, hEImpl, -⟩ := zModLeDist hX' indepInProof_47 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have hPowEqBy_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hConstantCoeffEqZero_2]
      push_cast
      have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      linarith only [hSumMemRange, J'.hat]
    have hCoprimeIdentity_2 : Nat.Coprime submoduleInProof_35 ((P : ℕ) ^ sc.n) := Nat.Coprime.pow_right _ (hcop P hP)
    obtain ⟨β, hCStrictBound⟩ : ∃ β : (ZMod ((P : ℕ) ^ sc.n))ˣ, (β : ZMod ((P : ℕ) ^ sc.n)) = (submoduleInProof_35 : ZMod _) :=
      ⟨ZMod.unitOfCoprime submoduleInProof_35 hCoprimeIdentity_2, ZMod.coe_unitOfCoprime submoduleInProof_35 hCoprimeIdentity_2⟩
    have hb := Indep.mvPolynomialDvdAeval hInfinitePlaceIdentity hAlgebraMapToAlgebra (fun _ => Units.mulLeft β)
    have hLatticeEqBy : IsUniformLocal (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) := hb.1
    have hTrueIdentity : Indep (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) c := hb.2
    obtain ⟨E, hBallIdentity_2⟩ : ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) :=
      ⟨_, rfl⟩
    have hsh := Indep.mvPolynomialDvdAeval hInfinitePlaceIdentity hAlgebraMapToAlgebra
      (fun d => (Units.mulLeft β).trans (Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
    have squarefreeInProof_10 : IsUniformLocal E := by rw [hBallIdentity_2]; exact hsh.1
    have idealSpan_49 : ZModCondition_2 sc.τ E (lieLeNorm X) := by
      refine ⟨squarefreeInProof_10, ?_⟩
      have hsum := AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => E' ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm X') ω)
        (C := fun ω => lieLeNorm X ω ≠ κ (c ω) + submoduleInProof_35 * lieLeNorm X' ω)
        (A := fun ω => E ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [submoduleInProof_2] at hB ⊢
        rw [hBallIdentity_2]
        beta_reduce
        rw [hC, hB, hCStrictBound]
        push_cast
        ring
    have hZModConditionEqBy : ZModCondition_2 sc.τ E' (lieLeNorm X') := ⟨hInfinitePlaceIdentity, by linarith⟩
    have d₁ := h₁ E idealSpan_49
    have d₂ := h₂ E' hZModConditionEqBy
    have hcone : w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c = w.coneImpl P sc.n a E' ⊞₂ entropyFiltration (w.A.res P) c := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).rangeStepEq hc, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have hs := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.of_applyInProof
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hLatticeEqBy hTrueIdentity
      have hu := ZeroFreeHalfPlane.Cone.spanRangeIdentity_8 (w.sys P h7) J.of_applyInProof β hInfinitePlaceIdentity
      simp only [one_smul] at hs
      rw [hu] at hs
      rw [hBallIdentity_2]
      exact hs
    rw [resIdentity_4 P hc]
    calc dist (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) c) (w.A.reduceFiltration P (J'.Y X') ⊞₂ entropyFiltration (w.A.res P) c)
        ≤ dist (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) c) (w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c) +
          dist (w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c) (w.A.reduceFiltration P (J'.Y X') ⊞₂ entropyFiltration (w.A.res P) c) :=
          dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (distBound _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hH : H c ≤ sc.G := by
    have h1 := logBound_3 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.tEqLeSelfPowLe]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.maxBound]
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hF0 : (entropyFiltration w.A.toGaussianGeometry c).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hc hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.distLeAdd_2 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDepGtIdentity
  linarith

end ArtinLSeries.MatrixDimDimData
