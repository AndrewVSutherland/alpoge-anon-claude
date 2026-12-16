module
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory.CoprimeOneLeftHneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem zModLeSqrt_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {S : UltrafilterTendstoAtTopRepData} {Q Q₂ q : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition S Q a) (J₂ : w.AtTopMeasureCondition S Q₂ a) {B : MixedSampleSpace → ZMod Q} {X : MixedSampleSpace → ZMod q}
    {D : MixedSampleSpace → ZMod Q₂} (hBX : IsUniformLocal (pairVariables B X)) (hD : IsUniformLocal D) (hDi : Indep D (pairVariables B X))
    (hQ₂ : 4 * (Q : ℝ) ≤ S.τ * Q₂) (hcard : (Q₂ : ℝ) ≤ Real.exp S.T) (hqQ : 4 * (q : ℝ) ≤ Q) {o : ℝ}
    (hip : conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B) ≤ o) :
    IsUniformLocal (pairVariables (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) X) ∧
      dist (projFixedByStabilizer X (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B))
        (projFixedByStabilizer X (J₂.Y (mvPolynomialPolynomial_2 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) (lieLeNorm X)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)))) ≤
        (70 * S.e + 20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) +
          Real.sqrt (2 * o + 2 * (70 * S.e + 20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) *
            Real.sqrt (Real.log Q)) := by
  classical
  set V : MixedSampleSpace → ZMod Q := mvPolynomialPolynomial_2 B (lieLeNorm X) with hVdef
  set B₂ : MixedSampleSpace → ZMod Q₂ := fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂) with hMatrix_35
  set W : MixedSampleSpace → ZMod Q₂ := mvPolynomialPolynomial_2 D (lieLeNorm V) with hWdef
  set W' : MixedSampleSpace → ZMod Q₂ := mvPolynomialPolynomial_2 B₂ (lieLeNorm X) with mvPolynomialRename_18
  have hB : IsUniformLocal B := ((indepIff).1 hBX).1
  have hX : IsUniformLocal X := ((indepIff).1 hBX).2.1
  have hIndepEqIndepIff_4 : Indep B X := ((indepIff).1 hBX).2.2
  have hV : IsUniformLocal V := IsUniformLocal.computableGt (IsUniformLocal.addGt hBX (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q)))
  have hFV : IsDeterminedBy V (pairVariables B X) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    simp only [hVdef, mvPolynomialPolynomial_2, lieLeNorm, h.1, h.2]
  have hDV : Indep D V := hDi.mono (fun _ _ h => h) hFV
  have hIndepEqMono_10 : Indep D (lieLeNorm V) := hDi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [lieLeNorm, hFV ω ω' h])
  have hW : IsUniformLocal W := IsUniformLocal.computableGt (IsUniformLocal.addGt ((indepIff).2 ⟨hD, hV, hDV⟩)
    (fun v : ZMod Q => (((v.val : ℤ)) : ZMod Q₂)))
  have hIndepIffIdentity_16 : IsUniformLocal (pairVariables D (pairVariables B X)) := (indepIff).2 ⟨hD, hBX, hDi⟩
  have hHW_2 : IsUniformLocal (pairVariables B₂ (pairVariables B X)) :=
    IsUniformLocal.addGt hIndepIffIdentity_16 (fun powBoundCastInjective : ZMod Q × ZMod q => (((powBoundCastInjective.1.val : ℕ)) : ZMod Q₂))
  have hB₂ : IsUniformLocal B₂ := ((indepIff).1 hHW_2).1
  have hIndepIffIdentity_40 : IsUniformLocal (pairVariables B₂ X) := (indepIff).2 ⟨hB₂, hX,
    ((indepIff).1 hHW_2).2.2.mono (fun _ _ h => h) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; exact h.2)⟩
  have hW' : IsUniformLocal W' := IsUniformLocal.computableGt (IsUniformLocal.addGt hIndepIffIdentity_40 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₂)))
  have hτ := S.valuePos_2
  have he := S.valuePos
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hPosOfNeZeroIdentity_4 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hCastPosIdentity : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hunit : dist (J₂.Y W ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J.Y V ⊞₂ entropyFiltration w.A.toGaussianGeometry D) ≤ 50 * S.e := by
    refine ArtinLSeries.MatrixDimDimData.distLeMul_10 w J₂ J (submoduleInProof_35 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hD.1 (by simpa [ZMod.card] using hcard) hV hDV.symm (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hW ?_
    have hInrGt_2 := submoduleZModLePow (X := D) (V := lieLeNorm V) hD hIndepEqMono_10 (m := Q) (fun ω => by
      have h1 : ((V ω).val : ℝ) < Q := by exact_mod_cast ZMod.val_lt (V ω)
      simp only [lieLeNorm]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q : ℝ) / Q₂ ≤ S.τ / 4 := by
      rw [div_le_div_iff₀ hPosOfNeZeroIdentity_4 (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (hInrGt_2.trans hle)
    simp [lieLeNorm, W]
  have hCardEqBy : dist (J₂.Y W) (J₂.Y W') ≤ 20 * S.e + 20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    refine PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w J₂ J₂ hW hW' ?_ ?_
    · rw [div_le_iff₀ hQPos]; linarith
    · have hIndepEqMono_25 : Indep B (lieLeNorm X) := hIndepEqIndepIff_4.mono (fun _ _ h => h) (fun ω ω' h => by simp only [lieLeNorm, h])
      have hInrGt_2 := submoduleZModLePow (X := B) (V := lieLeNorm X) hB hIndepEqMono_25 (m := q) (fun ω => by
        have h1 : ((X ω).val : ℝ) < q := by exact_mod_cast ZMod.val_lt (X ω)
        simp only [lieLeNorm]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
      refine le_trans ?_ hInrGt_2
      unfold eventProbability
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro hNeInProof
      apply hω
      have hne' : (((mvPolynomialPolynomial_2 B (lieLeNorm X) ω).val : ℤ)) = ((B ω).val : ℤ) + ((X ω).val : ℤ) := hNeInProof
      have hMulIdentity_14 : W ω = W' ω := by
        show D ω + ((((mvPolynomialPolynomial_2 B (lieLeNorm X)) ω).val : ℤ) : ZMod Q₂) =
          (D ω + (((B ω).val : ℕ) : ZMod Q₂)) + (((X ω).val : ℤ) : ZMod Q₂)
        rw [hne']
        push_cast
        ring
      show (((W ω).val : ℤ)) = ((W' ω).val : ℤ)
      rw [hMulIdentity_14]
  have prodMulDistribHprod : dist (J₂.Y W ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y W' ⊞₂ entropyFiltration w.A.toGaussianGeometry D) ≤
      20 * S.e + 20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T :=
    by
      refine (distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact hCardEqBy
  have hd : dist (J.Y V ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y W' ⊞₂ entropyFiltration w.A.toGaussianGeometry D) ≤
      70 * S.e + 20 * binEntropyBound (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    have := dist_triangle (J.Y V ⊞₂ entropyFiltration w.A.toGaussianGeometry D) (J₂.Y W ⊞₂ entropyFiltration w.A.toGaussianGeometry D)
      (J₂.Y W' ⊞₂ entropyFiltration w.A.toGaussianGeometry D)
    rw [dist_comm] at hunit
    linarith
  have hXD : IsUniformLocal (pairVariables X D) := (indepIff).2 ⟨hX, hD,
    (hDi.mono (fun _ _ h => h) (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2)).symm⟩
  have hIndepIdentity_125 : Indep B (pairVariables D X) := (Indep.elimInProof hDi hIndepEqIndepIff_4).2
  have hIndepIdentity_40 : Indep B (pairVariables X D) := hIndepIdentity_125.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hU : IsUniformLocal fun ω => (B ω, X ω, D ω) := (indepIff).2 ⟨hB, hXD, hIndepIdentity_40⟩
  have hfaImpl : IsFixedByStabilizer (pairVariables B X) (J.Y V) := IsFixedByStabilizer.mono (J.fix V hV) hFV
  have hSubmoduleMatrixGtAdd : IsFixedByStabilizer (pairVariables B₂ X) (J₂.Y W') := IsFixedByStabilizer.mono (J₂.fix W' hW') (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [W', mvPolynomialPolynomial_2, lieLeNorm, h.1, h.2])
  have hDistGtToNNReal := ArtinLSeries.MatrixDimDimData.distLeSqrt_3 w.A hU (fun b : ZMod Q => (((b.val : ℕ)) : ZMod Q₂))
    (J.mean V hV) hfaImpl (J₂.mean W' hW') hSubmoduleMatrixGtAdd hd hip
  have independentInProof_2 : H B = Real.log Q := by rw [IsUniformLocal.H hB, ZMod.card]
  rw [independentInProof_2] at hDistGtToNNReal
  exact ⟨hIndepIffIdentity_40, hDistGtToNNReal.2.1⟩

end ArtinLSeries.InvAntiPowLeOfLeOneTheory.CoprimeOneLeftHneTheory
