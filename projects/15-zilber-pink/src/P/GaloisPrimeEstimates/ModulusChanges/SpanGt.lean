module
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2
import P.ResidueConePoints.PrimewiseSpans.InlIdentity
import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
import P.LogMeasureWeights.ConePointApproximation.SpanRangeEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ApproxNamesTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem expLeLam (sc : UltrafilterTendstoAtTopRepData) {X : ℝ} (hClosedBallMembership : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hIndepGt
  have hΛ := sc.hPowBound
  rw [div_pow] at hΛ
  refine le_trans ?_ hΛ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hPowEqPowLeOne_2 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le he1
  have hGammaEqGammaPosOfPos : (1728 * 216 : ℝ) ≤ sc.G ^ 14 :=
    calc (1728 * 216 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
  have h1 : X * sc.e ^ 17 ≤ 1728 * sc.G ^ 6 := (mul_le_of_le_one_right hClosedBallMembership hPowEqPowLeOne_2).trans hX
  have hMap_14 : 0 ≤ sc.G ^ 6 := by positivity
  have h2 : X * sc.e ^ 17 * 216 ≤ sc.G ^ 6 * sc.G ^ 14 := by nlinarith
  have hExpIdentity_2 : 0 ≤ sc.e ^ 3 / 216 := by positivity
  calc X * sc.e ^ 20 = (X * sc.e ^ 17 * 216) * (sc.e ^ 3 / 216) := by ring
    _ ≤ (sc.G ^ 6 * sc.G ^ 14) * (sc.e ^ 3 / 216) := mul_le_mul_of_nonneg_right h2 hExpIdentity_2
    _ = sc.G ^ 20 * (sc.e / 6) ^ 3 := by ring

set_option maxHeartbeats 800000 in
theorem spanGt_5 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {ν : Type} [Fintype ν] [DecidableEq ν] {ι₁ ι₂ : Type}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) {N : ℕ} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (hMem_47 : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, MeasurableCondition sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.NeZeroSubmoduleZModDigitsData sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.subalgebraInProof sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, MixedSampleSpace → expIdentity w.D (q₁ i)) (dependsOnInProof_15 : ∀ i ∈ s₁, IsUniformLocal (Z₁ i))
    (Z₂ : ∀ j, MixedSampleSpace → expIdentity w.D (q₂ j)) (hZNotMemLattice : ∀ j ∈ s₂, IsUniformLocal (Z₂ j)) (V : ν → MixedSampleSpace → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.submoduleInProof_5 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.submoduleInProof_5 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (heImpl : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.algebraMapInProof * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.SubmoduleZModCondition sc a V ((boxSum s₁ fun i => (J₁ i).Y (Z₁ i)) ⊞₂ boxSum s₂ fun j => (J₂ j).Y (Z₂ j)) := by
  rename_i hdec _ _
  clear hdec
  classical
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  have hLogBound : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hScInProof_2 : (0 : ℝ) < G₀ := by linarith
  have hs₁ : s₁.card ≤ N := le_trans (Nat.le_add_right _ _) hs
  have hs₂ : s₂.card ≤ N := le_trans (Nat.le_add_left _ _) hs
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : ℝ, K = w.algebraMapInProof * (N : ℝ) ^ 2 * sc.T * G₀ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hLogIdentity_4]; positivity
  have cardInProof_125 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le hLogBound (by linarith)
  have extInProof_15 : (N : ℝ) * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 * sc.T :=
      calc (N : ℝ) = N * 1 := (mul_one _).symm
        _ ≤ N * (N * sc.T) := mul_le_mul_of_nonneg_left cardInProof_125 hNpos.le
        _ = N ^ 2 * sc.T := by ring
    have h2 : (N : ℝ) ^ 2 * sc.T ≤ w.algebraMapInProof * (N ^ 2 * sc.T) := le_mul_of_one_le_left (by positivity) hc1
    calc (N : ℝ) * G₀ ≤ (N ^ 2 * sc.T) * G₀ := mul_le_mul_of_nonneg_right h1 hScInProof_2.le
      _ ≤ (w.algebraMapInProof * (N ^ 2 * sc.T)) * G₀ := mul_le_mul_of_nonneg_right h2 hScInProof_2.le
      _ = K := by rw [hLogIdentity_4]; ring
  have hbig : 100 * K ≤ sc.G := by
    obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : ℝ, Y = w.algebraMapInProof * ((N : ℝ) + 2) ^ 2 * sc.T := ⟨_, rfl⟩
    have hHahnSeriesIdentity : 1 ≤ Y := by
      rw [hAlgebraMapEqAeval]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h1) (by linarith)
    have hToCIdentity : K ≤ Y * G₀ := by
      rw [hLogIdentity_4, hAlgebraMapEqAeval]
      have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : w.algebraMapInProof * (N : ℝ) ^ 2 * sc.T ≤ w.algebraMapInProof * ((N : ℝ) + 2) ^ 2 * sc.T := by gcongr
      exact mul_le_mul_of_nonneg_right h2 hScInProof_2.le
    have e2 : (50 * w.algebraMapInProof * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ = 2500 * Y ^ 2 * G₀ := by rw [hAlgebraMapEqAeval]; ring
    rw [e2] at hG
    have ecInProof_3 : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hHahnSeriesIdentity
    have h3 := mul_le_mul_of_nonneg_right ecInProof_3 hScInProof_2.le
    have h4 : 0 ≤ Y * G₀ := by positivity
    linarith
  have hMapRingHomIdentity : 50 * w.algebraMapInProof * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    have e : 50 * w.algebraMapInProof * (N : ℝ) ^ 2 * sc.T * G₀ = 50 * K := by rw [hLogIdentity_4]; ring
    rw [e]; linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have hMulEqLeMulOfOneLeLeft_8 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le hLogBound
  have hOneBound_35 : e₀ ≤ 1 := by linarith
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have frameInProof_2 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [hSdef]
    linarith
  have hS1 : 3 ≤ S := by
    have h := mul_le_mul hLogBound (by linarith : (3 : ℝ) ≤ G₀ + 2) (by norm_num) hNpos.le
    rw [hSdef]; linarith
  have hPowEqLeRfl : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by positivity
  have hL0Impl : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hGLeLamIdentity : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log hNpos hN'
        _ = sc.T := Real.log_exp _
    have h6Impl : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hPowEqLeRfl
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) hNpos).ne' (div_pos hScInProof_2 he₀).ne',
            Real.log_mul (by norm_num) hNpos.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨submoduleInProof_23, hLdef⟩ : ∃ submoduleInProof_23 : ℝ, submoduleInProof_23 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hLdef] at hL0Impl hL
  obtain ⟨matrixInProof_38, hMatrixAlgebraMap⟩ : ∃ matrixInProof_38 : ℝ, matrixInProof_38 = N * G₀ + w.algebraMapInProof * N * S * submoduleInProof_23 := ⟨_, rfl⟩
  have hSLImpl : S * submoduleInProof_23 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul frameInProof_2 hL hL0Impl (by positivity)
  have hAlgebraMapEqMulNonneg : 0 ≤ w.algebraMapInProof * N * (S * submoduleInProof_23) := mul_nonneg (by positivity) (mul_nonneg hS0 hL0Impl)
  have hMatrixIdentity_11 : 0 ≤ matrixInProof_38 := by
    rw [hMatrixAlgebraMap]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have e : w.algebraMapInProof * N * S * submoduleInProof_23 = w.algebraMapInProof * N * (S * submoduleInProof_23) := by ring
    linarith
  have hMatrixEqBy_25 : matrixInProof_38 ≤ 10 * K := by
    have h1 : w.algebraMapInProof * (N : ℝ) * (S * submoduleInProof_23) ≤ w.algebraMapInProof * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left hSLImpl (by positivity)
    have h5 : w.algebraMapInProof * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * K := by rw [hLogIdentity_4]; ring
    have h6Impl : w.algebraMapInProof * N * S * submoduleInProof_23 = w.algebraMapInProof * N * (S * submoduleInProof_23) := by ring
    rw [hMatrixAlgebraMap, h6Impl]
    linarith
  have hMatrixIdentity_2 : 0 ≤ sc.G := by linarith
  have hMatrixIdentity_105 : matrixInProof_38 ≤ sc.G := by linarith
  have hSLeSubmoduleCompletion : S ≤ sc.G := by linarith
  have hMulBound_25 : (N : ℝ) ≤ sc.G := by
    have h := le_mul_of_one_le_right hNpos.le hG₀
    linarith
  have hcKImpl : w.algebraMapInProof ≤ K := by
    have h1 : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLogBound) (by linarith)) hG₀
    have e : K = w.algebraMapInProof * (N ^ 2 * sc.T * G₀) := by rw [hLogIdentity_4]; ring
    rw [e]; exact le_mul_of_one_le_right hc0 h1
  have hDLeCard : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have cardInProof_133 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    rw [← hLdef, ← hMatrixAlgebraMap]
    refine expLeLam sc (by positivity) ?_
    have hPowBound_4 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) hMulBound_25 3
    have hPowEqMulLeMul_2 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul hSLeSubmoduleCompletion hPowBound_4 (by positivity) hMatrixIdentity_2
    have hMatrixEqMulLeMul : S * N ^ 3 * matrixInProof_38 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul hPowEqMulLeMul_2 hMatrixIdentity_105 hMatrixIdentity_11 (by positivity)
    have hX : (Fintype.card w.D : ℝ) * (S * N ^ 3 * matrixInProof_38) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul hDLeCard hMatrixEqMulLeMul (by positivity) hMatrixIdentity_2
    have hMap_14 : 0 ≤ sc.G ^ 6 := by positivity
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * matrixInProof_38) = 8 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * matrixInProof_38)) := by
      ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) = sc.G ^ 6 := by ring
    rw [e1]; rw [e2] at hX
    linarith
  obtain ⟨hOneLeMulOfOneLeOfOneLe_9, hOneLeMulOfOneLeOfOneLe_8⟩ := w.spanGtDist s₁ hs₁ hN (fun i => (J₁ i).Y (Z₁ i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J₁ i).topInProof_2 _ (dependsOnInProof_15 i hi)).eNNRealLeBall) (fun i hi => (J₁ i).approx _ (dependsOnInProof_15 i hi)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ hOneBound_35 (by positivity) hSdef cardInProof_133
  obtain ⟨hOneLeMulOfOneLeOfOneLe_7, hOneLeMulOfOneLeOfOneLe_10⟩ := w.spanGtDist s₂ hs₂ hN (fun j => (J₂ j).Y (Z₂ j)) (fun _ => 1) sc.ω hω
    (fun j hj => ((J₂ j).topInProof_2 _ (hZNotMemLattice j hj)).eNNRealLeBall) (fun j hj => (J₂ j).approx _ (hZNotMemLattice j hj)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ hOneBound_35 (by positivity) hSdef cardInProof_133
  simp only [one_smul] at hOneLeMulOfOneLeOfOneLe_9 hOneLeMulOfOneLeOfOneLe_8 hOneLeMulOfOneLeOfOneLe_7 hOneLeMulOfOneLeOfOneLe_10
  rw [← hLdef, ← hMatrixAlgebraMap] at hOneLeMulOfOneLeOfOneLe_9 hOneLeMulOfOneLeOfOneLe_7
  have hm₁ := w.spanEqZero_5 s₁ _ fun i hi => ((J₁ i).topInProof_2 _ (dependsOnInProof_15 i hi)).eNNRealLeBall
  have hm₂ := w.spanEqZero_5 s₂ _ fun j hj => ((J₂ j).topInProof_2 _ (hZNotMemLattice j hj)).eNNRealLeBall
  set x₁ := boxSum s₁ fun i => (J₁ i).Y (Z₁ i) with hx₁
  set x₂ := boxSum s₂ fun j => (J₂ j).Y (Z₂ j) with hx₂
  have memComplSingletonIff : 20 * (N : ℝ) * e₀ ≤ 1 := by linarith
  have hMulIdentity_191 : 0 < 20 * (N : ℝ) * e₀ := by positivity
  obtain ⟨S2Impl, hPtsBivariate⟩ : ∃ S2Impl : ℝ, S2Impl = 2 * (2 * S + 2) := ⟨_, rfl⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_9 : (1 : ℝ) ≤ N * G₀ := one_le_mul_of_one_le_of_one_le hLogBound hG₀
  have hMulIdentity_150 : S2Impl ≤ 16 * (N * G₀) := by rw [hPtsBivariate]; linarith
  have hOneLeMulOfOneLeOfOneLe_2 : 0 < S2Impl := by rw [hPtsBivariate]; linarith
  obtain ⟨hLogInProof_10, hLogInProof_11⟩ : ∃ hLogInProof_10 : ℝ, hLogInProof_10 = Real.log (2 * S2Impl / (20 * N * e₀)) := ⟨_, rfl⟩
  have hByIdentity_231 : 0 ≤ hLogInProof_10 := by
    rw [hLogInProof_11]
    exact Real.log_nonneg (by rw [le_div_iff₀ hMulIdentity_191]; linarith)
  have hMulEqBy_58 : hLogInProof_10 ≤ 2 * sc.T := by
    have hargImpl : 2 * S2Impl / (20 * N * e₀) ≤ 2 * (G₀ / e₀) := by
      rw [div_le_iff₀ hMulIdentity_191]
      have e : 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) := by field_simp; ring
      rw [e]; linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl : Real.log (2 * S2Impl / (20 * N * e₀)) ≤ Real.log (2 * (G₀ / e₀)) :=
      Real.log_le_log (by positivity) hargImpl
    rw [Real.log_mul (by norm_num) (div_pos hScInProof_2 he₀).ne'] at hl
    rw [hLogInProof_11]; linarith
  obtain ⟨B2Impl, hMatrixAlgebraMap_2⟩ : ∃ B2Impl : ℝ, B2Impl = 2 * matrixInProof_38 + w.algebraMapInProof * 2 * S2Impl * hLogInProof_10 := ⟨_, rfl⟩
  have hLeTransIdentity_73 : w.algebraMapInProof * N * sc.T * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hNpos.le hLogBound
    rw [hLogIdentity_4]
    have h2 : w.algebraMapInProof * N * sc.T * G₀ = (N : ℝ) * (w.algebraMapInProof * sc.T * G₀) := by ring
    have h3 : w.algebraMapInProof * (N : ℝ) ^ 2 * sc.T * G₀ = (N : ℝ) ^ 2 * (w.algebraMapInProof * sc.T * G₀) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hOneLeMulOfOneLeOfOneLe : 0 ≤ B2Impl := by rw [hMatrixAlgebraMap_2]; positivity
  have hByIdentity_211 : B2Impl ≤ sc.G := by
    have h1 : w.algebraMapInProof * 2 * S2Impl * hLogInProof_10 ≤ w.algebraMapInProof * 2 * (16 * (N * G₀)) * (2 * sc.T) := by
      have hc2Impl : 0 ≤ w.algebraMapInProof * 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hMulIdentity_150 hc2Impl) hMulEqBy_58 hByIdentity_231 (by positivity)
    have e : w.algebraMapInProof * 2 * (16 * (N * G₀)) * (2 * sc.T) = 64 * (w.algebraMapInProof * N * sc.T * G₀) := by ring
    rw [hMatrixAlgebraMap_2]; linarith
  have hMulIdentity_165 : 2 * S2Impl ≤ sc.G := by linarith
  have cardInProof_135 : (Fintype.card w.D : ℝ) * (8 * S2Impl * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * matrixInProof_38 +
      w.algebraMapInProof * ((2 : ℕ) : ℝ) * S2Impl * Real.log (2 * S2Impl / (20 * N * e₀)))) / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    push_cast
    rw [← hLogInProof_11, ← hMatrixAlgebraMap_2]
    refine expLeLam sc (by positivity) ?_
    have hSB : S2Impl * B2Impl ≤ sc.G * sc.G := mul_le_mul (by linarith) hByIdentity_211 hOneLeMulOfOneLeOfOneLe hMatrixIdentity_2
    have hX : (Fintype.card w.D : ℝ) * (S2Impl * B2Impl) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul hDLeCard hSB (by positivity) hMatrixIdentity_2
    have hG3 : sc.G * (sc.G * sc.G) ≤ sc.G ^ 6 := by
      have h1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
      have e : sc.G ^ 6 = sc.G ^ 3 * sc.G ^ 3 := by ring
      rw [e, show sc.G * (sc.G * sc.G) = sc.G ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    have e1 : (Fintype.card w.D : ℝ) * (8 * S2Impl * 2 ^ 3 * B2Impl) = 64 * ((Fintype.card w.D : ℝ) * (S2Impl * B2Impl)) := by ring
    rw [e1]
    have hMap_14 : 0 ≤ sc.G ^ 6 := by positivity
    linarith
  have hPadicAlgCl_4 : S2Impl = ((2 : ℕ) : ℝ) * (2 * S + 2) := by rw [hPtsBivariate]; norm_num
  obtain ⟨hLamMembership, hOrderOfEqP⟩ := w.spanGtDist (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] (fun _ => 1) sc.ω hω (R₀ := 2 * S) (B₀ := matrixInProof_38) (e₀ := 20 * N * e₀) (e₁ := sc.e / 6)
    (fun k _ => by fin_cases k; exacts [hm₁, hm₂]) (fun k _ => by fin_cases k; exacts [hOneLeMulOfOneLeOfOneLe_9, hOneLeMulOfOneLeOfOneLe_7])
    (fun _ _ => le_rfl) (by linarith) hMatrixIdentity_11 hMulIdentity_191 memComplSingletonIff (by positivity) hPadicAlgCl_4 cardInProof_135
  simp only [one_smul] at hLamMembership hOrderOfEqP
  have prodMulDistribHprod : (boxSum Finset.univ fun k : Fin 2 => ![x₁, x₂] k) = x₁ ⊞₂ x₂ := by
    rw [LevelLift.spanIdentity_6]; rfl
  rw [prodMulDistribHprod] at hLamMembership
  refine ⟨?_, PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hLamMembership hMulIdentity_165 (by push_cast; rw [← hLogInProof_11]; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.spanEqZero_5 (Finset.univ : Finset (Fin 2)) ![x₁, x₂]
      (fun k _ => by fin_cases k; exacts [hm₁, hm₂])
    rwa [prodMulDistribHprod] at h
  have hOneLeMulOfOneLeOfOneLe_4 := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) s₁ (fun _ => ε₀)
    (fun i P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule (e₁ i).2) (Z₁ i o)) →
      dist (w.polynomialIdentity P ((J₁ i).Y (Z₁ i))) (w.derivationInProof.coneImpl P sc.n (a (e₁ i)) E) ≤ e₀)
    fun i hi => (J₁ i).names (Z₁ i) (dependsOnInProof_15 i hi)
  have hOneLeMulOfOneLeOfOneLe_3 := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) s₂ (fun _ => ε₀)
    (fun j P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule (e₂ j).2) (Z₂ j o)) →
      dist (w.polynomialIdentity P ((J₂ j).Y (Z₂ j))) (w.derivationInProof.coneImpl P sc.n (a (e₂ j)) E) ≤ e₀)
    fun j hj => (J₂ j).names (Z₂ j) (hZNotMemLattice j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at hOneLeMulOfOneLeOfOneLe_4 hOneLeMulOfOneLeOfOneLe_3
  have hc₁ : (s₁.card : ℝ) * ε₀ + (s₂.card : ℝ) * ε₀ ≤ N * ε₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε₀
  have hSmoothHypersurfacesEqIdx : ((s₁.card : ℝ) * ε₀ + s₂.card * ε₀) + ((sc.e / 6 + sc.e / 6) + sc.e / 6) ≤ 1 / 10 := by
    linarith only [hc₁, hε]
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hOneLeMulOfOneLeOfOneLe_4 hOneLeMulOfOneLeOfOneLe_3)
    (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hOneLeMulOfOneLeOfOneLe_8 hOneLeMulOfOneLeOfOneLe_10) hOrderOfEqP)) hSmoothHypersurfacesEqIdx ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  have hHyx : ∀ i, IsUniformLocal (E i) := fun i => ZeroFreeHalfPlane.evalAddMonoidHomZMod hE.1 i
  have hByIdentity_198 : ∀ i ∈ s₁, eventProbability (fun o => E (e₁ i) o ≠ w.fractionRingAlgebraMap P sc.n (lieLeNorm (w.linearIndependentMemSubmodule (e₁ i).2) (Z₁ i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e₁ i).1 (e₁ i).2
    rw [hV₁ i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.fractionRingAlgebraMap P sc.n) (w.toExtOneSmulEq (e₁ i).2 (Z₁ i) o)
  have hByIdentity_220 : ∀ j ∈ s₂, eventProbability (fun o => E (e₂ j) o ≠ w.fractionRingAlgebraMap P sc.n (lieLeNorm (w.linearIndependentMemSubmodule (e₂ j).2) (Z₂ j o))) ≤ sc.τ := by
    intro j hj
    have h1 := hE.2 (e₂ j).1 (e₂ j).2
    rw [hV₂ j hj] at h1
    convert h1 using 4 with o
    exact congrArg (w.fractionRingAlgebraMap P sc.n) (w.toExtOneSmulEq (e₂ j).2 (Z₂ j) o)
  let a₁ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ i ∈ s₁, e₁ i = α then a α else 0
  let a₂ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ j ∈ s₂, e₂ j = α then a α else 0
  have ha₁ : ∀ α, MeasurableCondition sc.n (a₁ α) := fun α => by
    by_cases h : ∃ i ∈ s₁, e₁ i = α
    · rw [show a₁ α = a α from if_pos h]; exact ha α
    · rw [show a₁ α = 0 from if_neg h]; exact ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.measurableCondition_3 sc.n
  have ha₂ : ∀ α, MeasurableCondition sc.n (a₂ α) := fun α => by
    by_cases h : ∃ j ∈ s₂, e₂ j = α
    · rw [show a₂ α = a α from if_pos h]; exact ha α
    · rw [show a₂ α = 0 from if_neg h]; exact ZeroFreeHalfPlane.Cone.MeasurableConstEqvTheory.measurableCondition_3 sc.n
  have hsplit : a = a₁ + a₂ := by
    funext α
    rw [Pi.add_apply]
    by_cases h1 : ∃ i ∈ s₁, e₁ i = α
    · have h2 : ¬ ∃ j ∈ s₂, e₂ j = α := by
        rintro ⟨j, hj, hj'⟩
        obtain ⟨i, hi, hi'⟩ := h1
        exact hMem_47 i hi j hj (hi'.trans hj'.symm)
      rw [show a₁ α = a α from if_pos h1, show a₂ α = 0 from if_neg h2, add_zero]
    · rw [show a₁ α = 0 from if_neg h1, zero_add]
      by_cases h2 : ∃ j ∈ s₂, e₂ j = α
      · rw [show a₂ α = a α from if_pos h2]
      · rw [show a₂ α = 0 from if_neg h2]
        exact ha0 α (fun i hi h => h1 ⟨i, hi, h⟩) (fun j hj h => h2 ⟨j, hj, h⟩)
  have hSpanIdentity_6 : (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) =
      (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a₁ i) (E i)) ⊞₂
        boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h := ZeroFreeHalfPlane.PairMemDomUpperData.addIdentity_18 w.derivationInProof P h7 ha₁ ha₂ hE.1
      rw [hsplit]; exact h
    · have hz : ∀ b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0,
          (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (b i) (E i)) = 0 := fun b =>
        LevelLift.spanEqZero_4 fun i _ => by simp [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, h7]
      rw [hz, hz, hz, boxEqTop]
  have hT₁ : (boxSum s₁ fun i => w.derivationInProof.coneImpl P sc.n (a (e₁ i)) (E (e₁ i))) =
      boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a₁ i) (E i) :=
    (LevelLift.spanIdentity fun i hi => by rw [show a₁ (e₁ i) = a (e₁ i) from if_pos ⟨i, hi, rfl⟩]).trans
      (w.spanIdentity_20 P sc.n a₁ ha₁ E hE.1 s₁ e₁ he₁ fun α hα =>
        if_neg (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  have hT₂ : (boxSum s₂ fun j => w.derivationInProof.coneImpl P sc.n (a (e₂ j)) (E (e₂ j))) =
      boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a₂ i) (E i) :=
    (LevelLift.spanIdentity fun j hj => by rw [show a₂ (e₂ j) = a (e₂ j) from if_pos ⟨j, hj, rfl⟩]).trans
      (w.spanIdentity_20 P sc.n a₂ ha₂ E hE.1 s₂ e₂ he₂ fun α hα =>
        if_neg (by rintro ⟨j, hj, h⟩; exact hα j hj h))
  set T₁ := boxSum s₁ fun i => w.derivationInProof.coneImpl P sc.n (a (e₁ i)) (E (e₁ i)) with hCast_4
  set T₂ := boxSum s₂ fun j => w.derivationInProof.coneImpl P sc.n (a (e₂ j)) (E (e₂ j)) with hCast_5
  have hfin : (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [hSpanIdentity_6, ← hT₁, ← hT₂]
  have hd₁ : dist (w.polynomialIdentity P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by
    calc dist (w.polynomialIdentity P x₁) T₁ ≤ dist (w.polynomialIdentity P x₁) (boxSum s₁ fun i => w.polynomialIdentity P ((J₁ i).Y (Z₁ i))) +
          dist (boxSum s₁ fun i => w.polynomialIdentity P ((J₁ i).Y (Z₁ i))) T₁ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ i ∈ s₁, dist (w.polynomialIdentity P ((J₁ i).Y (Z₁ i))) (w.derivationInProof.coneImpl P sc.n (a (e₁ i)) (E (e₁ i))) :=
        add_le_add hp₁ (distBound_7 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ i ∈ s₁, e₀ := by
        gcongr with i hi
        exact hn₁ i hi (E (e₁ i)) ⟨hHyx (e₁ i), hByIdentity_198 i hi⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hd₂ : dist (w.polynomialIdentity P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by
    calc dist (w.polynomialIdentity P x₂) T₂ ≤ dist (w.polynomialIdentity P x₂) (boxSum s₂ fun j => w.polynomialIdentity P ((J₂ j).Y (Z₂ j))) +
          dist (boxSum s₂ fun j => w.polynomialIdentity P ((J₂ j).Y (Z₂ j))) T₂ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ j ∈ s₂, dist (w.polynomialIdentity P ((J₂ j).Y (Z₂ j))) (w.derivationInProof.coneImpl P sc.n (a (e₂ j)) (E (e₂ j))) :=
        add_le_add hp₂ (distBound_7 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ j ∈ s₂, e₀ := by
        gcongr with j hj
        exact hn₂ j hj (E (e₂ j)) ⟨hHyx (e₂ j), hByIdentity_220 j hj⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have pairInProof_27 : dist (w.polynomialIdentity P (x₁ ⊞₂ x₂)) (w.polynomialIdentity P x₁ ⊞₂ w.polynomialIdentity P x₂) ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6 := by
    have h := hp
    rw [prodMulDistribHprod, LevelLift.spanIdentity_6] at h
    push_cast at h
    exact h
  have hcard : (s₁.card : ℝ) * e₀ + s₂.card * e₀ ≤ N * e₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he₀.le
  have h3 := distBound (w.polynomialIdentity P x₁) (w.polynomialIdentity P x₂) T₁ T₂
  have h4 := dist_triangle (w.polynomialIdentity P (x₁ ⊞₂ x₂)) (w.polynomialIdentity P x₁ ⊞₂ w.polynomialIdentity P x₂) (T₁ ⊞₂ T₂)
  have h5 : dist (w.polynomialIdentity P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) ≤ sc.e := by
    linarith only [pairInProof_27, hd₁, hd₂, h3, h4, hcard, heImpl, hNe]
  calc _ = dist (w.polynomialIdentity P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) := congrArg (dist (w.polynomialIdentity P (x₁ ⊞₂ x₂))) hfin
    _ ≤ sc.e := h5

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ApproxNamesTheory
