import P.AbcPolynomialMethod.SubspaceTheoremHeights.ComputableConditionCondition
import P.AbcPolynomialMethod.SubspaceTheoremHeights.InfMatrixLeLog
import P.AbcPolynomialMethod.SubspaceTheoremHeights.HeightLogHeight
import P.AbcPolynomialMethod.SubspaceTheoremHeights.FinitePlaceMult
import P.AbcPolynomialMethod.SubspaceTheoremHeights.PowNonneg
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem logIdentity_85 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    infinitePlaceMult_4 L T infinitePlaceInProof_42 submoduleZMod_2 x = -Real.log (lhs L T infinitePlaceInProof_42 submoduleZMod_2 x) / (Module.finrank ℚ K : ℝ) := by
  rw [logEqInfinitePlace L T infinitePlaceInProof_42 submoduleZMod_2 hx hI hT]
  unfold infinitePlaceMult_4
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i)
      ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (infiniteNormPos w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v hvImpl
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (finiteNormPos v hx).ne' (FinitePlace.pos_iff.mpr (hT v hvImpl i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem affineHeightBound_7 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (naturalInProof_49 : ℕ → ℕ) (hMin : NumberFieldFinitePlaceCondition_6) (hMk : NumberFieldFinrankCondition_31 C₃) (dualNumber_36 : NumberFieldFinrankCondition_32 C₇)
    (hSP : NumberFieldFinrankCondition_41 naturalInProof_49) (argumentInProof_4 : NumberFieldFinrankCondition_142 G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : IsIntegralHouseCondition (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + listHeight L)))
    (logInProof_153 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + listHeight L)) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (hF : Frames L T infinitePlaceInProof_42 submoduleZMod_2) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (kappa38 G C₃ C₇ Cₛ naturalInProof_49 n R d t : ℝ) * listHeightLog L < affineHeight x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), ProjectiveVarietiesGeneralTypeCase L U ∧ x ∈ U) ∨
      infinitePlaceMult_4 L T infinitePlaceInProof_42 submoduleZMod_2 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
        (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, hBaseChangeIdentity_2, arithmeticAllDegreesForm, -, -, -, hHfv_12, hValuationIdentityIdentity_2⟩ := heightLogHeight_2
  by_cases hD0 : (∃ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (submoduleZMod_2 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, hvImpl, i, h0⟩
    · exact ⟨infinitePlaceInProof_42 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨submoduleZMod_2 v i, (hF.2 v hvImpl).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have hn0Impl : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (infinitePlaceInProof_42 w₀ ⟨0, hn0Impl⟩)
  have hDPos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, cardInProof_125, hL0Impl, -⟩ := hHfv_12 K n R L T
  obtain ⟨hrel0, finrankBound_20⟩ := arithmeticAllDegreesForm K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hDPos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0Impl
  have hCardLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = listHeightLog L := ⟨_, rfl⟩
  have hHe : H = 1 + listHeight L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have permInProof_12 : 1 ≤ H := by
    rw [hHe]
    linarith
  rw [← hH] at hA
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have hHLIdentity : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have hByIdentity_79 : IsIntegralHouseCondition L' h₁ := by
    intro r j
    rw [hHLIdentity, hh₁]
    exact hInt r j
  have hByIdentity_84 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hMulEqBy_28 : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hHe]; linarith) (Nat.cast_nonneg _)
  have hLogIdentity_82 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact logInProof_153 r
  have hMinpolyIdentity : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hLinearIndependentGt : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (hMinpolyIdentity _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames L' T infinitePlaceInProof_42 submoduleZMod_2 := ⟨fun w => hLinearIndependentGt _ (hF.1 w), fun v hvImpl => hLinearIndependentGt _ (hF.2 v hvImpl)⟩
  obtain ⟨μ, hμ, hValuePos_29, finsuppWeight_36, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (naturalInProof_49 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have etaleInProof_15 : c ≤ (naturalInProof_49 d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hHe]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at finsuppWeight_36
  rw [← hx', ← hc] at hμf
  have hMulNeZeroDistinct : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have hMapMulDistinct_2 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact hValuePos_29 j
  have hElim : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (infinitePlaceInProof_42 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hElim]
    exact mul_ne_zero (mul_ne_zero (hMinpolyIdentity _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (submoduleZMod_2 v i) ⬝ᵥ x' ≠ 0 := fun v hvImpl i => by
    rw [hElim]
    exact mul_ne_zero (mul_ne_zero (hMinpolyIdentity _) hμ) (hT v hvImpl i)
  have hLhs : ∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x' ≠ 0 := fun v hvImpl i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v hvImpl i)
  have hgx' : affineHeight x' = affineHeight x := by
    rw [hx']
    exact hHs K n x μ hμ
  have hLhsIdentity : lhs L T infinitePlaceInProof_42 submoduleZMod_2 x' = lhs L T infinitePlaceInProof_42 submoduleZMod_2 x := by
    rw [hx']
    exact hBaseChangeIdentity_2 K n R L T infinitePlaceInProof_42 submoduleZMod_2 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have submoduleSpanInProof_52 : x' ∈ weierstrassPIdentity (EvenAevalIdentityValuationData.infMatrix L' T infinitePlaceInProof_42 submoduleZMod_2) a := by
    rw [ha]
    exact xMemInfMatrix L' T infinitePlaceInProof_42 submoduleZMod_2 (fun r j => (hByIdentity_79 r j).1) hMapMulDistinct_2 hT'
  have hbnImpl : infinitePlaceExp (EvenAevalIdentityValuationData.infMatrix L' T infinitePlaceInProof_42 submoduleZMod_2) b x' = 1 := by
    rw [hb]
    exact infMatrixEqOne L' T infinitePlaceInProof_42 submoduleZMod_2 hn0Impl hI'
  have hLogLeAdd_2 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hLogEqBy_57 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affineHeight x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := expBound_18 w (fun j => (hByIdentity_79 r j).2) x'
      have h2 := finsuppWeight_36 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affineHeight x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, hCardIdentity_4⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have hByIdentity_35 : 0 ≤ S₀ := by
    rw [hCardIdentity_4]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affineHeight x + S₀ := by
    rw [hB, hCardIdentity_4]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) hCardLeR
    linarith
  have hbSImpl : ∀ w i, b w i ≤ affineHeight x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have hadmissible : -infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L' T infinitePlaceInProof_42 submoduleZMod_2) a b ≤ d * (R * affineHeight x + S₀) := by
    have h1 := infMatrixLeFinrank L' T infinitePlaceInProof_42 submoduleZMod_2 hF' (fun r j => (hByIdentity_79 r j).1) hMapMulDistinct_2 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affineHeight x + S₀) := by
          rw [hB, hCardIdentity_4]
          ring
  obtain ⟨xs, lam, hsmImpl⟩ := hMin n R K L' T infinitePlaceInProof_42 submoduleZMod_2 hF' a b
  obtain ⟨hlpImpl, hlm⟩ := hValuationIdentityIdentity_2 K n R L' T infinitePlaceInProof_42 submoduleZMod_2 hF' a b xs lam hsmImpl
  have hli : LinearIndependent K xs := hsmImpl.1
  have htop : maximalIdealMembership xs n = ⊤ := topIdentity_15 hli
  obtain ⟨mvPolynomialInProof, hk0Impl, hMvPolynomial_34⟩ : ∃ mvPolynomialInProof, x' ∈ maximalIdealMembership xs mvPolynomialInProof ∧ ∀ k < mvPolynomialInProof, x' ∉ maximalIdealMembership xs k := by
    classical
    have hex : ∃ k, x' ∈ maximalIdealMembership xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hOneLeMvPolynomial : 1 ≤ mvPolynomialInProof := by
    rcases Nat.eq_zero_or_pos mvPolynomialInProof with h0 | h0
    · rw [h0, botIdentity_13, Submodule.mem_bot] at hk0Impl
      exact absurd hk0Impl hMulNeZeroDistinct
    · exact h0
  have hMvPolynomialLeN : mvPolynomialInProof ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact hMvPolynomial_34 n hcon (by rw [htop]; exact Submodule.mem_top)
  have hLamLeOne_2 : lam ⟨mvPolynomialInProof - 1, by omega⟩ ≤ 1 := by
    have h1 := (hsmImpl.2 ⟨mvPolynomialInProof - 1, by omega⟩).2.2 x' submoduleSpanInProof_52 (hMvPolynomial_34 (mvPolynomialInProof - 1) (by omega))
    rwa [hbnImpl] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + naturalInProof_49 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have hMatrixNonneg : (kappa38 G C₃ C₇ Cₛ naturalInProof_49 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold kappa38
    push_cast
    ring
  obtain ⟨hMPos, hAddEqBy_4, hGLeM, hPowNonneg_8, hZM⟩ := powNonneg_3 (C₃ n R d) (C₇ n R d) (Cₛ n R d) (naturalInProof_49 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at hGLeM hPowNonneg_8 hZM
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have hRecInlEqCastNonneg : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have frameInProof_4 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have valuationSubringInProof_119 : (0 : ℝ) ≤ H := by linarith
  have modInProof : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (kappa38 G C₃ C₇ Cₛ naturalInProof_49 n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [hMatrixNonneg]; linarith) valuationSubringInProof_119
  have hsS : logDiscr_5 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : logDiscr_5 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have i3Impl : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHe]
      linarith
    rw [e]
    linarith
  have hLogDiscrEqBy : logDiscr_5 K h₁ + S₀ ≤ M * H := by
    have e : logDiscr_5 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have i1Impl : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + naturalInProof_49 d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) permInProof_12
      linarith
    have i2Impl : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + naturalInProof_49 d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right hAddEqBy_4 valuationSubringInProof_119
    have i3Impl : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHe]
      linarith
    have i4Impl : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + naturalInProof_49 d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + naturalInProof_49 d * H) := by
      ring
    rw [e, hCardIdentity_4]
    linarith
  have hFieldTermLeMul : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (logDiscr_5 K h₁ + S₀) ≤ affineHeight x := by
    rw [← hg]
    have i1Impl : g * (logDiscr_5 K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left hLogDiscrEqBy hg0
    have i2Impl := modInProof (g * M) hGLeM
    have i3Impl : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos hn0Impl 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos hn0Impl 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hCoeffNeMapZero : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have ht0Impl : (t : ℝ) + 1 ≠ 0 := by positivity
  have hAddDistinct_2 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have hPowNePowNeZero_3 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, mvPolynomialInProof ≤ k ∧
      Real.log (idealAbsNorm T) / d + affineHeight x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, hLogEqBy_27, hMatrixBound⟩ := hE
    have hk1Impl : 1 ≤ k := le_trans hOneLeMvPolynomial hLogEqBy_27
    have hω := argumentInProof_4 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ hByIdentity_79 hByIdentity_84 T infinitePlaceInProof_42 submoduleZMod_2 hF' a b xs lam hsmImpl (affineHeight x) S₀ hByIdentity_35 hbSImpl hadmissible k hk hk1Impl hMatrixBound
      hFieldTermLeMul
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affineHeight x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affineHeight (dimInProof_4 (castLEInProof xs k hk.le)) ≤
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω hRecInlEqCastNonneg
    have e3Impl : (C₇ n R d : ℝ) * logDiscr_5 K h₁ < affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have i1Impl : (C₇ n R d : ℝ) * logDiscr_5 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have i2Impl := mul_le_mul_of_nonneg_right i1Impl
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have i4Impl := modInProof _ hPowNonneg_8
      linarith
    rw [hs₁] at hMatrixBound
    have hN1 : 0 ≤ Real.log (idealAbsNorm T) / d := div_nonneg cardInProof_125 (by linarith)
    have dualNumber_35 := dualNumber_36 n R d K hd L' h₁ hByIdentity_79 hByIdentity_84 T infinitePlaceInProof_42 submoduleZMod_2 hF' a b xs lam hsmImpl k hk hk1Impl
      (by linarith)
    refine ⟨maximalIdealMembership xs k, castLEMembershipCastLEInjective L hli hk hk1Impl ?_, ?_⟩
    · have e := submoduleIdentity_42 L hMinpolyIdentity (dimInProof_4 (castLEInProof xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact dualNumber_35
    · have h1 : x' ∈ maximalIdealMembership xs k := submoduleSpanMonoLe xs hLogEqBy_27 hk0Impl
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (idealAbsNorm T) / d := ⟨_, rfl⟩
    have hd0Impl : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hq0Impl : 0 ≤ q := by
      rw [hq']
      exact div_nonneg finrankBound_20 hq.le
    have realInProof_32 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg cardInProof_125 (by linarith)
    have hEImpl : ∀ k (hk : k < n), mvPolynomialInProof ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk hLogEqBy_27
      have := hE k hk hLogEqBy_27
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := logLeMul_4 lam hlpImpl hlm hOneLeMvPolynomial hMvPolynomialLeN (fun _ => hLamLeOne_2)
      (add_nonneg realInProof_32 hq0Impl) hEImpl
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affineHeight x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have hkeyImpl : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have hDegreeEqAdd : (d : ℝ) * ν = Real.log (idealAbsNorm T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have hdSImpl : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (idealAbsNorm T) + d * (ε' / 2) := by
      have i1Impl := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have i2Impl := mul_le_mul_of_nonneg_left hkeyImpl (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [hDegreeEqAdd] at e
      linarith
    have hmkImpl := hMk n R d K hd L' h₁ hByIdentity_79 hByIdentity_84 T infinitePlaceInProof_42 submoduleZMod_2 hF' a b xs lam hsmImpl
    rw [Real.log_prod (fun j _ => (hlpImpl j).ne')] at hmkImpl
    have hmk' := (abs_le.mp hmkImpl).1
    have hV := infMatrixLeLog_2 L L' m hHLIdentity (fun r j => (hByIdentity_79 r j).1) T infinitePlaceInProof_42 submoduleZMod_2 hMulNeZeroDistinct hMapMulDistinct_2 hm
      hLogIdentity_82 hLhs hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infiniteNormPos w hMulNeZeroDistinct) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') ≤ d * affineHeight x + c := by
      have h1 : Real.log (relativeLogHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') := by
        unfold relativeLogHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infiniteNormPos w hMulNeZeroDistinct) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight x') = d * affineHeight x := by
        have e : affineHeight x' = Real.log (relativeLogHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have hnW := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have j1Impl : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have i1Impl := mul_le_mul_of_nonneg_left hsS h3
      have i2Impl : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have j2Impl : (n : ℝ) * c ≤ d * ((n : ℝ) * naturalInProof_49 d * H) := by
      have i1Impl := mul_le_mul_of_nonneg_left etaleInProof_15 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have i2Impl : (n : ℝ) * naturalInProof_49 d * H ≤ d * ((n : ℝ) * naturalInProof_49 d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hPowerSeriesGt : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have i1Impl := mul_le_mul_of_nonneg_left hMulEqBy_28 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, hZImpl⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (naturalInProof_49 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have hZ1 : 2 * ((t : ℝ) + 1) * Z * H ≤ affineHeight x := by
      have := modInProof _ hZM
      rw [hZImpl]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have hPowEqLeTrans_7 := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have hPowEqLeSelfPow : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * naturalInProof_49 d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [hZImpl]
      linarith
    have hmainImpl : -Real.log (lhs L T infinitePlaceInProof_42 submoduleZMod_2 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x) + (n.choose 2 : ℝ) * Real.log (idealAbsNorm T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x) = n * (d * affineHeight x) + d * ε' := by
        rw [hε']
        ring
      rw [← hLhsIdentity, e]
      linarith
    rw [logIdentity_85 L T infinitePlaceInProof_42 submoduleZMod_2 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / d) * d = (n.choose 2 : ℝ) * Real.log (idealAbsNorm
        T) := by
      rw [mul_assoc, div_mul_cancel₀ _ hd0Impl]
    rw [add_mul, e]
    linarith

theorem submoduleZModArithmeticRoth : ComputableConditionArithmeticRoth := by
  intro G C₃ C₇ Cₛ naturalInProof_49 hMin hMk dualNumber_36 nhdsInProof valuationCondition_92 hSc hSP argumentInProof_4 n R d t hn K _ _ hd L x hx hno hA T infinitePlaceInProof_42 submoduleZMod_2
    hF
  obtain ⟨-, -, -, -, -, monicInProof_34, hHfv_12, -⟩ := heightLogHeight_2
  obtain ⟨-, -, hL0Impl, -⟩ := hHfv_12 K n R L T
  obtain ⟨m, hm, hInt, logInProof_153⟩ := hSc n R d K hd L
  have hB : ((arithmeticRoth_21 n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold arithmeticRoth_21
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases affineHeightBound_7 G C₃ C₇ Cₛ naturalInProof_49 hMin hMk dualNumber_36 hSP argumentInProof_4 hn hd L m hm hInt logInProof_153 T infinitePlaceInProof_42
    submoduleZMod_2 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := monicInProof_34 K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + listHeight L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := valuationCondition_92 n K U hU.2.1
    have hHUIdentity := nhdsInProof n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : listHeight L + n ≤ ((n : ℝ) + 1) * (1 + listHeight L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end ExplicitBounds.SubspaceTheorem
