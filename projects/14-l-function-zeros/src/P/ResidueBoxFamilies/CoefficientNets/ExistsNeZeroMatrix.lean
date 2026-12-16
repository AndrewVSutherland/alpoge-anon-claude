module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.CoefficientNets.DifferentialEqAevalAeval
public import P.ResidueBoxFamilies.CoefficientNets.ReduceDIteSim
public import P.ResidueBoxFamilies.CoefficientNets.DistLeMul
public import P.EntropyEstimates.ScaleWindowEstimates.Matrix
public import P.ResidueBoxFamilies.CoefficientNets.RangeBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.HrightRLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory

theorem actInProof_23 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ eigenvaluesInProof_2 : FamImpl w Γ} {y pointSubmodule_2 : FamImpl w Δ} {δ : ℝ} (h : Le act eigenvaluesInProof_2 pointSubmodule_2 δ) (h₁ : CondSuccCondition ξ eigenvaluesInProof_2 0) (h₂ : CondSuccCondition y pointSubmodule_2 0) :
    Le act ξ y δ := by
  have h₁' : CondSuccCondition eigenvaluesInProof_2 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : CondSuccCondition pointSubmodule_2 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := actInProof_2 (actInProof_3 h h₁') h₂'
  simpa using this

theorem existsNeZeroMatrix_12 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ) (C : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ∀ v : SpecAlgebraicClosureCarrier,
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (famInProof (w := w) m v (matrixInProof_47 𝓔 N)) (FamImpl.filterLocal (m : ℝ≥0)) (ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨3000, fun c hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap C hS 𝓔 _ qInProof _ _ N₁ _ hN₁ v => ?_⟩
  have hT := hE.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.leTransLe
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have realInProof_62 : (κ : ℝ) * (m + 1) ≤ Θ ^ 3 := by
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    have hm1 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith [hS.leTransLe]
    calc (κ : ℝ) * (m + 1) ≤ Θ * Θ ^ 2 := mul_le_mul hS.realInProof_6 hm1 (by positivity) hFrameIdentity_4
      _ = Θ ^ 3 := by ring
  have hPowBound_3 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc) hS.hPowBound_7
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast Θ 3000, ← Real.rpow_mul hFrameIdentity_4, ← Real.rpow_natCast Θ 3]
      norm_num
    rw [h3] at h2
    exact h2
  have hκ := realInProof_62.trans hPowBound_3
  have hPowIdentity_562 : (N₁ : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) hN₁
  have hNatAbs : N₁ ≤ N := by
    have : (N₁ : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) hPowIdentity_562
    exact_mod_cast this
  have hsum := RpowAddOneRpowIntCastTheory.rangeBound_51 hT inlInr (Nat.cast_nonneg N₁) hPowIdentity_562 hκ
  have hact : ∀ D : matrixInProof_2 κ m → ZMod N₁, Function.Bijective fun x : CoeffEvalCondition 𝓔 N => zMod_15 x D :=
    fun D => PiSplitAtSymmApplyToNatAddToNatNegTheory.submoduleGt_16 𝓔 D
  have isSymmInProof_32 : 0 ≤ (κ : ℝ) * (m + 1) * N₁ / N := by positivity
  have hτ := PiSplitAtSymmApplyToNatAddToNatNegTheory.univFilter_43 (𝓔 := 𝓔) (N := N) (N₁ := N₁)
  have hh : Real.log (Fintype.piFinset fun _ : matrixInProof_2 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have htermImpl : ∀ i : ℕ, Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁))
      (famInProof_11 (w := w) 1 fun a => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N a))
      (famInProof_11 1 (id : (matrixInProof_2 κ m → ZMod N₁) → matrixInProof_2 κ m → ZMod N₁))
      (2 * toFunToLex ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro i
    refine ⟨hact, fun A X modInProof => ?_⟩
    simp only [famInProof_13, one_smul]
    refine ArtinLSeries.CoefficientNets.NatCastCardFilterExpectEqSumDivTheory.distLeMul_37 hact (fun a => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N a)) id
      (PiSplitAtSymmApplyToNatAddToNatNegTheory.matrixInProof_386 𝓔 N)
      (fun e u x => x + artinLSeriesFilter_3 v i (fun α => ((e α).val : ℤ)) - artinLSeriesFilter_3 v i ((N : ℤ) • u))
      (fun e u x y hxy => by simpa using hxy) (fun a d => ?_) 0 _
      (fun a d => PiSplitAtSymmApplyToNatAddToNatNegTheory.matrixGt_46 hNatAbs a d) isSymmInProof_32 hτ hh A X modInProof
    simp only [PiSplitAtSymmApplyToNatAddToNatNegTheory.matrixIdentity_738, ArtinLSeries.CoefficientNets.ValRevRangeMonoTheory.subIdentity_96, ArtinLSeries.CoefficientNets.ValRevRangeMonoTheory.addIdentity_275, id]
  have hright : CondSuccCondition (FamImpl.filterLocal (w := w) (m : ℝ≥0) : FamImpl w (matrixInProof_2 κ m → ZMod N₁))
      (differentialEqAevalAeval (fun _ => famInProof_11 (w := w) 1 (id : (matrixInProof_2 κ m → ZMod N₁) → matrixInProof_2 κ m → ZMod N₁)) m) 0 := by
    intro X hX
    have h := subGeFam (w := w) (Nat.zero_le m) (0 : ℤ)
      (fun (_ : matrixInProof_2 κ m → ZMod N₁) (_ : Unit × Fin (0 + 1)) => (0 : ℤ)) X hX
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    convert h using 2
    simp [FamImpl.filterLocal, distDistBound, famInProof, spanRange_16]
  refine actInProof (actInProof_23 (actMemRange hact m
    (t := fun i => famInProof_11 (w := w) 1 fun a => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N a))
    (y := fun _ => famInProof_11 (w := w) 1 (id : (matrixInProof_2 κ m → ZMod N₁) → matrixInProof_2 κ m → ZMod N₁))
    (δ := fun _ => 2 * toFunToLex ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3))
    (fun i _ => htermImpl i)) (famInProof_16 m v _) hright) hsum

end ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.HrightRLeTheory

end
