module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ToExt
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PowBound4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace UnivEqEmptyIffPiCongrLeftTheory

def zModElim {ν : Type} [DecidableEq ν] (C : ν → Type) (Γ : Type) (i₀ : ν) :
    Γ × (∀ i, C i) ≃ C i₀ × (Γ × ∀ j : {i // i ≠ i₀}, C j.1) where
  toFun p := (p.2 i₀, p.1, fun j => p.2 j.1)
  invFun r := (r.2.1, fun i => if h : i = i₀ then cast (congrArg C h.symm) r.1 else r.2.2 ⟨i, h⟩)
  left_inv p := by
    obtain ⟨g, f⟩ := p
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨x, g, f⟩ := r
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
    simp [j.2]

theorem addBound_119 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h1 := RadialMetricAction.powEqMatrix x y
  have h2 := RadialMetricAction.matrixLeMul x y
  have h3 := RadialMetricAction.valueNonneg x
  have h4 := RadialMetricAction.valueNonneg y
  have h5 := RadialMetricAction.valueNonneg (x ⊞₂ y)
  have h6Impl : radius (x ⊞₂ y) ^ 2 ≤ (radius x + radius y) ^ 2 := by nlinarith [le_abs_self (conePairing x y)]
  exact (pow_le_pow_iff_left₀ h5 (by positivity) two_ne_zero).1 h6Impl

theorem toExtInProof_15 {h : Ext L} {ρ ρ' o o' : ℝ} {z : h.W.M.F} (hz : subringPadicAlgCl h ρ o z) (hρ : ρ ≤ ρ') (ho : o ≤ o') :
    subringPadicAlgCl h ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := hz
  exact ⟨z', hz'.mono hρ, hd.trans ho⟩

end UnivEqEmptyIffPiCongrLeftTheory

open UnivEqEmptyIffPiCongrLeftTheory

theorem submoduleMatrixLePow_2 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (elimInProof_4 : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) {Γ : Type} [Fintype Γ] (T' : MixedSampleSpace → Γ) (v : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) →
      IsUniformLocal (fun ω => (T' ω, fun i => elimInProof_4 i ω)) → IsFixedByStabilizer T' v →
      conePairing (E.S.polynomialIdentity (E.spanUniv b q elimInProof_4)) v ≤ radius v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := toExtLeMatrix_2 (L := L) (κ + 3) (k + κ)
  obtain ⟨matrixInProof_11, hR⟩ := existsLocalResolutionDataNeZero (L := L)
  obtain ⟨gam_2, hT⟩ := valuationPrimesBound (L := L) κ
  obtain ⟨cN, hN⟩ := PowLePowIffLeftInvNonnegTheory.powBoundInProof_168 (L := L)
  refine ⟨cS + matrixInProof_11 + gam_2 + cN + κ + 2, ?_⟩
  intro E hE ν _ _ m b q _ elimInProof_4 Γ _ T' v hν hb hU hvImpl
  have ok : ∀ c' : ℕ, c' ≤ cS + matrixInProof_11 + gam_2 + cN + κ + 2 → E.SubringLamCondition c' := fun c' h => LocalResolutionData.SubringLamCondition.mono h hE
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hZT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ hZ1 (by omega : κ ≤ cS + matrixInProof_11 + gam_2 + cN + κ + 2)) hE.2.1
  have hRedIffValuation : E.S.polynomialIdentity (0 : E.w.W.M.F) = 0 := by
    have h : E.S.polynomialIdentity ((0 : ℝ≥0) • (0 : E.w.W.M.F)) = (0 : ℝ≥0) • E.S.polynomialIdentity 0 :=
      ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue E.S _ _
    rw [RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3] at h
    exact h
  have key : ∀ n : ℕ, ∀ (μ : Type) [Fintype μ] [DecidableEq μ], Fintype.card μ = n →
      ∀ (b : μ → MeasurableBddAboveCarrier L) (q : μ → ℕ) [∀ i, NeZero (q i)] (elimInProof_4 : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)),
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) →
      IsUniformLocal (fun ω => (T' ω, fun i => elimInProof_4 i ω)) →
      radius (E.spanUniv b q elimInProof_4) ≤ Fintype.card μ * E.Z ^ 2 ∧
      (0 < Fintype.card μ → subringPadicAlgCl E.w.toExt (Fintype.card μ * Real.sqrt E.sc.T)
        (Fintype.card μ * (E.sc.T ^ 3)⁻¹) (E.spanUniv b q elimInProof_4)) ∧
      conePairing (E.S.polynomialIdentity (E.spanUniv b q elimInProof_4)) v ≤ Fintype.card μ * (radius v * (E.Z ^ (k + κ))⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro μ _ _ hμ b q _ elimInProof_4 _ _ _
      have hE0 : E.spanUniv b q elimInProof_4 = 0 := by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hμ)
        simp [LocalResolutionData.spanUniv, boxSum, h]
      refine ⟨?_, fun h => by omega, ?_⟩
      · rw [hE0, hμ]; simp
      · rw [hE0, hRedIffValuation, hμ]; simp
    | succ n ih =>
      intro μ _ _ hμ b q _ elimInProof_4 hcard hb hU
      obtain ⟨i₀⟩ : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
      have hcardImpl : Fintype.card {i : μ // i ≠ i₀} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
        rw [Fintype.card_option] at h
        omega
      have hUnivEqHcard : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.Z ^ κ := by
        refine le_trans ?_ hcard
        rw [hcardImpl, hμ]
        push_cast
        linarith
      have primeFactorsInProof_6 : ∀ i, lamInProof E.w E.sc E.matrixInProof_11 E.B m (b i) := fun i =>
        ⟨(hb i).1, (hb i).2.1, E.g, E.logBound, E.hMulLeB, (hb i).2.2.2.1⟩
      have hallImpl : IsUniformLocal (fun ω i => elimInProof_4 i ω) := ExportDependsOnTheory.submoduleHASubmodule (E := T') hU
      have hIndepEqAlgebraicIndependent : ∀ i, IsUniformLocal (elimInProof_4 i) := fun i => (iffCardSubmoduleIndep.1 hallImpl).1 i
      have hy : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (b i) (q i) (elimInProof_4 i)) := fun i =>
        E.ℛ.topInProof_2 (elimInProof_4 i) (primeFactorsInProof_6 i) (hb i).2.2.2.2 (hIndepEqAlgebraicIndependent i)
      have hf : ∀ i, IsFixedByStabilizer (elimInProof_4 i) (E.ℛ.fractionRingAlgebraMap (b i) (q i) (elimInProof_4 i)) := fun i =>
        E.ℛ.fix (elimInProof_4 i) (primeFactorsInProof_6 i) (hb i).2.2.2.2 (hIndepEqAlgebraicIndependent i)
      let e : Option {i : μ // i ≠ i₀} ≃ μ := Equiv.optionSubtypeNe i₀
      have hA : IsUniformLocal (fun o (j : Option {i : μ // i ≠ i₀}) => elimInProof_4 (e j) o) :=
        ExportDependsOnTheory.submoduleIndep hallImpl (Equiv.piCongrLeft' (fun i => expIdentity E.w.D (q i)) e.symm)
      have hC : IsUniformLocal (fun ω => (elimInProof_4 i₀ ω, (T' ω, fun j : {i : μ // i ≠ i₀} => elimInProof_4 j.1 ω))) :=
        ExportDependsOnTheory.submoduleIndep hU (zModElim (fun i => expIdentity E.w.D (q i)) Γ i₀)
      have hB : IsUniformLocal (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => elimInProof_4 j.1 ω)) :=
        ExportDependsOnTheory.submoduleHASubmodule hC
      obtain ⟨z, ratFunc_83⟩ : ∃ z, z = E.spanUniv (fun j : {i : μ // i ≠ i₀} => b j.1) (fun j => q j.1)
          (fun j => elimInProof_4 j.1) := ⟨_, rfl⟩
      have hsplit : E.spanUniv b q elimInProof_4 = E.ℛ.fractionRingAlgebraMap (b i₀) (q i₀) (elimInProof_4 i₀) ⊞₂ z := by
        rw [ratFunc_83]
        unfold LocalResolutionData.spanUniv
        rw [← QuantitativeNeZeroSubmoduleDepthData.spanIdentity_46 hallImpl (fun i => E.ℛ.fractionRingAlgebraMap (b i) (q i) (elimInProof_4 i)) hy hf e]
        rw [QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 (X := fun j o => elimInProof_4 (e j) o) hA ((fun i => E.ℛ.fractionRingAlgebraMap (b i) (q i) (elimInProof_4 i)) ∘ e)
          (fun j => hy (e j)) (fun j => hf (e j))]
        all_goals rfl
      obtain ⟨hIhIHcard, hIhIHcard_2, ihIImpl⟩ := ih {i : μ // i ≠ i₀} hcardImpl (fun j => b j.1) (fun j => q j.1)
        (fun j => elimInProof_4 j.1) hUnivEqHcard (fun j => hb j.1) hB
      rw [← ratFunc_83] at hIhIHcard hIhIHcard_2 ihIImpl
      have hz0Impl : Fintype.card {i : μ // i ≠ i₀} = 0 → z = 0 := fun h0 => by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0)
        rw [ratFunc_83]
        simp [LocalResolutionData.spanUniv, boxSum, h]
      have hR₀ := hR E (ok _ (by omega)) m (q i₀) (b i₀) (elimInProof_4 i₀) (hb i₀) (hIndepEqAlgebraicIndependent i₀)
      have hValuationPrimesDistinct := hT E (ok _ (by omega)) (ν := {i : μ // i ≠ i₀}) (μ := Empty) m (fun j => b j.1)
        (fun j => q j.1) (fun j => elimInProof_4 j.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
        hUnivEqHcard (by rw [Fintype.card_eq_zero]; simpa using pow_nonneg hZ0.le κ) (fun j => hb j.1)
        (fun j => hIndepEqAlgebraicIndependent j.1) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have submoduleMatrix_216 : E.valuationPrimes z := by
        rw [ratFunc_83]
        simpa [boxSum, LocalResolutionData.spanUniv, one_smul] using hValuationPrimesDistinct
      have integerInProof_16 : radius z ≤ E.Z ^ (κ + 3) := by
        calc radius z ≤ _ := hIhIHcard
          _ ≤ E.Z ^ κ * E.Z ^ 2 := mul_le_mul_of_nonneg_right hUnivEqHcard (by positivity)
          _ ≤ E.Z ^ (κ + 3) := by rw [← pow_add]; exact pow_le_pow_right₀ hZ1 (by omega)
      have hToExtEqBy_4 : subringPadicAlgCl E.w.toExt (E.Z ^ (κ + 3) * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z := by
        rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · have h1 := QuantitativeNeZeroSubmoduleDepthData.toExtInProof_12 (κ := 0) zero_le_one hR₀
          rw [RadialMetricAction.valueEqZero_3, ← hz0Impl h0] at h1
          exact toExtInProof_15 h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hZ1))
            (inv_anti₀ (pow_pos hT0Impl 2) (pow_le_pow_right₀ coefficientNormInProof (by norm_num)))
        · refine toExtInProof_15 (hIhIHcard_2 hpos) ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_trans hUnivEqHcard (pow_le_pow_right₀ hZ1 (by omega)))
              (Real.sqrt_nonneg _)
          · have hc : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.sc.T := le_trans hUnivEqHcard hZT
            have h3 : E.sc.T * (E.sc.T ^ 3)⁻¹ = (E.sc.T ^ 2)⁻¹ := by
              field_simp
            rw [← h3]
            exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (pow_nonneg hT0Impl.le 3))
      have hElimIdentity_28 : IsUniformLocal (fun ω (j : {i : μ // i ≠ i₀}) => elimInProof_4 j.1 ω) := ExportDependsOnTheory.submoduleHASubmodule hB
      have hfz : IsFixedByStabilizer (fun ω (j : {i : μ // i ≠ i₀}) => elimInProof_4 j.1 ω) z := by
        rw [ratFunc_83]
        exact QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hElimIdentity_28 (fun j => E.ℛ.fractionRingAlgebraMap (b j.1) (q j.1) (elimInProof_4 j.1)) (fun j => hy j.1)
          (fun j => hf j.1)
      have hFMemDep : IsFixedByStabilizer (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => elimInProof_4 j.1 ω)) z :=
        hfz.mono (fun ω ω' h => congrArg Prod.snd h)
      have hVolumeIdentity : IsFixedByStabilizer (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => elimInProof_4 j.1 ω)) v :=
        hvImpl.mono (fun ω ω' h => congrArg Prod.fst h)
      have hstepImpl := hS E (ok _ (by omega)) m (q i₀) (b i₀) (elimInProof_4 i₀)
        (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => elimInProof_4 j.1 ω)) z v (hb i₀) hC hFMemDep hVolumeIdentity submoduleMatrix_216.1.1 integerInProof_16 hToExtEqBy_4
      have hCardIdentity_68 : (Fintype.card μ : ℝ) = Fintype.card {i : μ // i ≠ i₀} + 1 := by
        rw [hμ, hcardImpl]; push_cast; ring
      rw [hsplit, hCardIdentity_68]
      refine ⟨?_, fun _ => ?_, ?_⟩
      · calc radius (E.ℛ.fractionRingAlgebraMap (b i₀) (q i₀) (elimInProof_4 i₀) ⊞₂ z)
            ≤ radius (E.ℛ.fractionRingAlgebraMap (b i₀) (q i₀) (elimInProof_4 i₀)) + radius z := addBound_119 _ _
          _ ≤ E.Z ^ 2 + Fintype.card {i : μ // i ≠ i₀} * E.Z ^ 2 :=
            add_le_add (hN E (ok _ (by omega)) m (q i₀) (b i₀) (elimInProof_4 i₀) (hb i₀) (hIndepEqAlgebraicIndependent i₀)) hIhIHcard
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * E.Z ^ 2 := by ring
      · rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · rw [hz0Impl h0, RadialMetricAction.boxEqTop, h0]
          simpa using hR₀
        · exact toExtInProof_15 (QuantitativeNeZeroSubmoduleDepthData.toExtInProof_14 hR₀ (hIhIHcard_2 hpos)) (le_of_eq (by ring)) (le_of_eq (by ring))
      · calc _ ≤ conePairing (E.S.polynomialIdentity z) v + radius v * (E.Z ^ (k + κ))⁻¹ := hstepImpl
          _ ≤ Fintype.card {i : μ // i ≠ i₀} * (radius v * (E.Z ^ (k + κ))⁻¹) + radius v * (E.Z ^ (k + κ))⁻¹ := by
            linarith [ihIImpl]
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * (radius v * (E.Z ^ (k + κ))⁻¹) := by ring
  obtain ⟨-, -, hI⟩ := key _ ν rfl b q elimInProof_4 hν hb hU
  have hValuationLeOne : 0 ≤ radius v * (E.Z ^ (k + κ))⁻¹ :=
    mul_nonneg (RadialMetricAction.valueNonneg v) (inv_nonneg.2 (pow_nonneg hZ0.le _))
  calc _ ≤ Fintype.card ν * (radius v * (E.Z ^ (k + κ))⁻¹) := hI
    _ ≤ E.Z ^ κ * (radius v * (E.Z ^ (k + κ))⁻¹) := mul_le_mul_of_nonneg_right hν hValuationLeOne
    _ = radius v * (E.Z ^ k)⁻¹ := by
      have h1 := pow_pos hZ0 κ
      have h2 := pow_pos hZ0 k
      rw [pow_add]
      field_simp

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory

end
