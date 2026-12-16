module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ProfileRealization.HundredCoeNonneg
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.PrimesIsGaloisTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.GaloisConjugateShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem lamInProof_65 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 1 ≤ S) (hω : w.subalgebraInProof ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (realInProof_31 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) :
    w.lamInProof ω S n a (eqvInProof_8 w X) := by
  obtain ⟨hA, hcard, differentiableOnEqExp⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (eqvInProof_8 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X α.1 o) = α.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, differentiableOnEqExp P hP, ?_⟩⟩
  have hSp : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with hQEqAdd
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (realInProof_31 α P hP) (Nat.ceil_le.2 (hbig α P hP))
  obtain ⟨E, hE⟩ := w.zModGt_4 hSp n Q hPQ hQ X hX
  have hAevalGtElim : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have hCardIdentity_19 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ rankLeMinpoly S := by
    rw [div_le_iff₀ hAevalGtElim, ZeroFreeHalfPlane.rankLeMinpoly, inv_pow]
    have hValueNonneg_28 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left hCardIdentity_19 (inv_nonneg.2 hValueNonneg_28.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans hErrBound

open Classical in
theorem castPosPos {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : MeasurableConditionCardCondition ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.MatrixPosCardBitsData ω S n q)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : SubmoduleExpIdentityCondition w ω S n a q B e) :
    SubmoduleExpIdentityCondition w ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have realInProof_31 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α := fun α P hP => by
    have elimSym_2 := (hq α).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have hSumMemRange := pow_pos hP0 n
    have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by push_cast; nlinarith
    exact_mod_cast this
  intro X hX
  exact PairMemDomUpperData.FamilyCondition.smul hreg (lamInProof_65 hS hreg.2.1 ha realInProof_31 hbig hX) hc (lamInProof_65 hS hreg.2.1 hca realInProof_31 hbig hX)
    hB he hce (h X hX)

end ArtinLSeries.GaloisConjugateShifts.PrimesIsGaloisTheory
