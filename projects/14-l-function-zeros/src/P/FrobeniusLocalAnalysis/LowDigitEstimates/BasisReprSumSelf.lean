module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.AddLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.ReprSumSelfPowLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {D : Type} [Fintype D] [DecidableEq D]

def zMod_181 (q s : ℕ) : expIdentity D q × expIdentity D s ≃ expIdentity D q × expIdentity D s where
  toFun p := (fun j => p.1 j - (((p.2 j).val : ℕ) : ZMod q), p.2)
  invFun p := (fun j => p.1 j + (((p.2 j).val : ℕ) : ZMod q), p.2)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem posGt_3 {q s : ℕ} [NeZero q] [NeZero s] {X : MixedSampleSpace → expIdentity D q} {Y : MixedSampleSpace → expIdentity D s}
    (h : IsUniformLocal (pairVariables X Y)) : IsUniformLocal (fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)) := by
  have h2 := submoduleIndep h (zMod_181 q s)
  exact submoduleSubmoduleHA (E' := fun ω => Y ω) h2

omit [DecidableEq D] in
theorem reprIdentity_16 {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {s : ℕ} (x : expIdentity D s) (j : D) :
    bs.repr (ZeroFreeHalfPlane.Field.lieLeNorm bs x) j = ((x j).val : ℤ) := by
  unfold ZeroFreeHalfPlane.Field.lieLeNorm
  rw [Module.Basis.repr_sum_self]

omit [DecidableEq D] in
theorem zModEqExpIdentity {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {q s : ℕ} (x : expIdentity D q) (d : expIdentity D s) :
    (fun j => x j - (((d j).val : ℕ) : ZMod q)) = expIdentity_3 bs x (-(ZeroFreeHalfPlane.Field.lieLeNorm bs d)) := by
  funext j
  simp [expIdentity_3, expIdentity_2, reprIdentity_16, sub_eq_add_neg]

theorem cardBound_48 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L) {m r q : ℕ}
    (hS : E.NumberFieldCloseLogHeightSetupData m r q) (hc : 1 ≤ E.matrixInProof_11) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 8 := by
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, hStepIdentity_2⟩, -⟩ := E.logBound
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hStepIdentity_2
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) hT
  have h1 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ coefficientNormInProof (by omega)) hPowBound_72
  have filterInProof_54 : 0 < E.g.β := by linarith
  have logInProof_149 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h2 : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ logInProof_149 (by omega)) hLoBound_3
  have h3 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    simpa [LocalResolutionData.Υ, LocalResolutionData.P] using this
  have hLtOfLtOfLeIdentity_6 : 0 < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hP2 : 2 ≤ E.P := le_trans (by norm_num) E.mBound
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have hpowImpl := E.pow_le
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have h := Nat.lt_pow_self (n := Fintype.card E.w.D) (by omega : 1 < E.P)
      exact_mod_cast h.le
    exact le_trans this (by simpa [LocalResolutionData.P] using hpowImpl)
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hS.2.1
  have primeInProof_32 : 0 < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (by omega) r
    exact_mod_cast this
  have inlInProof_57 : 0 ≤ E.sc.τ := E.sc.valuePos_2.le
  have hMulIdentity_86 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have ha : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have hk1Impl : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
    mul_le_mul hArithmeticActionMemSubmodule hMulIdentity_86 (by positivity) inlInProof_57
  have hk2Impl : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by
    field_simp
  have hk3 : E.sc.T ^ 3 * E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith [pow_pos (by positivity : (0:ℝ) < E.sc.T) 4]
  have hPowLeT_2 : 8 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T ^ 4 := by
    have h6Impl : (8 : ℝ) ≤ E.sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    nlinarith
  have key : (Fintype.card E.w.D : ℝ) * 8 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by linarith
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q
      ≤ (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by field_simp
    _ ≤ E.sc.τ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact key

end ArtinLSeries.LocalResolutionData.ReprSumSelfPowLeTheory

end
