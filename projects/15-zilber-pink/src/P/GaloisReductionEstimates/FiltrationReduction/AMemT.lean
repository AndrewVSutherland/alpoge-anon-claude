module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes2
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExpIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.PowAbsReprSumSelfTheory_2

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reprIdentity_10 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : expIdentity D q) (i : D) : b.repr (lieLeNorm b x) i = ((x i).val : ℤ) := by
  rw [lieLeNorm, b.repr_sum_self]

theorem reprLeAlgebraMap_4 (w : PairMemDomUpperData L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : expIdentity w.D q) (i : w.D) :
    (|((w.linearIndependentMemSubmodule 1).repr (u * lieLeNorm (w.linearIndependentMemSubmodule 1) x) i : ℝ)|) ≤ w.algebraMapInProof ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.algebraMapInProof_5.house
  have hc0 : 0 < w.algebraMapInProof := by
    have h1 := (hHL 1 1).2
    have honeImpl : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [honeImpl] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.linearIndependentMemSubmodule 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := lieLeNorm (w.linearIndependentMemSubmodule 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.algebraMapInProof * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.linearIndependentMemSubmodule 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, reprIdentity_10]
      have hvImpl : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hvImpl
    calc ∑ j, (|((w.linearIndependentMemSubmodule 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have hH0 : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.linearIndependentMemSubmodule 1).repr (u * y) i : ℝ)|) ≤ w.algebraMapInProof * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.algebraMapInProof * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.algebraMapInProof * (H * (w.algebraMapInProof * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 hH0 (hu0.trans hu)) hc0.le
    _ = w.algebraMapInProof ^ 2 * Fintype.card w.D * H * q := by ring

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (D : DataImpl w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

theorem aMemT (v : C) :
    eventProbability (fun o => w.submoduleInProof_5 1 (D.submoduleZMod_4 v) o ≠ w.submoduleInProof_5 1 D.divisorsImage.X o + D.ul v * w.submoduleInProof_5 1 D.Y o) ≤ (sc.T ^ 901)⁻¹ := by
  have hc := D.hPowLeC
  have hR := D.logBound
  have hu := D.normLeHeight v
  set u : 𝓞 L := D.ul v with hudef
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := D.divisorsImage.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hRestrictNormalEqPowOrderOfEqOne : w.algebraMapInProof ^ 2 ≤ sc.T := by
    rcases le_total |w.algebraMapInProof| 1 with h | h
    · have : w.algebraMapInProof ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.algebraMapInProof ^ 2 = |w.algebraMapInProof| ^ 2 := (sq_abs _).symm
        _ ≤ |w.algebraMapInProof| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.algebraMapInProof ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := hAlgebraMapLeT
  set q : ℕ := AlgebraicNumbersImpl (.inr D.divisorsImage.j) with hq
  set r : ℝ := w.algebraMapInProof ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, univSup_2 (w.linearIndependentMemSubmodule 1) (u * w.submoduleInProof_5 1 (D.divisorsImage.U (.inr D.divisorsImage.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold univSup_2
    refine Finset.sup_le fun i _ => ?_
    have h := reprLeAlgebraMap_4 w u hu (D.divisorsImage.U (.inr D.divisorsImage.j) o) i
    have h' : (((w.linearIndependentMemSubmodule 1).repr (u * w.submoduleInProof_5 1 (D.divisorsImage.U (.inr D.divisorsImage.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : IsUniformLocal (pairVariables D.divisorsImage.X fun o => (D.divisorsImage.T₀ o, D.divisorsImage.T₁ o)) := D.divisorsImage.valuationIdentity_2
  have hi : Indep D.divisorsImage.X fun o => u * w.submoduleInProof_5 1 (D.divisorsImage.U (.inr D.divisorsImage.j)) o := by
    refine AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 h.pEqZero fun o o' hIsOpenIdentity => ?_
    have h1 : D.divisorsImage.T₁ o = D.divisorsImage.T₁ o' := congrArg Prod.snd hIsOpenIdentity
    have h2 := D.divisorsImage.inrInProof_3 D.divisorsImage.j o o' h1
    simp only [PairMemDomUpperData.submoduleInProof_5, h2]
  have hmainImpl := addLeCard_2 (w.linearIndependentMemSubmodule 1) h.computableGt hi hB
  refine le_trans (le_of_eq ?_) (hmainImpl.trans ?_)
  · rfl
  have hN := D.divisorsImage.hAlgebraicNumbersLeCard.1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hq1Impl : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.algebraMapInProof ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) coefficientNormInProof
      _ = sc.T ^ 65 * q := by ring
  have hPowEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ coefficientNormInProof) hq1Impl
  have hPowEqPolynomial : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  rw [div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ hPowEqPolynomial]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.PowAbsReprSumSelfTheory_2
