module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExpIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.PowAbsReprSumSelfTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reprIdentity {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : expIdentity D q) (i : D) : b.repr (lieLeNorm b x) i = ((x i).val : ℤ) := by
  rw [lieLeNorm, b.repr_sum_self]

theorem reprLeAlgebraMap_2 (w : PairMemDomUpperData L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ} (hu : NumberField.house (u : L) ≤ H)
    (x : expIdentity w.D q) (i : w.D) :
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
      rw [hy, reprIdentity]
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

theorem neZeroLeDivisorsImage : ∃ c₃ : ℕ, ∀ c : ℕ, c₃ ≤ c → ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (N : ℕ) [NeZero N] (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)
      (u : 𝓞 L), NumberField.house (u : L) ≤ sc.T ^ 62 →
      eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 divisorsImage.X (fun o => u * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o)) o ≠
        w.submoduleInProof_5 1 divisorsImage.X o + u * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  refine ⟨1000, ?_⟩
  intro c hc w sc g hR σ₀ σ₁ _ _ _ _ carrierInProof_13 carrierInProof_14 _ _ _ _ N _ AlgebraicNumbersImpl _ divisorsImage u hu
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := divisorsImage.card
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
  set q : ℕ := AlgebraicNumbersImpl (.inr divisorsImage.j) with hq
  set r : ℝ := w.algebraMapInProof ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, univSup_2 (w.linearIndependentMemSubmodule 1) (u * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold univSup_2
    refine Finset.sup_le fun i _ => ?_
    have h := reprLeAlgebraMap_2 w u hu (divisorsImage.U (.inr divisorsImage.j) o) i
    have h' : (((w.linearIndependentMemSubmodule 1).repr (u * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : IsUniformLocal (pairVariables divisorsImage.X fun o => (divisorsImage.T₀ o, divisorsImage.T₁ o)) := divisorsImage.valuationIdentity_2
  have hi : Indep divisorsImage.X fun o => u * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o := by
    refine AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 h.pEqZero fun o o' hIsOpenIdentity => ?_
    have h1 : divisorsImage.T₁ o = divisorsImage.T₁ o' := congrArg Prod.snd hIsOpenIdentity
    have h2 := divisorsImage.inrInProof_3 divisorsImage.j o o' h1
    simp only [PairMemDomUpperData.submoduleInProof_5, h2]
  refine (addLeCard_2 (w.linearIndependentMemSubmodule 1) h.computableGt hi hB).trans ?_
  have hN := divisorsImage.hAlgebraicNumbersLeCard.1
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

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.PowAbsReprSumSelfTheory
