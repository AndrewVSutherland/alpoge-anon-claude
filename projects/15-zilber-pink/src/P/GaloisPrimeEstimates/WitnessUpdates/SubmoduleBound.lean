module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes2
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExpIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PowAbsLoTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reprIdentity_27 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : expIdentity D q) (i : D) : b.repr (lieLeNorm b x) i = ((x i).val : ℤ) := by
  rw [lieLeNorm, b.repr_sum_self]

theorem reprLeAlgebraMap_3 (w : PairMemDomUpperData L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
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
      rw [hy, reprIdentity_27]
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

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem submoduleBound_30 (v : Bd.C) :
    eventProbability (fun o => w.submoduleInProof_5 1 (Bd.D.submoduleZMod_4 v) o ≠ w.submoduleInProof_5 1 (X x) o + Bd.D.ul v * w.submoduleInProof_5 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, hPowEqLtTwoPowSelf_2, -, -⟩ := Bd.hD
  rw [← hDX, ← hPowEqLtTwoPowSelf_2]
  have hc := Bd.D.hPowLeC
  have hR := Bd.D.logBound
  have hu := Bd.D.normLeHeight v
  set u : 𝓞 L := Bd.D.ul v with hudef
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (TopGoodCutEqnData x y ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := Bd.D.divisorsImage.card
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
  set q : ℕ := AlgebraicNumbersImpl y with hq
  set r : ℝ := w.algebraMapInProof ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, univSup_2 (w.linearIndependentMemSubmodule 1) (u * w.submoduleInProof_5 1 (Bd.D.divisorsImage.U (.inr ())) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold univSup_2
    refine Finset.sup_le fun i _ => ?_
    have h := reprLeAlgebraMap_3 w u hu (Bd.D.divisorsImage.U (.inr ()) o) i
    have h' : (((w.linearIndependentMemSubmodule 1).repr (u * w.submoduleInProof_5 1 (Bd.D.divisorsImage.U (.inr ())) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : IsUniformLocal (pairVariables Bd.D.divisorsImage.X fun o => (Bd.D.divisorsImage.T₀ o, Bd.D.divisorsImage.T₁ o)) := Bd.D.divisorsImage.valuationIdentity_2
  have hi : Indep Bd.D.divisorsImage.X fun o => u * w.submoduleInProof_5 1 (Bd.D.divisorsImage.U (.inr ())) o := by
    refine AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 h.pEqZero fun o o' hIsOpenIdentity => ?_
    have h1 : Bd.D.divisorsImage.T₁ o = Bd.D.divisorsImage.T₁ o' := congrArg Prod.snd hIsOpenIdentity
    have h2 := Bd.D.divisorsImage.inrInProof_3 () o o' h1
    simp only [PairMemDomUpperData.submoduleInProof_5, h2]
  have hmainImpl := addLeCard_2 (w.linearIndependentMemSubmodule 1) h.computableGt hi hB
  refine le_trans (le_of_eq ?_) (hmainImpl.trans ?_)
  · rfl
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hq1Impl : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.algebraMapInProof ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) coefficientNormInProof
      _ = sc.T ^ 65 * q := by ring
  have hPowEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ coefficientNormInProof) hq1Impl
  have hnum : (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := by
    calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) := by
          gcongr
          linarith
      _ = 2 * sc.T ^ 66 * q := by ring
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hPowBound_72 : sc.T ^ c ≤ g.β := hR.1.2.2.2.1
  have hAlgebraMapIdentity_9 : g.β⁻¹ ≤ sc.τ := hR.1.1.2
  have logInProof_149 : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ coefficientNormInProof hc).trans hPowBound_72
  have h8Impl : 8 * sc.T ^ 66 ≤ g.β ^ 2 := by
    have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans logInProof_149
    have hPowEqBy_268 : (8 : ℝ) ≤ sc.T ^ 934 := by
      calc (8 : ℝ) ≤ sc.T := by linarith
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 934 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    calc 8 * sc.T ^ 66 ≤ sc.T ^ 934 * sc.T ^ 66 := by gcongr
      _ = sc.T ^ 1000 := by ring
      _ ≤ g.β := logInProof_149
      _ = g.β * 1 := (mul_one _).symm
      _ ≤ g.β * g.β := by gcongr
      _ = g.β ^ 2 := (_root_.sq _).symm
  have hΓ : g.β ^ 3 ≤ (K.Γ : ℝ) := by
    have isOpenInProof_32 : 1 ≤ realInProof := by linarith [K.hRealBound]
    calc g.β ^ 3 = (g.β * 1) ^ 3 := by ring
      _ ≤ (g.β * realInProof) ^ 3 := by gcongr
      _ ≤ K.Γ := K.hRealBound_2
  have infinitePlaceInProof_41 : (q : ℝ) * K.Γ ≤ AlgebraicNumbersImpl x := I.ratio
  have hQx : (0 : ℝ) < AlgebraicNumbersImpl x := by
    have : 0 < AlgebraicNumbersImpl x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := hnum
    _ ≤ q * g.β ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left h8Impl hq0Impl
        linarith
    _ = g.β⁻¹ / 4 * (q * g.β ^ 3) := by
        field_simp
    _ ≤ sc.τ / 4 * (q * K.Γ) := by
        have inlInProof_57 : 0 ≤ sc.τ / 4 := by linarith [sc.valuePos_2]
        exact mul_le_mul (div_le_div_of_nonneg_right hAlgebraMapIdentity_9 (by norm_num)) (mul_le_mul_of_nonneg_left hΓ hq0Impl)
          (by positivity) inlInProof_57
    _ ≤ sc.τ / 4 * AlgebraicNumbersImpl x := by
        have inlInProof_57 : 0 ≤ sc.τ / 4 := by linarith [sc.valuePos_2]
        exact mul_le_mul_of_nonneg_left infinitePlaceInProof_41 inlInProof_57

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.PowAbsLoTheory
