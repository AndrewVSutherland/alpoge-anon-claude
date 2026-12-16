module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → DepTauCardDepData g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} {V : ∀ α, MixedSampleSpace → Θ α} {Ps : Finset (valuationSubringInProof L)}
  {s : κ → valuationSubringInProof L → ℝ}

theorem filterLeFinrank_2 (Ps : Finset (valuationSubringInProof L)) (P : Nat.Primes) (hP : ValuationCondition L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* AlgebraicClosureZMod P) = Module.finrank ℚ L :=
    cardEqFinrank_2 (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* AlgebraicClosureZMod P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* AlgebraicClosureZMod P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* AlgebraicClosureZMod Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨colIdentityMemValuationSubring, complexInProof_18⟩, g1⟩, m1⟩ ⟨⟨⟨BinaryPolynomialImpl, ι2⟩, g2⟩, prodEqMul⟩ he
    have h1 : colIdentityMemValuationSubring = P := (Finset.mem_filter.1 m1).2
    have h2 : BinaryPolynomialImpl = P := (Finset.mem_filter.1 prodEqMul).2
    subst h1
    subst h2
    have hι : complexInProof_18 = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* AlgebraicClosureZMod P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

theorem cardLeFinrank_11 (Ps : Finset (valuationSubringInProof L)) (T : ℝ) (hT0Impl : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have hSLeUniv : ∀ P ∈ Ps.image (fun p : valuationSubringInProof L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact filterLeFinrank_2 Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : valuationSubringInProof L => p.1.P) Ps (Module.finrank ℚ L) hSLeUniv
  have h2 : (Ps.image fun p : valuationSubringInProof L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : valuationSubringInProof L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : valuationSubringInProof L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : valuationSubringInProof L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le hT0Impl)
  calc (Ps.card : ℝ) ≤ ((Module.finrank ℚ L * (Ps.image fun p : valuationSubringInProof L => p.1.P).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Module.finrank ℚ L * ((Ps.image fun p : valuationSubringInProof L => p.1.P).card : ℝ) := by push_cast; ring
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem NeZeroSubmoduleExpIdentityPhiData.oneLtHaveIMem (h : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, hpowImpl, -⟩ := h.idealNeZero p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans hpowImpl

theorem NeZeroSubmoduleExpIdentityPhiData.cardLeFinrank_4 (h : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
  exact cardLeFinrank_11 Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.oneLtHaveIMem

theorem cardIdentity_127 (κ : Type) [Fintype κ] (Ps : Finset (valuationSubringInProof L)) (n : ℕ) :
    Fintype.card (QuantitativeCarrier κ Ps n) = Fintype.card κ + Ps.card * (Fintype.card κ * (2 * n + 1)) := by
  simp only [QuantitativeCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem NeZeroSubmoduleExpIdentityPhiData.cardLePow_9 (h : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) ≤ sc.T := zero_le_one.trans coefficientNormInProof
  have hd0Impl : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hFinrankEqBy_12 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
    have h10Impl : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ hd0Impl hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have memComplSingletonIff_4 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h9Impl : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) memComplSingletonIff_4 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h9Impl hd0Impl
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  rw [cardIdentity_127]
  push_cast
  have hk := h.card
  have hk0Impl : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm' : (Ps.card : ℝ) ≤ sc.T / 100 * sc.T := h.cardLeFinrank_4.trans (mul_le_mul_of_nonneg_right hFinrankEqBy_12 hT0Impl)
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hA : (Fintype.card κ : ℝ) * (2 * sc.n + 1) ≤ sc.T * (2 * sc.T + 1) :=
    mul_le_mul hk (by linarith) (by positivity) hT0Impl
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤
      (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) :=
    mul_le_mul hm' hA (by positivity) (by positivity)
  have hT2Impl : (10 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have coefficientNormMvPolynomial : 10 * sc.T ^ 3 ≤ sc.T ^ 4 := by
    have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hT2Impl (by positivity)
  have hcoordEach_2 : 10 * sc.T ≤ sc.T ^ 4 := by
    have h3Impl : sc.T ≤ sc.T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith
  nlinarith

theorem NeZeroSubmoduleExpIdentityPhiData.finrankLePow_2 (h : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Module.finrank ℚ L : ℝ) * Fintype.card (QuantitativeCarrier κ Ps sc.n) ≤ sc.T ^ 5 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) ≤ sc.T := zero_le_one.trans coefficientNormInProof
  have hd0Impl : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hFinrankEqBy_12 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
    have h10Impl : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ hd0Impl hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have memComplSingletonIff_4 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h9Impl : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) memComplSingletonIff_4 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h9Impl hd0Impl
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  have hN := h.cardLePow_9 hT hd hn
  have inlInr : (0 : ℝ) ≤ Fintype.card (QuantitativeCarrier κ Ps sc.n) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
  calc (Module.finrank ℚ L : ℝ) * Fintype.card (QuantitativeCarrier κ Ps sc.n) ≤ (sc.T / 100) * (sc.T ^ 4 / 2) :=
        mul_le_mul hFinrankEqBy_12 hN inlInr (by positivity)
    _ = sc.T ^ 5 / 200 := by ring
    _ ≤ sc.T ^ 5 := by linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
