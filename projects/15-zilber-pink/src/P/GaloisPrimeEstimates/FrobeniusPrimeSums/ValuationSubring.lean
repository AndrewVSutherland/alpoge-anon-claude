module
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PrimeDiscrEqCard
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators NumberField
noncomputable section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.NumberFieldPrimesCondition
open ZeroFreeHalfPlane.Field ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L]

theorem cardEqFinrank_9 (P : Nat.Primes) (hP : ValuationCondition L P) :
    Nat.card (𝓞 L →+* AlgebraicClosureZMod P) = Module.finrank ℚ L := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact ZeroFreeHalfPlane.Field.cardEqFinrank_2 (L := L) (P : ℕ) hP

theorem corollariesMap (P : Nat.Primes) (hP : ValuationCondition L P) : Finite (𝓞 L →+* AlgebraicClosureZMod P) := by
  apply Nat.finite_of_card_ne_zero
  rw [cardEqFinrank_9 P hP]
  exact (Module.finrank_pos (R := ℚ) (M := L)).ne'

theorem heightOneSpectrumEqAsIdeal (S : Finset Nat.Primes) : {p : valuationSubringInProof L | p.1.P ∈ S}.Finite := by
  haveI : ∀ P : {P : Nat.Primes // P ∈ S ∧ ValuationCondition L P}, Finite (𝓞 L →+* AlgebraicClosureZMod P.1) :=
    fun P => corollariesMap P.1 P.2.2
  haveI : Finite {P : Nat.Primes // P ∈ S ∧ ValuationCondition L P} :=
    ((S.finite_toSet).subset fun P hP => hP.1).to_subtype
  refine (Set.finite_range (fun x : (Σ P : {P : Nat.Primes // P ∈ S ∧ ValuationCondition L P}, (𝓞 L →+* AlgebraicClosureZMod P.1)) =>
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : valuationSubringInProof L))).subset ?_
  rintro ⟨⟨P, ι⟩, hg⟩ hP
  exact ⟨⟨⟨P, hP, hg⟩, ι⟩, rfl⟩

theorem filterEqCard (T : Finset (valuationSubringInProof L)) (P : Nat.Primes) (hP : ValuationCondition L P)
    (R : (𝓞 L →+* AlgebraicClosureZMod P) → Prop) (hT : ∀ ι, (⟨⟨P, ι⟩, hP⟩ : valuationSubringInProof L) ∈ T ↔ R ι) :
    (T.filter (fun p => p.1.P = P)).card = Nat.card {ι // R ι} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun ι => (⟨⟨⟨P, ι.1⟩, hP⟩, Finset.mem_filter.2 ⟨(hT ι.1).2 ι.2, rfl⟩⟩ :
      (T.filter (fun p => p.1.P = P) : Set (valuationSubringInProof L)))) ⟨?_, ?_⟩
  · intro a b h
    have h1 := congrArg (fun p : valuationSubringInProof L => p.1) (Subtype.ext_iff.1 h)
    exact Subtype.ext (eq_of_heq (Pair.mk.inj h1).2)
  · rintro ⟨⟨⟨P', ι⟩, hg⟩, hm⟩
    obtain ⟨hMulLeT, logHeightInProof_11⟩ := Finset.mem_filter.1 hm
    change P' = P at logHeightInProof_11
    subst logHeightInProof_11
    exact ⟨⟨ι, (hT ι).1 hMulLeT⟩, rfl⟩

theorem filterEqZero_2 (T : Finset (valuationSubringInProof L)) (P : Nat.Primes) (hP : ¬ ValuationCondition L P) :
    (T.filter (fun p => p.1.P = P)).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => hP (hp ▸ p.2))

end ZeroFreeHalfPlane.Field.QuantitativeImpl.NumberFieldPrimesCondition

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.NumberFieldPrimesCondition ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def hbasisInrConst (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) : Finset (valuationSubringInProof L) :=
  if h : {p : valuationSubringInProof L | p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)}.Finite then h.toFinset else ∅

open Classical in
def valuationSubringInProof_25 (S : Finset Nat.Primes) : Finset (valuationSubringInProof L) :=
  if h : {p : valuationSubringInProof L | p.1.P ∈ S}.Finite then h.toFinset else ∅

theorem powIff_3 (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (p : valuationSubringInProof L) :
    p ∈ hbasisInrConst σ S ↔ p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ) := by
  unfold hbasisInrConst
  rw [dif_pos ((heightOneSpectrumEqAsIdeal S).subset fun q hq => hq.1), Set.Finite.mem_toFinset]
  rfl

theorem valuationSubringIff_2 (S : Finset Nat.Primes) (p : valuationSubringInProof L) : p ∈ valuationSubringInProof_25 S ↔ p.1.P ∈ S := by
  unfold valuationSubringInProof_25
  rw [dif_pos (heightOneSpectrumEqAsIdeal S), Set.Finite.mem_toFinset]
  rfl

theorem logEqPrimeDiscr (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ hbasisInrConst σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, frobeniusWeight L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := hbasisInrConst σ S) (t := S) (g := fun p : valuationSubringInProof L => p.1.P)
    (fun p hp => ((powIff_3 σ S p).1 hp).1)]
  beta_reduce
  refine Finset.sum_congr rfl fun P errInProof_14 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : ValuationCondition L P
  · rw [filterEqCard (hbasisInrConst σ S) P hP (fun ι => ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι => by rw [powIff_3]; exact and_iff_right errInProof_14)]
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hF : frobeniusWeight L σ (P : ℕ) =
        (Nat.card {ι : 𝓞 L →+* AlgebraicClosureZMod P // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ)} : ℝ) /
          Module.finrank ℚ L :=
      ZeroFreeHalfPlane.primeDiscrEqCard (L := L) hP σ
    rw [hF]
    field_simp
  · have h0 : frobeniusWeight L σ (P : ℕ) = 0 := by
      unfold frobeniusWeight
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hP h
    rw [filterEqZero_2 (hbasisInrConst σ S) P hP, h0]
    simp

open Classical in
theorem sumMemValuationSubring (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ valuationSubringInProof_25 (L := L) S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S.filter (fun P => ValuationCondition L P), Real.log (P : ℕ) * f P := by
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := valuationSubringInProof_25 (L := L) S) (t := S) (g := fun p : valuationSubringInProof L => p.1.P)
    (fun p hp => (valuationSubringIff_2 S p).1 hp), Finset.sum_filter]
  beta_reduce
  refine Finset.sum_congr rfl fun P errInProof_14 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : ValuationCondition L P
  · rw [filterEqCard (valuationSubringInProof_25 S) P hP (fun _ => True)
      (fun ι => by rw [valuationSubringIff_2]; exact iff_true_intro errInProof_14),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), cardEqFinrank_9 P hP, if_pos hP]
    field_simp
  · rw [filterEqZero_2 (valuationSubringInProof_25 S) P hP, if_neg hP]
    simp

end ZeroFreeHalfPlane.Field.QuantitativeImpl
