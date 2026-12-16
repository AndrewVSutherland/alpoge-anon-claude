module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Lam
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem repEqUnivSup {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ rep : expIdentity D N₀ → 𝓞 L, ∀ r, rep r ∈ Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)} ∧ expIdentity_2 b N₀ (rep r) = r ∧
      (univSup_2 b (rep r) : ℝ) ≤ c * A * N₀ := by
  classical
  set 𝔞 : Ideal (𝓞 L) := Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)} with idealSpan_52
  set 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)} with idealSpan_51
  have hd : Fintype.card D ≠ 0 := by
    haveI := b.index_nonempty
    exact Fintype.card_ne_zero
  have hCastNeZeroDistinct_9 : ((N₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₀)
  have hSneImpl : ((G.S : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
  have hSmem : ((G.S : ℕ) : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have hSubmoduleDistinct_9 : 𝔞 ≠ ⊥ := fun h => hSneImpl ((Submodule.eq_bot_iff _).1 h _ hSmem)
  have hBotDistinct_3 : 𝔫 ≠ ⊥ := by
    rw [idealSpan_51, Ne, Ideal.span_singleton_eq_bot]
    exact hCastNeZeroDistinct_9
  have hMulNeBot : 𝔞 * 𝔫 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  have hcop : Nat.Coprime N₀ G.S := Nat.Coprime.pow_right _ hN₀
  have hrootsInProof_8 : (N₀ : ℤ) * Nat.gcdA N₀ G.S + (G.S : ℤ) * Nat.gcdB N₀ G.S = 1 := by
    have h := Nat.gcd_eq_gcd_ab N₀ G.S
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have h1 : ((N₀ : ℕ) : 𝓞 L) * ((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L)
      + ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 L)) hrootsInProof_8
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  obtain ⟨x, hxa, hxd⟩ : ∃ x : expIdentity D N₀ → 𝓞 L, (∀ r, x r ∈ 𝔞) ∧ ∀ r, lieLeNorm b r - x r ∈ 𝔫 := by
    refine ⟨fun r => ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * lieLeNorm b r, fun r => ?_, fun r => ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hSmem)
    · have he : lieLeNorm b r - ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * lieLeNorm b r
          = ((N₀ : ℕ) : 𝓞 L) * (((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L) * lieLeNorm b r) := by
        linear_combination (-(lieLeNorm b r)) * h1
      rw [he, idealSpan_51]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨inlDep, hCastZeroIdentity, hsize⟩ := G.law.idealBound_2 hMulNeBot
  have hIdealIdentity_12 : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ≤ (A * N₀) ^ Fintype.card D := by
    rw [map_mul, idealSpan_51, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul,
      Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)
  have oneLeExpExp : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ A * N₀ := by
    calc (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ ((A * N₀) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) hIdealIdentity_12 (by positivity)
      _ = A * N₀ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hd
  have hc : 0 ≤ c := le_trans zero_le_one G.law.one_le
  have hMulEqIdeal : 𝔞 * 𝔫 ≤ 𝔞 := Ideal.mul_le_left
  have hMulEqIdeal_3 : 𝔞 * 𝔫 ≤ 𝔫 := Ideal.mul_le_right
  refine ⟨fun r => inlDep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)), fun r => ⟨?_, ?_, ?_⟩⟩
  · have hy := (Ideal.Quotient.eq).1 (hCastZeroIdentity (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have h := Ideal.add_mem 𝔞 (hMulEqIdeal hy) (hxa r)
    rwa [sub_add_cancel] at h
  · have hy := (Ideal.Quotient.eq).1 (hCastZeroIdentity (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have hmem := Ideal.sub_mem 𝔫 (hMulEqIdeal_3 hy) (hxd r)
    rw [sub_sub_sub_cancel_right] at hmem
    have hz := (idealIff b N₀ _).2 hmem
    calc expIdentity_2 b N₀ (inlDep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
        = expIdentity_2 b N₀ ((inlDep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)) - lieLeNorm b r) + lieLeNorm b r) := by
          rw [sub_add_cancel]
      _ = r := by rw [expIdentityIdentity, hz, zModIdentity_2, zero_add]
  · calc (univSup_2 b (inlDep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r))) : ℝ)
        ≤ c * (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) := hsize _
      _ ≤ c * (A * N₀) := mul_le_mul_of_nonneg_left oneLeExpExp hc
      _ = c * A * N₀ := by ring

end ZeroFreeHalfPlane.Field.BasisLamTheory
