module
public import P.ThetaNullHeights.SizedThetaPresentations.IdealMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aevalIdentity_195 (P : GenRootAlgebraMapWeightedData g M) (G : MvPolynomial P.CardCarrier ℤ) :
    aeval P.cardCarrier (mvPolynomialInProof_39 ℚ G) = aeval P.cardCarrier G := by
  change aeval P.cardCarrier (map (algebraMap ℤ ℚ) G) = _
  exact aeval_map_algebraMap ℚ _ _

private theorem mvPolynomialEqMul_26 {τ : Type} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ, mvPolynomialInProof_39 ℚ z = C (N : ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [mvPolynomialInProof_39, map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, C (N₂ : ℤ) * z₁ + C (N₁ : ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, mvPolynomialInProof_39, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

private theorem mvPolynomialEqWeightedHomogeneous {τ : Type} (w : τ → ℕ) (m : ℕ)
    (z : MvPolynomial τ ℤ) :
    mvPolynomialInProof_39 ℚ (weightedHomogeneousComponent w m z) = weightedHomogeneousComponent w m (mvPolynomialInProof_39 ℚ z) := by
  ext e
  simp only [mvPolynomialInProof_39, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem aevalEqZero_58 (P : GenRootAlgebraMapWeightedData g M)
    {k : MvPolynomial P.CardCarrier ℚ} (hk : aeval P.cardCarrier k = 0) (m : ℕ) :
    aeval P.cardCarrier (weightedHomogeneousComponent P.expBound m k) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := mvPolynomialEqMul_26 k
  have hz0Impl : z ∈ P.idealIdentity_3 := by
    rw [GenRootAlgebraMapWeightedData.idealIdentity_3, RingHom.mem_ker, ← aevalIdentity_195, hz, map_mul, hk, mul_zero]
  have h := P.weightedHomogeneousComponentMem hz0Impl m
  rw [GenRootAlgebraMapWeightedData.idealIdentity_3, RingHom.mem_ker, ← aevalIdentity_195, mvPolynomialEqWeightedHomogeneous, hz,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g))).mpr (Nat.cast_ne_zero.mpr hN.ne')

private theorem weightedHomogeneousComponentEqZero_4 {τ : Type} {w : τ → ℕ} {T : MvPolynomial τ ℚ} {d : ℕ}
    (hT : T.IsWeightedHomogeneous w d) (hd : 0 < d) (y : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w 0 (T * y) = 0 := by
  classical
  ext e
  have hz : (0 : MvPolynomial τ ℚ).coeff e = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, hz, coeff_mul]
  split_ifs with he
  · refine Finset.sum_eq_zero fun differentiableOnIdentity hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : T.coeff differentiableOnIdentity.1 = 0
    · rw [ha, zero_mul]
    · have h1 : Finsupp.weight w differentiableOnIdentity.1 = d := hT ha
      have h2 : Finsupp.weight w differentiableOnIdentity.1 + Finsupp.weight w differentiableOnIdentity.2 = 0 := by rw [← map_add, hab, he]
      omega
  · rfl

private theorem mvPolynomialInProof_973 (P : GenRootAlgebraMapWeightedData g M)
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) :
    (mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) σ₀)).IsWeightedHomogeneous P.expBound (4 ^ g) := by
  have h := IsWeightedHomogeneous.prod (w := P.expBound) Finset.univ
    (fun s => (X (Sum.inl (σ₀ s)) : MvPolynomial P.CardCarrier ℚ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℚ P.expBound (Sum.inl (σ₀ s))
  have hcard : Fintype.card (CharZeroDerivationRankGermData g 2) = 4 ^ g := by
    simp only [CharZeroDerivationRankGermData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at h
  simpa [mvPolynomialInProof_216, mvPolynomialInProof_39, map_prod] using h

theorem mvPolynomialIdealIdentity {P : GenRootAlgebraMapWeightedData g M} {m : ℕ} (f : Fin m → MvPolynomial P.CardCarrier ℤ)
    (hf : ∀ j, f j ∈ P.idealIdentity_3) (hspanImpl : ∀ F ∈ P.idealIdentity_3, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ)
    (hreg : ∀ x, mvPolynomialInProof_39 ℚ (mvPolynomialInProof_234 (η := P.η) n) * x ∈ idealMvPolynomial_21 P f σ₀ → x ∈ idealMvPolynomial_21 P f σ₀) :
    subalgebraOpens_6 M n ≠ 0 := by
  intro h0
  have hch : mvPolynomialInProof_234 (η := P.η) n ∈ P.idealIdentity_3 := by
    rw [GenRootAlgebraMapWeightedData.idealIdentity_3, RingHom.mem_ker, P.aevalCardCarrier, h0, map_zero]
  obtain ⟨N, hN, hHspan_8⟩ := hspanImpl _ hch
  have h1 : mvPolynomialInProof_39 ℚ (N • mvPolynomialInProof_234 (η := P.η) n) ∈ idealMvPolynomial_21 P f σ₀ := by
    have h := Ideal.mem_map_of_mem (mvPolynomialInProof_39 ℚ) hHspan_8
    rw [Ideal.map_span] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨some j, rfl⟩
  rw [map_nsmul] at h1
  have h2 := Submodule.smul_of_tower_mem _ ((N : ℚ)⁻¹) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')] at h2
  have honeImpl : (1 : MvPolynomial P.CardCarrier ℚ) ∈ idealMvPolynomial_21 P f σ₀ := hreg 1 (by rwa [mul_one])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp honeImpl
  rw [Fintype.sum_option] at hc
  have hw := congrArg (fun p => aeval P.cardCarrier (weightedHomogeneousComponent P.expBound 0 p)) hc
  simp only [map_add, map_sum] at hw
  rw [(isWeightedHomogeneous_one (R := ℚ) P.expBound).weightedHomogeneousComponent_same, map_one] at hw
  have hT : weightedHomogeneousComponent P.expBound 0
      (c none * Option.elim none (mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) σ₀)) fun j => mvPolynomialInProof_39 ℚ (f j)) = 0 := by
    rw [Option.elim_none, mul_comm]
    exact weightedHomogeneousComponentEqZero_4 (mvPolynomialInProof_973 P σ₀)
      (by positivity) _
  have hJImpl : ∀ j, aeval P.cardCarrier (weightedHomogeneousComponent P.expBound 0
      (c (some j) * Option.elim (some j) (mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) σ₀)) fun j => mvPolynomialInProof_39 ℚ (f j))) = 0 := by
    intro j
    refine aevalEqZero_58 P ?_ 0
    rw [Option.elim_some, map_mul, aevalIdentity_195, RingHom.mem_ker.mp (hf j), mul_zero]
  simp only [hT, map_zero, zero_add, hJImpl, Finset.sum_const_zero] at hw
  exact one_ne_zero hw.symm

end Arithmetic.AbelianHeights.SizedThetaPresentations
