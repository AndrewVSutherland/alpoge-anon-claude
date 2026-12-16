module
public import P.ThetaIntegralModels.KrullDimension.WeightedHomogeneousComponentHcomap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def mvPolynomialInProof_216 {η : Type} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def mvPolynomialInProof_234 {η : Type} (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * mvPolynomialInProof_216 σ

namespace GenRootAlgebraMapWeightedData

variable (P : GenRootAlgebraMapWeightedData g M)

private theorem cardEqPow_2 : Fintype.card (CharZeroDerivationRankGermData g 2) = 4 ^ g := by
  simp only [CharZeroDerivationRankGermData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem expBoundCardCarrier_2 (i : P.CardCarrier) : SubalgebraOpensAlgebraMapCondition (P.expBound i) (P.cardCarrier i) := by
  rcases i with a | y
  · exact algebraMapSubalgebraOpens_3 (expInProof_23 M a)
  · exact P.genInProof_5 y

private theorem subalgebraMemMapMem_2 (a : CharZeroDerivationRankGermData g M) : algebraMapExp M a ∈ subalgebraInProof_38 g M :=
  Subalgebra.mem_map.2 ⟨expInProof_5 M a, expMembership_3 M a, rfl⟩

private theorem cardCarrierMembership (i : P.CardCarrier) : P.cardCarrier i ∈ subfieldInProof_29 g M := by
  rcases i with a | y
  · exact subalgebraSubsetSubfield g M (subalgebraMemMapMem_2 a)
  · exact P.hGenMembership y

private theorem isIntegralCardCarrier (i : P.CardCarrier) : IsIntegral (subalgebraInProof_38 g M) (P.cardCarrier i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨algebraMapExp M a, subalgebraMemMapMem_2 a⟩ : subalgebraInProof_38 g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ →+* subalgebraInProof_38 g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨algebraMapExp M a, subalgebraMemMapMem_2 a⟩
    have hφ : (algebraMap (subalgebraInProof_38 g M) (FractionRingSubalgebraOpensCarrier g)).comp φ =
        eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem aevalIdentity_780 (Q : MvPolynomial P.CardCarrier ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.CardCarrier ℤ), 0 < n ∧ aeval P.cardCarrier G = n * aeval P.cardCarrier Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem mvPolynomialInProof_406 (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) :
    (mvPolynomialInProof_234 (η := P.η) n).IsWeightedHomogeneous P.expBound (4 ^ g) := by
  unfold mvPolynomialInProof_234
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.expBound) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.CardCarrier ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.expBound (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, cardEqPow_2, smul_eq_mul, mul_one] at h
  exact h

theorem aevalCardCarrier_3 (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) :
    aeval P.cardCarrier (mvPolynomialInProof_216 (η := P.η) σ) =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1 := by
  simp [mvPolynomialInProof_216, expInProof_16, cardCarrier, algebraMapExp, map_prod]

theorem aevalCardCarrier (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) :
    aeval P.cardCarrier (mvPolynomialInProof_234 (η := P.η) n) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n) := by
  simp only [mvPolynomialInProof_234, subalgebraOpens_6, map_sum, map_mul, aevalCardCarrier_3, eq_intCast, map_intCast]

theorem weightedHomogeneousComponentMem {G : MvPolynomial P.CardCarrier ℤ} (hG : G ∈ P.idealIdentity_3) (m : ℕ) :
    weightedHomogeneousComponent P.expBound m G ∈ P.idealIdentity_3 := by
  exact RingHom.mem_ker.2 (aevalEqZero_25 P.expBoundCardCarrier_2 (RingHom.mem_ker.1 hG) m)

theorem aevalCardCarrier_2 {G : MvPolynomial P.CardCarrier ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.expBound d) : SubalgebraOpensAlgebraMapCondition d (aeval P.cardCarrier G) := by
  exact _root_.Arithmetic.AbelianHeights.aevalCardCarrier_2 P.expBoundCardCarrier_2 hG

theorem totalDegreeEqAeval_3 {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.CardCarrier ℤ), 0 < n ∧
      aeval P.cardCarrier G = n * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F := by
  have hmem : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F ∈ P.ring :=
    P.hAdjoinBound (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.aevalIdentity_780 Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem isWeightedHomogeneousEqAlgebraMap {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) {d : ℕ}
    (hd : MatrixOpensCondition d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.CardCarrier ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.expBound d ∧
      aeval P.cardCarrier G = n * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F := by
  obtain ⟨n, G, hn, e⟩ := P.totalDegreeEqAeval_3 hF
  refine ⟨n, weightedHomogeneousComponent P.expBound d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F
  let s := insert d (Finset.range (weightedTotalDegree P.expBound G + 1))
  let x : ℕ → FractionRingSubalgebraOpensCarrier g := fun m => aeval P.cardCarrier (weightedHomogeneousComponent P.expBound m G) +
    if m = d then ((-1 : ℤ) : FractionRingSubalgebraOpensCarrier g) * (((n : ℤ) : FractionRingSubalgebraOpensCarrier g) * y) else 0
  have hx : ∀ m ∈ s, SubalgebraOpensAlgebraMapCondition m (x m) := by
    intro m _
    have hc := P.aevalCardCarrier_2
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.expBound) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((algebraMapSubalgebraOpens_3 hd).subalgebraOpens_17 n).subalgebraOpens_17 (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.expBound m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.expBound m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have hzeroImpl : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := SubalgebraOpensAlgebraMapCondition.valueEqZero_56 hx hzeroImpl d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem aevalMembership_3 (G : MvPolynomial P.CardCarrier ℤ) : aeval P.cardCarrier G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem aevalMemIsIntegral (G : MvPolynomial P.CardCarrier ℤ) :
    aeval P.cardCarrier G ∈ subfieldInProof_29 g M ∧ IsIntegral (subalgebraInProof_38 g M) (aeval P.cardCarrier G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.cardCarrierMembership i)
  · suffices h : aeval P.cardCarrier G ∈ integralClosure (subalgebraInProof_38 g M) (FractionRingSubalgebraOpensCarrier g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.isIntegralCardCarrier i)

end GenRootAlgebraMapWeightedData

end Arithmetic.AbelianHeights
