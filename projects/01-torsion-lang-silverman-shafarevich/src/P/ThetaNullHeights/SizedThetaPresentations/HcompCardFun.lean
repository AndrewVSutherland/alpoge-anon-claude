module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

theorem LevelSizedElimConeData.mvPolynomialMemIdealIdentity {G : ℕ → ℕ} (hG : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M} {s : ℕ}
    (hP : LevelSizedElimConeData P s) : ∃ f : Fin (G s) → MvPolynomial P.CardCarrier ℤ,
      (∀ j, f j ∈ P.idealIdentity_3 ∧ Bounded (G s) (f j)) ∧
        ∀ F ∈ P.idealIdentity_3, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f) := by
  obtain ⟨τ, _, y, h, hcard, hι, hw⟩ := hP.sized
  have hfam : (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y h).FamImpl s fun l => fractionRingSubalgebraOpens g (P.cardCarrier l) := by
    refine ⟨hcard, ?_, fun l => hw (Sum.inl l)⟩
    rw [Fintype.card_sum] at hι
    exact le_trans (Nat.le_add_right _ _) hι
  obtain ⟨f, hf, hspanImpl⟩ := hG.2.2.1 (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y h) s P.CardCarrier (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) hfam
  have hcomp : ∀ F : MvPolynomial P.CardCarrier ℤ,
      aeval (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) F = fractionRingSubalgebraOpens g (aeval P.cardCarrier F) := by
    intro F
    exact (comp_aeval_apply P.cardCarrier (fractionRingSubalgebraOpens g).toIntAlgHom F).symm
  have hrel : evalEqZero_4 (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) = P.idealIdentity_3 := by
    ext F
    rw [RingHom.mem_ker, GenRootAlgebraMapWeightedData.idealIdentity_3, RingHom.mem_ker]
    rw [hcomp]
    exact map_eq_zero_iff _ (fractionRingSubalgebraOpens g).injective
  rw [hrel] at hf hspanImpl
  exact ⟨f, hf, hspanImpl⟩

theorem mvPolynomialInProof_488 {η : Type} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) :
    (mvPolynomialInProof_216 (η := η) σ).totalDegree ≤ 4 ^ g := by
  unfold mvPolynomialInProof_216
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_of_eq ?_
  calc ∑ i : CharZeroDerivationRankGermData g 2, (X (Sum.inl (σ i)) : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ η) ℤ).totalDegree
      = ∑ _i : CharZeroDerivationRankGermData g 2, 1 := by simp [totalDegree_X]
    _ = 4 ^ g := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, CharZeroDerivationRankGermData,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
      norm_num

private theorem powBoundInProof_468 (n : ℕ) : 4 ^ n * (2 * n + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by nlinarith)

theorem cardBound_59 {G : ℕ → ℕ} (hG : ValuationCondition G) {s : ℕ} (hs : g ≤ s) : 4 ^ g ≤ G s := by
  have h := powBoundInProof_468 s
  calc 4 ^ g ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ 4 ^ s * (2 * s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (s + 2) ^ (s + 2) := h
    _ ≤ G s := hG.2 s

theorem cardInProof_80 {G : ℕ → ℕ} (hG : ValuationCondition G) {s : ℕ} (hs : g + M ≤ s) :
    card (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) ≤ G (G s) := by
  set B := G s
  have hB : (s + 2) ^ (s + 2) ≤ B := hG.2 s
  have hsB : s ≤ B := le_trans (le_trans (Nat.le_add_right s 2) (Nat.le_self_pow (by omega) _)) hB
  have he : 2 * g * 4 ^ g ≤ B + 2 := by
    have h1 : 2 * g * 4 ^ g ≤ 4 ^ s * (2 * s + 1) := by
      calc 2 * g * 4 ^ g ≤ (2 * s + 1) * 4 ^ s :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ s * (2 * s + 1) := mul_comm _ _
    have := powBoundInProof_468 s
    omega
  have hcard : card (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) = M ^ (2 * g * 4 ^ g) := by
    simp only [CharZeroDerivationRankGermData, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    rw [← pow_two, ← pow_mul, ← pow_mul]
    ring_nf
  rw [hcard]
  calc M ^ (2 * g * 4 ^ g) ≤ (B + 2) ^ (2 * g * 4 ^ g) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G B := hG.2 B

end Arithmetic.AbelianHeights.SizedThetaPresentations
