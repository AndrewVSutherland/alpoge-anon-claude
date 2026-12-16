module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.ProdSubtypeFstEquivSubtypeProdFunTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

theorem univFilter_68 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] (i : σ) (s : Finset (ZMod n)) :
    (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card * n = s.card * Fintype.card (σ → ZMod n) := by
  have h1 : (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card =
      s.card * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.funSplitAt i (ZMod n)).subtypeEquiv (p := fun a => a i ∈ s)
        (q := fun p => p.1 ∈ s) (fun a => Iff.rfl)),
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => x ∈ s)), Fintype.card_prod]
    simp
  have h2 : Fintype.card (σ → ZMod n) = n * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ZMod n)), Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

theorem univLeV_2 {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_coe] at hx
          have := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
          omega
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem zModElimEq {σ : Type} {Q elimInProof_9 q₂ : ℕ} [NeZero Q] [NeZero elimInProof_9] [NeZero q₂]
    (x : σ → ZMod Q) (a : σ → ZMod elimInProof_9) (b : σ → ZMod q₂) (h : ∀ i, (a i).val + (b i).val < elimInProof_9) :
    zMod_2 (zMod_2 x a) b = zMod_2 x (zMod_2 a b) := by
  funext i
  have hi := h i
  have hbv : (((b i).val : ℕ) : ZMod elimInProof_9).val = (b i).val := ZMod.val_cast_of_lt (by omega)
  simp only [zMod_2]
  rw [ZMod.val_add, hbv, Nat.mod_eq_of_lt hi]
  push_cast
  ring

theorem univLeCard_20 {σ : Type} [Fintype σ] [DecidableEq σ] {Q elimInProof_9 q₂ : ℕ} [NeZero Q] [NeZero elimInProof_9] [NeZero q₂] {t : ℝ}
    (ht : (q₂ : ℝ) ≤ t * elimInProof_9) :
    ((Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
        (BoxShearEstimates.Box fun _ : σ => q₂) => zMod_2 (zMod_2 p.1 p.2.1) p.2.2 ≠ zMod_2 p.1 (zMod_2 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * t) * (Fintype.card (BoxShearEstimates.Box fun _ : σ => Q) * Fintype.card (BoxShearEstimates.Box fun _ : σ => elimInProof_9) *
        Fintype.card (BoxShearEstimates.Box fun _ : σ => q₂)) := by
  set MvPolynomialAlgebraicNumbers_2 := Fintype.card (BoxShearEstimates.Box fun _ : σ => Q)
  set mvPolynomialInProof_1028 := Fintype.card (BoxShearEstimates.Box fun _ : σ => elimInProof_9)
  set N2 := Fintype.card (BoxShearEstimates.Box fun _ : σ => q₂)
  have coeffReverse : ∀ i : σ, (Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
      (BoxShearEstimates.Box fun _ : σ => q₂) => elimInProof_9 ≤ (p.2.1 i).val + (p.2.2 i).val).card * elimInProof_9 ≤ q₂ * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2) := by
    intro i
    have hinner : ∀ b : BoxShearEstimates.Box fun _ : σ => q₂,
        (Finset.univ.filter fun a : BoxShearEstimates.Box (fun _ : σ => elimInProof_9) => elimInProof_9 ≤ (a i).val + (b i).val).card * elimInProof_9 ≤
          q₂ * mvPolynomialInProof_1028 := by
      intro b
      have hs := univLeV_2 (n := elimInProof_9) (b i).val
      have hb : (b i).val < q₂ := ZMod.val_lt _
      have h1 := univFilter_68 (σ := σ) (n := elimInProof_9) i (Finset.univ.filter fun x : ZMod elimInProof_9 => elimInProof_9 ≤ x.val + (b i).val)
      have heq : (Finset.univ.filter fun a : BoxShearEstimates.Box (fun _ : σ => elimInProof_9) => elimInProof_9 ≤ (a i).val + (b i).val) =
          Finset.univ.filter fun a : σ → ZMod elimInProof_9 =>
            a i ∈ Finset.univ.filter fun x : ZMod elimInProof_9 => elimInProof_9 ≤ x.val + (b i).val := by
        ext a
        simp
      rw [heq, h1]
      exact Nat.mul_le_mul_right _ (hs.trans hb.le)
    have hprodImpl : (Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
        (BoxShearEstimates.Box fun _ : σ => q₂) => elimInProof_9 ≤ (p.2.1 i).val + (p.2.2 i).val) =
        (Finset.univ : Finset (BoxShearEstimates.Box fun _ : σ => Q)) ×ˢ
          (Finset.univ.filter fun r : (BoxShearEstimates.Box fun _ : σ => elimInProof_9) × (BoxShearEstimates.Box fun _ : σ => q₂) =>
            elimInProof_9 ≤ (r.1 i).val + (r.2 i).val) := by
      ext p
      simp
    have hsum : (Finset.univ.filter fun r : (BoxShearEstimates.Box fun _ : σ => elimInProof_9) × (BoxShearEstimates.Box fun _ : σ => q₂) =>
        elimInProof_9 ≤ (r.1 i).val + (r.2 i).val).card =
        ∑ b : BoxShearEstimates.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : BoxShearEstimates.Box (fun _ : σ => elimInProof_9) => elimInProof_9 ≤ (a i).val + (b i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    rw [hprodImpl, Finset.card_product, Finset.card_univ, hsum, mul_assoc, Finset.sum_mul]
    calc MvPolynomialAlgebraicNumbers_2 * ∑ b : BoxShearEstimates.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : BoxShearEstimates.Box (fun _ : σ => elimInProof_9) => elimInProof_9 ≤ (a i).val + (b i).val).card * elimInProof_9 ≤
        MvPolynomialAlgebraicNumbers_2 * ∑ _b : BoxShearEstimates.Box (fun _ : σ => q₂), q₂ * mvPolynomialInProof_1028 :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hinner b)
      _ = q₂ * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
  have hsub : (Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
      (BoxShearEstimates.Box fun _ : σ => q₂) => zMod_2 (zMod_2 p.1 p.2.1) p.2.2 ≠ zMod_2 p.1 (zMod_2 p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun i : σ => Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) ×
        (BoxShearEstimates.Box fun _ : σ => elimInProof_9) × (BoxShearEstimates.Box fun _ : σ => q₂) => elimInProof_9 ≤ (p.2.1 i).val + (p.2.2 i).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra hNeInProof
    push_neg at hNeInProof
    exact hp (zModElimEq p.1 p.2.1 p.2.2 hNeInProof)
  have hQMembership_3 : (0 : ℝ) < elimInProof_9 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne elimInProof_9)
  have hN : (0 : ℝ) ≤ (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2 : ℕ) := Nat.cast_nonneg _
  have hWr : ∀ i : σ, ((Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
      (BoxShearEstimates.Box fun _ : σ => q₂) => elimInProof_9 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℝ) ≤
        t * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2 : ℕ) := by
    intro i
    have h := coeffReverse i
    have hr : (((Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
        (BoxShearEstimates.Box fun _ : σ => q₂) => elimInProof_9 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) * elimInProof_9 ≤
          (q₂ : ℝ) * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2 : ℕ) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ hQMembership_3
    calc _ ≤ (q₂ : ℝ) * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2 : ℕ) := hr
      _ ≤ (t * elimInProof_9) * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2 : ℕ) := mul_le_mul_of_nonneg_right ht hN
      _ = t * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2 : ℕ) * elimInProof_9 := by ring
  calc ((Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
        (BoxShearEstimates.Box fun _ : σ => q₂) => zMod_2 (zMod_2 p.1 p.2.1) p.2.2 ≠ zMod_2 p.1 (zMod_2 p.2.1 p.2.2)).card : ℝ)
      ≤ ((∑ i : σ, (Finset.univ.filter fun p : (BoxShearEstimates.Box fun _ : σ => Q) × (BoxShearEstimates.Box fun _ : σ => elimInProof_9) ×
          (BoxShearEstimates.Box fun _ : σ => q₂) => elimInProof_9 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : σ, t * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2 : ℕ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => by exact_mod_cast hWr i
    _ = (Fintype.card σ * t) * (MvPolynomialAlgebraicNumbers_2 * mvPolynomialInProof_1028 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end ArtinLSeries.CutOutInWeightImpl.ProdSubtypeFstEquivSubtypeProdFunTheory
