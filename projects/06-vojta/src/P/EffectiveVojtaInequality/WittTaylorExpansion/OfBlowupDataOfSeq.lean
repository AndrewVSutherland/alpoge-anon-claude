module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition

@[expose] public section

namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.V.FinitePlaceCoreTheory
open Fintype (card)

namespace LiftPrimeCondition

def ofBlowupDataOfSeq {Φ B : Type} {s : ℕ} (x : B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) : FrameTopSideSideData Φ B s :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

def univPiFinset_4 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) : Finset (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(g : ℤ)) g) ×ˢ
    Finset.range (g + 1) ×ˢ Finset.range (g + 1)

theorem ofBlowupDataOfSeq_3 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    {κ : FrameTopSideSideData Φ B s | NatAbsCondition g κ} ⊆ ofBlowupDataOfSeq '' (univPiFinset_4 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)) := by
  intro κ hκ
  obtain ⟨he, hN⟩ := hκ
  refine ⟨(κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N), ?_, rfl⟩
  simp only [univPiFinset_4, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, Finset.coe_range,
    Set.mem_Iio, Fintype.coe_piFinset, Set.mem_pi, Finset.coe_Icc, Set.mem_Icc, true_and]
  refine ⟨fun i _ => ?_, by omega, by omega⟩
  have := he i
  omega

theorem boxEqCard (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    (univPiFinset_4 Φ B s g).card = card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) := by
  have hI : (Finset.Icc (-(g : ℤ)) g).card = 2 * g + 1 := by
    rw [Int.card_Icc]; omega
  simp [univPiFinset_4, Finset.card_product, Fintype.card_piFinset, hI]

theorem cardLePow_67 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) (h : s + card Φ + card B ≤ g) :
    (univPiFinset_4 Φ B s g).card ≤ (g + 2) ^ (2 * g + 5) := by
  rw [boxEqCard]
  have h1 : 2 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : (2 * g + 1) ^ s ≤ (g + 2) ^ (2 * g) := by
    calc (2 * g + 1) ^ s ≤ ((g + 2) ^ 2) ^ s := Nat.pow_le_pow_left h1 s
      _ = (g + 2) ^ (2 * s) := by rw [← pow_mul, mul_comm]
      _ ≤ (g + 2) ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
  calc card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1)))))
      ≤ (g + 2) * ((g + 2) * ((g + 2) * ((g + 2) ^ (2 * g) * ((g + 2) * (g + 2))))) := by
        gcongr <;> omega
    _ = (g + 2) ^ (2 * g + 5) := by ring

theorem addBound_9 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem powBoundInProof_1242 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : (g + 2) ^ (2 * g + 5) ≤ G (G g) := by
  have hc : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h1 : 2 * g + 5 ≤ G g + 2 := by nlinarith
  have h2 : g + 2 ≤ G g + 2 := by nlinarith
  calc (g + 2) ^ (2 * g + 5) ≤ (g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h1
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h2 _
    _ ≤ G (G g) := hG.2 (G g)

theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (addBound_9 hG _)

theorem powBoundInProof_1457 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : G (G g) ≤ G^[99] g := by
  have h : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  rw [h]
  exact bLePow hG 97 _

end LiftPrimeCondition

open LiftPrimeCondition in
theorem rangeInclusionRange : LiftPrimeCondition := by
  intro G G' hL Φ B _ _ s g h
  have hsub := ofBlowupDataOfSeq_3 Φ B s g
  have hfin := (univPiFinset_4 Φ B s g).finite_toSet.image ofBlowupDataOfSeq
  refine ⟨hfin.subset hsub, ?_⟩
  calc {κ : FrameTopSideSideData Φ B s | NatAbsCondition g κ}.ncard
      ≤ (ofBlowupDataOfSeq '' (univPiFinset_4 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (univPiFinset_4 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = (univPiFinset_4 Φ B s g).card := Set.ncard_coe_finset _
    _ ≤ (g + 2) ^ (2 * g + 5) := cardLePow_67 Φ B s g h
    _ ≤ G (G g) := powBoundInProof_1242 hL.1 g
    _ ≤ G^[99] g := powBoundInProof_1457 hL.1 g
    _ ≤ G' g := hL.2 g

end Arithmetic.V.EffectiveForm.ModelProximityRelations
