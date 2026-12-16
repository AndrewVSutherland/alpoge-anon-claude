module

public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesCutOutInWeight
public import P.ResidueBoxFamilies.ProductApproximation.Matrix
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HPosNonposIffEqZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData ArtinLSeries.CutOutInWeightImpl.PermCondition

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem rangeIff_21 {p : ℕ → Prop} [DecidablePred p] {r : ℕ} (hp : ∀ a b, a ≤ b → p b → p a)
    (hr : ∀ ν, r ≤ ν → ¬ p ν) (ν : ℕ) : p ν ↔ ν < ((Finset.range r).filter p).card := by
  have hex : ∃ m, ¬ p m := ⟨r, hr r le_rfl⟩
  obtain ⟨m, key, hMLeR_2⟩ : ∃ m, (∀ n, p n ↔ n < m) ∧ m ≤ r := by
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hn => not_not.mp (Nat.find_min hex hn)⟩,
      Nat.find_min' hex (hr r le_rfl)⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_spec hex (hp _ _ hlt hn)
  have hS : (Finset.range r).filter p = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [hS, Finset.card_range, key]

theorem matrixLtSuccIff {h₀ : ℕ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (artinLSeriesCutOutInWeight β r + 1))
    (lv : Fin (2 ^ h₀)) :
    matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      MatrixInProof.matrixInProof_42 (fun k => rangeFilter_13 η β r h₀ (l, lv) k - i) := by
  have hl : (l : ℕ) ≤ artinLSeriesCutOutInWeight β r := Nat.lt_succ_iff.mp l.isLt
  have hok := idealLog hN hl
  rw [idealIdentity_52 hN.h_pos] at hok
  funext j k
  have key := rangeIff_21
    (p := fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (l : ℕ) ν k) (r := r)
    (fun a b hab hb => le_trans hb (mul_le_mul_of_nonneg_left (hok.1 k hab) zero_le))
    (fun ν hν hp => by
      have h0 := hok.2.2.1 ν k hν
      simp only [h0, mul_zero, nonpos_iff_eq_zero] at hp
      exact (by positivity : ((lv : ℕ) : ℝ≥0) + 1 ≠ 0) hp)
    ((i : ℕ) + j)
  have hd : rangeFilter_13 η β r h₀ (l, lv) k =
      ((Finset.range r).filter fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (l : ℕ) ν k).card := by
    unfold rangeFilter_13
    congr 1
  have e : (((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * idealInProof_3 1 η β r (l : ℕ) ((i : ℕ) + j) k) ↔
      j < rangeFilter_13 η β r h₀ (l, lv) k - i := by
    rw [hd]
    exact key.trans (by omega)
  rw [← idealIdentity_52 hN.h_pos] at e
  simp only [matrixInProof_171, matrixInProof_167, MatrixInProof.matrixInProof_42]
  exact if_congr e rfl rfl

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.HPosNonposIffEqZeroTheory
