module
public import P.BoxTileEstimates.TiledBoxFamilies.BoxZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) {N Q : σ → ℕ}

private theorem rangeLeNatAbs (n : ℕ) (c : ℤ) :
    ((Finset.range n).filter (fun k : ℕ => (k : ℤ) + c < 0 ∨ (n : ℤ) ≤ k + c)).card ≤ c.natAbs := by
  rcases le_or_gt 0 c with hc | hc
  · have hca : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
    calc _ ≤ (Finset.Ico (n - c.natAbs) n).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_Ico]
          omega
      _ ≤ c.natAbs := by simp; omega
  · have hca : (c.natAbs : ℤ) = -c := by rw [Int.ofNat_natAbs_of_nonpos hc.le]
    calc _ ≤ (Finset.range c.natAbs).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_range]
          omega
      _ = c.natAbs := Finset.card_range _

private theorem zModEqRange_2 (n : ℕ) [NeZero n] (f : ℕ → ℕ) :
    ∑ a : ZMod n, f a.val = ∑ k ∈ Finset.range n, f k := by
  obtain _ | k := n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range (fun i => f i) (k + 1)

private theorem univFilter_3 (n m : ℕ) [NeZero n] [NeZero m] (u : ℤ) :
    (Finset.univ.filter (fun p : ZMod n × ZMod m =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (n : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ)))).card ≤
      m * (u.natAbs * m) := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc _ ≤ ∑ _b : ZMod m, u.natAbs * m := by
        apply Finset.sum_le_sum
        intro b _
        have h1 := zModEqRange_2 n (fun k => if ((k : ℤ) + u * (b.val : ℤ) < 0 ∨
          (n : ℤ) ≤ (k : ℤ) + u * (b.val : ℤ)) then 1 else 0)
        rw [h1, ← Finset.card_filter]
        refine (rangeLeNatAbs n _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (ZMod.val_lt b).le
    _ = m * (u.natAbs * m) := by simp [ZMod.card]


theorem injectiveBoxLe [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] (u : ℤ) {Z : MixedSampleSpace → Box N} (hZImpl : IsUniformLocal Z)
    {CoprimeSupportSupMatrixToEData : ℝ} (hJImpl : 0 < CoprimeSupportSupMatrixToEData) (hMatrixBound : ArtinLSeriesCondition_2 e N (|u| * CoprimeSupportSupMatrixToEData) 1) (π : Pl) :
    eventProbability (fun o => artinLSeries_24 e u (Z o) π = true) ≤ 1 / CoprimeSupportSupMatrixToEData := by
  classical
  have hab : e.up π ≠ e.lo π := by
    intro h
    have := e.injective h
    simp at this
  let f : Box N →+ ZMod (N (e.up π)) × ZMod (N (e.lo π)) :=
    { toFun := fun z => (z (e.up π), z (e.lo π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨Pi.single (e.up π) x + Pi.single (e.lo π) y, ?_⟩
    simp [f, hab, hab.symm]
  have hU : IsUniformLocal (fun o => f (Z o)) := hZImpl.comp (cardEqFintypeCardCardSubtype f hf)
  have hpr : eventProbability (fun o => artinLSeries_24 e u (Z o) π = true) = eventProbability (fun o => (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))) (f (Z o))) :=
    ExportDependsOnTheory.propextSubmoduleEq fun o => by simp [artinLSeries_24, f]
  rw [hpr]
  refine (le_of_eq (ExportDependsOnTheory.filterIdentityUnivGt hU (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))))).trans ?_
  rw [ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  have hcard := univFilter_3 (N (e.up π)) (N (e.lo π)) u
  have hn : (0 : ℝ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hg := hMatrixBound π
  have hu : ((|u| : ℤ) : ℝ) = (u.natAbs : ℝ) := (Nat.cast_natAbs u).symm
  rw [hu, mul_one] at hg
  rw [Fintype.card_prod, ZMod.card, ZMod.card, div_le_div_iff₀ (by rw [Nat.cast_mul]; exact mul_pos hn hm) hJImpl]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Finset.filter_congr_decidable]
  push_cast at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_right hc hJImpl.le, mul_le_mul_of_nonneg_left hg hm.le]

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory
