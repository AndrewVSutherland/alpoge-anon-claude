module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

namespace ArithmeticVariantsCondition_80

theorem sumLeLog (bGt : NumberFieldMaxCondition) {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (y : ι → 𝓞 F)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ i ∈ s, varLocalHeight (y i) ≤ B) : varLocalHeight (∑ i ∈ s, y i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, intLogHeight, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have haddImpl := ((bGt F).2 (y a) (∑ i ∈ s, y i)).2.1
    have hya := hy a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have hmax : max (varLocalHeight (y a)) (varLocalHeight (∑ i ∈ s, y i)) ≤ B + s.card := max_le_iff.2 ⟨by linarith, hs⟩
    push_cast
    linarith

theorem rangeIdentity_14 {R φ : Type} [CommRing R] [Fintype φ] {L₀ x : R} {L : φ → R}
    (hx : x ∈ Ideal.span (insert L₀ (Set.range L))) : ∃ (a : φ → R) (b : R), x = ∑ f, a f * L f + b * L₀ := by
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨a, b, add_comm _ _⟩

theorem xDvdNorm_2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h

end ArithmeticVariantsCondition_80

open ArithmeticVariantsCondition_80 in
theorem bGtResidue_2 : ArithmeticVariantsCondition_80 := by
  intro bGt residue d φ _
  obtain ⟨C, hC⟩ := residue d
  refine ⟨2 * (d : ℝ) + max C 0 + Fintype.card φ + 3, ?_⟩
  intro F _ _ hd L₀ L x H hnGe realInProof_52 maxLeIff logDiscr_22 hxH hx
  have hD1 : 1 ≤ logDiscr F := (bGt F).1
  have hH : 1 ≤ H := hD1.trans realInProof_52
  obtain ⟨a, b, hab⟩ := rangeIdentity_14 hx
  have hm : Algebra.norm ℤ L₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 hnGe
  obtain ⟨c, hc⟩ := xDvdNorm_2 L₀
  choose r hr using fun f => hC F hd (a f) (Algebra.norm ℤ L₀) hm
  choose h hh using fun f => (hr f).1
  have ha : ∀ f, a f = r f + L₀ * c * h f := fun f => by
    rw [← hc, ← hh f]
    ring
  have hsum : ∑ f, L₀ * c * h f * L f = c * (∑ f, h f * L f) * L₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have heq : x = ∑ f, r f * L f + (b + c * ∑ f, h f * L f) * L₀ := by
    rw [hab]
    simp only [ha, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ring
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hC0Impl : 0 ≤ max C 0 := le_max_right _ _
  have hcard : (0 : ℝ) ≤ Fintype.card φ := Nat.cast_nonneg _
  have hlpImpl : intLogHeight (Algebra.norm ℤ L₀) ≤ d * H := by
    have := ((bGt F).2 L₀ 0).2.2.2.2.2.2.1
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left maxLeIff hd0Impl)
  have hCD : C * logDiscr F ≤ max C 0 * H :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans (mul_le_mul_of_nonneg_left realInProof_52 hC0Impl)
  have hr' : ∀ f, varLocalHeight (r f) ≤ (d + max C 0) * H := fun f => by
    have := (hr f).2
    nlinarith
  have hK : (d + max C 0) * H ≤ (2 * (d : ℝ) + max C 0 + Fintype.card φ + 3) * H := by
    nlinarith
  refine ⟨r, b + c * ∑ f, h f * L f, heq, fun f => (hr' f).trans hK, ?_⟩
  set μ := b + c * ∑ f, h f * L f
  have hμ : μ * L₀ = x + -∑ f, r f * L f := by
    rw [heq]
    ring
  have htermImpl : ∀ f ∈ Finset.univ, varLocalHeight (r f * L f) ≤ (d + max C 0 + 1) * H := fun f _ => by
    have := ((bGt F).2 (r f) (L f)).1
    have := hr' f
    have := logDiscr_22 f
    nlinarith
  have hS := sumLeLog bGt Finset.univ (fun f => r f * L f) (by nlinarith) htermImpl
  rw [Finset.card_univ] at hS
  have hneg := ((bGt F).2 (∑ f, r f * L f) 0).2.2.1
  have haddImpl := ((bGt F).2 x (-∑ f, r f * L f)).2.1
  have hdivImpl := ((bGt F).2 μ L₀).2.2.2.2.1 hnGe
  have hValueNonneg_87 := ((bGt F).2 L₀ 0).2.2.2.1
  rw [hd] at hdivImpl
  rw [hμ] at hdivImpl
  have hmax : max (varLocalHeight x) (varLocalHeight (-∑ f, r f * L f)) ≤ (d + max C 0 + 1) * H + Fintype.card φ :=
    max_le_iff.2 ⟨by nlinarith, by linarith⟩
  have algebraMapInProof_150 : ((d : ℝ) - 1) * varLocalHeight L₀ ≤ d * H := by nlinarith
  nlinarith

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
