import Mathlib
import P.ClassFieldTheory.LocalNormIndex.SubgroupAdicCompletion2

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

namespace PrimesOverFinitePrimesOverTheory

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

private lemma mulEqAdd_88 (a b : ℤ) : withZeroMultiplicative_2 a * withZeroMultiplicative_2 b = withZeroMultiplicative_2 (a + b) := by
  unfold withZeroMultiplicative_2
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private lemma unfoldWithZeroLe_3 {a b : ℤ} (h : b ≤ a) : withZeroMultiplicative_2 a ≤ withZeroMultiplicative_2 b := by
  unfold withZeroMultiplicative_2
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (neg_le_neg h))

private lemma xBound_31 (x : WithZero (Multiplicative ℤ)) :
    ∃ e : ℕ, x ≤ withZeroMultiplicative_2 (-(e : ℤ)) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨(Multiplicative.toAdd g).toNat, ?_⟩
    unfold withZeroMultiplicative_2
    rw [neg_neg]
    refine WithZero.coe_le_coe.mpr ?_
    rw [← Multiplicative.toAdd_le, toAdd_ofAdd]
    exact Int.self_le_toNat _

private lemma existsXBoundSingleLeSum {J : Type} [Fintype J]
    (f : J → WithZero (Multiplicative ℤ)) : ∃ e : ℕ, ∀ j, f j ≤ withZeroMultiplicative_2 (-(e : ℤ)) := by
  choose g hg using fun j => xBound_31 (f j)
  refine ⟨∑ j, g j, fun j => (hg j).trans (unfoldWithZeroLe_3 ?_)⟩
  have h := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact neg_le_neg (by exact_mod_cast h)

private lemma valuationBound_100 {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (y : 𝓞 M) (i : ι), v.valuation K (b.repr (y : M) i) ≤ withZeroMultiplicative_2 (-(e : ℤ)) := by
  obtain ⟨e, he⟩ := existsXBoundSingleLeSum
    (fun p : Module.Free.ChooseBasisIndex ℤ (𝓞 M) × ι =>
      v.valuation K (b.repr ((RingOfIntegers.basis M p.1 : 𝓞 M) : M) p.2))
  refine ⟨e, fun y i => ?_⟩
  have hy : (y : M) = ∑ l, (RingOfIntegers.basis M).repr y l •
      ((RingOfIntegers.basis M l : 𝓞 M) : M) := by
    conv_lhs => rw [← (RingOfIntegers.basis M).sum_repr y]
    push_cast
    rfl
  rw [hy, map_sum, Finsupp.finsetSum_apply]
  refine Valuation.map_sum_le _ (fun l _ => ?_)
  rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Valuation.map_mul]
  have hc : v.valuation K (((RingOfIntegers.basis M).repr y l : ℤ) : K) ≤ 1 := by
    have h := v.valuation_le_one (K := K) (((RingOfIntegers.basis M).repr y l : ℤ) : 𝓞 K)
    exact_mod_cast h
  calc _ ≤ 1 * withZeroMultiplicative_2 (-(e : ℤ)) := mul_le_mul' hc (he (l, i))
    _ = _ := one_mul _

theorem idealLeSub {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (n : ℕ) (w : 𝓞 M), w ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) (v.asIdeal ^ n) →
      ∀ i, v.valuation K (b.repr (w : M) i) ≤ withZeroMultiplicative_2 ((n : ℤ) - e) := by
  obtain ⟨e, he⟩ := valuationBound_100 b v
  refine ⟨e, fun n w hw i => ?_⟩
  have hw' : w ∈ (v.asIdeal ^ n) • (⊤ : Submodule (𝓞 K) (𝓞 M)) := by
    rw [Ideal.smul_top_eq_map]
    exact hw
  refine Submodule.smul_induction_on
    (p := fun x : 𝓞 M => v.valuation K (b.repr (x : M) i) ≤ withZeroMultiplicative_2 ((n : ℤ) - e)) hw' ?_ ?_
  · intro r hr x _
    have hcoe : ((r • x : 𝓞 M) : M) = (algebraMap (𝓞 K) K r) • (x : M) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
    show v.valuation K (b.repr ((r • x : 𝓞 M) : M) i) ≤ withZeroMultiplicative_2 ((n : ℤ) - e)
    rw [hcoe, map_smul, Finsupp.smul_apply, smul_eq_mul, Valuation.map_mul,
      v.valuation_of_algebraMap]
    have hr' : v.intValuation r ≤ withZeroMultiplicative_2 (n : ℤ) :=
      (v.intValuation_le_pow_iff_mem r n).mpr hr
    calc _ ≤ withZeroMultiplicative_2 (n : ℤ) * withZeroMultiplicative_2 (-(e : ℤ)) := mul_le_mul' hr' (he x i)
      _ = _ := by rw [mulEqAdd_88, sub_eq_add_neg]
  · intro x y hx hy
    show v.valuation K (b.repr ((x + y : 𝓞 M) : M) i) ≤ withZeroMultiplicative_2 ((n : ℤ) - e)
    push_cast
    rw [map_add, Finsupp.add_apply]
    exact Valuation.map_add_le _ hx hy

end PrimesOverFinitePrimesOverTheory

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
