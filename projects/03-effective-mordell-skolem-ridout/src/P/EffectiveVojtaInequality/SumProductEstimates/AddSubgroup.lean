module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SubringOrderCondition
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

theorem valuationEqWithZero : valuationIdentity q (0 : K) = 0 := by
  simp [valuationIdentity]

theorem valuationIdentityIdentity_6 (x : K) : valuationIdentity q (-x) = valuationIdentity q x := by
  simp [valuationIdentity, Valuation.map_neg]

theorem valuationIdentityIdentity_63 (x y : K) : valuationIdentity q (x - y) = valuationIdentity q (y - x) := by
  rw [← neg_sub, valuationIdentityIdentity_6]

theorem orderIdentity_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuationIdentity q (x * y) = valuationIdentity q x + valuationIdentity q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [valuationIdentity, map_mul, WithZero.log_mul hx' hy']
  ring

theorem orderIdentity (x : K) : valuationIdentity q x⁻¹ = -valuationIdentity q x := by
  simp [valuationIdentity, map_inv₀, WithZero.log_inv]

theorem valuationIdentityIdentity_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuationIdentity q (x / y) = valuationIdentity q x - valuationIdentity q y := by
  rw [div_eq_mul_inv, orderIdentity_2 q hx (inv_ne_zero hy), orderIdentity]
  ring

theorem minLeValuationIdentity {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valuationIdentity q x) (valuationIdentity q y) ≤ valuationIdentity q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [valuationIdentity]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)

def addSubgroupInProof_16 (n : ℤ) : AddSubgroup K where
  carrier := {x | x = 0 ∨ n ≤ valuationIdentity q x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    rcases hx with hx | hx
    · subst hx
      rcases hy with hy | hy
      · simp [hy] at hxy
      · simpa using hy
    rcases hy with hy | hy
    · subst hy
      simpa using hx
    by_cases hx0 : x = 0
    · subst hx0
      simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hx
    exact (le_min hx hy).trans (minLeValuationIdentity q hx0 hy0 hxy)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by rw [valuationIdentityIdentity_6]; exact hx)

theorem addSubgroupIffValuationIdentity {n : ℤ} {x : K} : x ∈ addSubgroupInProof_16 q n ↔ x = 0 ∨ n ≤ valuationIdentity q x := Iff.rfl

theorem addSubgroupBound {n n' : ℤ} (h : n ≤ n') : addSubgroupInProof_16 q n' ≤ addSubgroupInProof_16 q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem mulMemAddSubgroup {n : ℤ} {x c : K} (hx : x ∈ addSubgroupInProof_16 q n) (hc : c ≠ 0) :
    x * c ∈ addSubgroupInProof_16 q (n + valuationIdentity q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [orderIdentity_2 q hx0 hc]; omega)

theorem addSubgroupIdentity_5 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : existsPresheafStalk P n x q = {y | y - x ∈ addSubgroupInProof_16 q (n q)} := by
  ext y
  simp [existsPresheafStalk, hq, addSubgroupIffValuationIdentity, sub_eq_zero]

theorem addSubgroupIff_5 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : existsPresheafStalk P n x q = existsPresheafStalk P n y q ↔ x - y ∈ addSubgroupInProof_16 q (n q) := by
  rw [addSubgroupIdentity_5 q n x hq, addSubgroupIdentity_5 q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ addSubgroupInProof_16 q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (addSubgroupInProof_16 q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (addSubgroupInProof_16 q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem valuationIdentityBound_10 {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ valuationIdentity q (c₁ - c₀)) : k - valuationIdentity q c₀ ≤ valuationIdentity q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, valuationIdentityIdentity_2 q hsub h₀]
  omega

end Corollaries.SumProduct.SubringOrderCondition
