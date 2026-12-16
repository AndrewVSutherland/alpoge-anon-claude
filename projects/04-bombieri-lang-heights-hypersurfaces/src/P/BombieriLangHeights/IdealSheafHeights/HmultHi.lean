module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.MulIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.LiftCondition_154
open AlgebraicGeometry IsLocalRing Arithmetic.V.SchemeSetting Variety

variable {k : Type} [Field k] {V : Variety k}

theorem valueNeZero_356 {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) : ∃ x ∈ U.1, ∃ f ∈ affineOpensIdeal Y x, f ≠ 0 := by
  obtain ⟨U', hU'⟩ : ∃ U' : V.X.affineOpens, Y.ideal U' ≠ ⊥ := by
    by_contra! H
    exact hY (Scheme.IdealSheafData.ext (funext H))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
    fun hb => ha0 ((basicOpen_eq_bot_iff a).1 hb)
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hyU', hyU⟩ := nonempty_preirreducible_inter U'.1.isOpen U.1.isOpen
    ⟨z, V.X.basicOpen_le a hz⟩ ⟨x, hx⟩
  have : Nonempty U'.1 := ⟨⟨y, hyU'⟩⟩
  refine ⟨y, hyU, _, ⟨U', hyU', a, ha, rfl⟩, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField V.X hyU' a]
  exact fun h0 => ha0 (Scheme.germToFunctionField_injective V.X U'.1 (h0.trans (map_zero _).symm))

theorem valueNeZero_444 {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) {n : ℕ} {h : Fin n → V.K} (hh : RegAtCondition_2 Y U h) : ∃ i, h i ≠ 0 := by
  obtain ⟨x, hx, f, hf, rEqZero⟩ := valueNeZero_356 hY hU
  obtain ⟨c, -, rfl⟩ := (hh x hx f).1 hf
  by_contra! H
  simp [H] at rEqZero

theorem singleSingleApplyMem {W : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X}
    (hx : x ∈ U.1) {n : ℕ} {j : Fin n → V.K} (hj : RegAtCondition_2 W U j) (l : Fin n) : j l ∈ affineOpensIdeal W x := by
  refine (hj x hx (j l)).2 ⟨fun i => if i = l then 1 else 0, fun i => ?_, by simp [ite_mul]⟩
  dsimp only
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem valuationBound_83 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1)
    {n : ℕ} {h : Fin n → V.K} (hh : RegAtCondition_2 Y U h) {O : ValuationSubring V.K}
    (hO : ∀ f, RegAt x f → f ∈ O) {i₀ : Fin n} (hi₀ : ∀ i, O.valuation (h i) ≤ O.valuation (h i₀))
    {f : V.K} (hf : f ∈ affineOpensIdeal Y x) : O.valuation f ≤ O.valuation (h i₀) := by
  obtain ⟨c, hc, rfl⟩ := (hh x hx f).1 hf
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _ (hc i)))).trans (hi₀ i)

theorem matrixEqProd_7 {K : Type} [Field K] [CharZero K] {m : ℕ} (d : Fin m → Derivation ℚ K K) (u : Fin m → K) :
    (Matrix.of fun a b => d b (u a) / u a).det = (∏ a, u a)⁻¹ * arithmeticEqMvPolynomial d u := by
  rw [← Finset.prod_inv_distrib, arithmeticEqMvPolynomial, ← Matrix.det_mul_column]
  congr 1
  ext a b
  simp [div_eq_inv_mul]

end Arithmetic.CompleteVarieties.IdealSheafHeights.LiftCondition_154

namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AlgebraicGeometry IsLocalRing Arithmetic.V.SchemeSetting Variety LiftCondition_154

theorem hmultHi : LiftCondition_154 := by
  intro hIntegrableGtMul hMulDistinct_2 hFE hbal k _ _ V U s n t τ aevalEqPolynomial K φ κ Y W c h j hU ht hderImpl hK hκ hM hY hW
  obtain ⟨hY0Impl, hPolynomialGtAlgebraMap, hmult⟩ := hM
  obtain ⟨i', hi'⟩ := valueNeZero_444 hY0Impl hU hY
  refine ⟨⟨i', hi'⟩, valueNeZero_444 hPolynomialGtAlgebraMap hU hW, fun l hl O hO hHt'sIdentity => ?_⟩
  have epInProof_3 : IsDivisorial k V.dim O := hbal k V.K V.dim O hO
  let S : Subalgebra k V.K := { O.toSubring with algebraMap_mem' := epInProof_3.1 }
  have hreg : ∀ f, (∀ x ∈ U.1, RegAt x f) → f ∈ O := fun f hf =>
    Algebra.adjoin_le (S := S) (by rintro _ ⟨i, rfl⟩; exact hHt'sIdentity.2 i) ((ht f).1 hf)
  obtain ⟨x, hxU, hdom⟩ := hIntegrableGtMul k V U O hU hreg
  have hstalk_2 : ∀ f, RegAt x f → f ∈ O := by
    rintro f ⟨a, rfl⟩
    exact hdom.1 a
  have hValueNonneg_22 : κ ≠ 0 := fun h0 => (hκ x hxU).1 (by simp [h0])
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hK.1 (by simp [h0])
  have hη : PresheafStalkCondition_2 x (κ⁻¹ • φ • dimInProof_4 τ) := by
    rw [hK.2 x κ⁻¹]
    have := (hκ x hxU).2.2
    rwa [inv_div, div_eq_inv_mul] at this
  obtain ⟨u, g, f, hIdealIdentity_17, rEqZero, hAevalIdentity_40, hValuationBound_2⟩ :=
    hmult x O epInProof_3 hstalk_2 hdom.2 _ hη (j l) (singleSingleApplyMem hxU hW l)
  have hjacImpl := LiftCondition_21.mulIdentity_316 hFE (hMulDistinct_2 k V) aevalEqPolynomial hderImpl hAevalIdentity_40
  have hDiscrEqOne : κ⁻¹ * φ = g * (Matrix.of fun a b => aevalEqPolynomial b (u a) / u a).det := by
    rw [hjacImpl, matrixEqProd_7]
    ring
  set D := (Matrix.of fun a b => aevalEqPolynomial b (u a) / u a).det
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [hValueNonneg_22, hConstantCoeffEqZero] at hDiscrEqOne
  have : Nonempty (Fin n) := ⟨i'⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (h i)
  refine ⟨u, i₀, ?_⟩
  have honeImpl : κ / (φ * j l) * D * (j l * g) = 1 := by
    calc κ / (φ * j l) * D * (j l * g) = κ * (g * D) / φ := by field_simp
      _ = 1 := by rw [← hDiscrEqOne]; field_simp
  have hkeyImpl : (κ / (φ * j l)) ^ c.den * h i₀ ^ c.num * D ^ c.den * (j l * g) ^ c.den = h i₀ ^ c.num := by
    calc _ = (κ / (φ * j l) * D * (j l * g)) ^ c.den * h i₀ ^ c.num := by ring
      _ = h i₀ ^ c.num := by rw [honeImpl, one_pow, one_mul]
  have hA : O.valuation ((j l * g) ^ c.den) ≠ 0 := by simp [hl, hg0]
  have hfleImpl : O.valuation ((j l * g) ^ c.den) ≤ O.valuation (h i₀ ^ c.num) := by
    have hsplit : (j l * g) ^ c.den = ((j l * g) ^ c.den / f ^ c.num) * f ^ c.num := by
      field_simp
    rw [hsplit, map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hValuationBound_2)).trans ?_
    rw [map_pow, map_pow]
    exact pow_le_pow_left' (valuationBound_83 hxU hY hstalk_2 hi₀ hIdealIdentity_17) _
  rw [← hkeyImpl, map_mul] at hfleImpl
  have := mul_le_mul_left hfleImpl (O.valuation ((j l * g) ^ c.den))⁻¹
  rwa [mul_assoc, mul_inv_cancel₀ hA, mul_one] at this

end Arithmetic.CompleteVarieties.IdealSheafHeights
