module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial SchemeToBaseSpecToBaseData

private theorem regAt_11 {X : Scheme.{0}} [IsIntegral X] {x x' : X}
    (h : x ⤳ x') {y : X.functionField} (hy : RegAt x' y) : RegAt x y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(X.presheaf.stalkSpecializes h).hom c, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf _ h c

private theorem regAtIffAlgebraMap {X : Scheme.{0}} [IsIntegral X] (x : X)
    (y : X.functionField) :
    RegAt x y ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  (RingHom.mem_range).symm

private theorem RegAt.mul' {X : Scheme.{0}} [IsIntegral X] {x : X}
    {y z : X.functionField} (hy : RegAt x y) (hz : RegAt x z) :
    RegAt x (y * z) := by
  rw [regAtIffAlgebraMap] at *
  exact mul_mem hy hz

variable {k : Type} [Field k] {V : SchemeToBaseSpecToBaseData k}

private theorem regAtAlgebraMap_2 {b : Fin (V.M + 1)} {x : V.X} (hx : x ∈ (V.chartImpl b).1) (c : k) :
    RegAt x (algebraMap k V.K c) :=
  (V.hChartIff b _).2 (Subalgebra.algebraMap_mem _ c) x hx

variable [NumberField k]

private theorem algebraMapIdentity_286 (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) :
    V.isHomogeneousEqEval_2 θ i / V.isHomogeneousEqEval_2 θ j =
      V.coord ⟨i / 2, by have := i.isLt; omega⟩ / V.coord ⟨j / 2, by have := j.isLt; omega⟩ *
        algebraMap k V.K ((θ : k) ^ (i.val % 2) / (θ : k) ^ (j.val % 2)) := by
  have h0 := V.coordNeZero 0
  simp only [isHomogeneousEqEval_2, isLtAlgebraMap, map_div₀, map_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ h0, div_mul_div_comm]

private theorem isLtRegAt (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.chartImpl ⟨j / 2, by have := j.isLt; omega⟩).1) :
    RegAt x (V.isHomogeneousEqEval_2 θ i / V.isHomogeneousEqEval_2 θ j) := by
  rw [algebraMapIdentity_286]
  exact ((V.chartIffMvPolynomial _ x).1 hx _).mul' (regAtAlgebraMap_2 hx _)

private theorem isLtMvPolynomial (θ : 𝓞 k) (j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.chartImpl ⟨j / 2, by have := j.isLt; omega⟩).1)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) :
    RegAt x (aeval (fun i => V.isHomogeneousEqEval_2 θ i / V.isHomogeneousEqEval_2 θ j) g) := by
  rw [regAtIffAlgebraMap]
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_intCast]; exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp ((regAtIffAlgebraMap _ _).1 (isLtRegAt θ i j hx))

private theorem exteriorPowerEqMatrix_3 {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    {aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)} {E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K}
    (hE : ExteriorPowerMultiCondition aevalEqPolynomial E) (u : Fin n → K) :
    E (exteriorPower.ιMulti K n fun i => (u i)⁻¹ • KaehlerDifferential.D k K (u i)) =
      (Matrix.of fun i j => aevalEqPolynomial j (u i) / u i).det := by
  rw [AlternatingMap.map_smul_univ, map_smul, hE, smul_eq_mul, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem isLtHx : ArithmeticSchemeSettingCondition_16 := by
  intro hCS hxxInProof hLF k _ _ V D hD d E hE a ω hω j q
  obtain ⟨x, hx, hreg⟩ := hCS k V D d j q
  have hj : j.val / 2 < V.M + 1 := by have : j.val < 2 * V.M + 1 + 1 := j.isLt; omega
  obtain ⟨x', hx', hxx', hclImpl⟩ := hxxInProof k V x (V.chartImpl ⟨j / 2, hj⟩).1 hx
  obtain ⟨T, c, u, hc, hu, hsum⟩ := hLF k V D hD a ω hω x' ⟨j / 2, hj⟩ hclImpl hx'
  have hθ : algebraMap k V.K (d.θ : k) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast d.hValueNeZero_7)
  refine ⟨T, fun τ => algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ, fun τ _ => u τ,
    fun τ => ?_, fun τ _ i => ?_, ?_⟩
  · rw [hreg]
    exact (regAtAlgebraMap_2 hx _).mul' (regAt_11 hxx' (hc τ))
  · obtain ⟨hNeInProof, valueNeZero_14, hoff⟩ := hu τ i
    have hf := isLtMvPolynomial d.θ j hx'
    refine ⟨hNeInProof, fun j' => ⟨1, (hreg _).2 ?_, (hreg _).2 ?_⟩⟩ <;> rw [pow_one]
    · exact regAt_11 hxx' ((hf (d.g j')).mul' valueNeZero_14)
    · exact regAt_11 hxx' (hoff _ (hf (d.g j')) fun z hz hzDImpl =>
        d.valuationIff_16 j' z hzDImpl j (hz.mem_open (V.chartImpl ⟨j / 2, hj⟩).1.isOpen hx'))
  · have hEImpl : (V.coord 0 / V.coord ⟨j / 2, hj⟩) ^ a * E ω =
        ∑ τ, c τ * (Matrix.of fun i l => d.aevalEqPolynomial l (u τ i) / u τ i).det := by
      have h := congrArg E hsum
      rw [map_smul, smul_eq_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, smul_eq_mul, exteriorPowerEqMatrix_3 hE]
    have h0 := V.coordNeZero 0
    have hb := V.coordNeZero ⟨j / 2, hj⟩
    change E ω / V.isHomogeneousEqEval_2 d.θ j ^ a =
      ∑ τ, algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ *
        ∏ _e : Fin 1, (Matrix.of fun i l => d.aevalEqPolynomial l (u τ i) / u τ i).det
    simp only [Fin.prod_univ_one, mul_assoc, ← Finset.mul_sum, ← hEImpl, isHomogeneousEqEval_2, isLtAlgebraMap, map_inv₀,
      map_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

end Arithmetic.V.SchemeSetting
