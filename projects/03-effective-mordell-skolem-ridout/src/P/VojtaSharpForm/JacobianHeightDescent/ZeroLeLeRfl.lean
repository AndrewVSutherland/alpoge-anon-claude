module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.WittVectorMethod.NumberFieldSide

private theorem supportCoeffIdentity_16 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem injectiveMapInjective_2 {F₀ F : Type} [Field F₀] [Field F] [Algebra F₀ F] {𝒢 : Germ F₀} {𝒢' : Germ F}
    (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') {X L : ℕ} {f : 𝒢.K} (h : 𝒢.CoeffEvalCondition X L f) : 𝒢'.CoeffEvalCondition X L (ε.j f) := by
  obtain ⟨hA, P, hP, hS, hP0⟩ := h
  have hinj : Function.Injective (Option.map ε.e) := Option.map_injective ε.e.injective
  refine ⟨(ε.val f hA).1, rename (Option.map ε.e) P, fun h0 => hP (rename_injective _ hinj ?_), ?_, ?_⟩
  · rw [h0, map_zero]
  · exact ⟨(totalDegree_rename_le _ _).trans hS.1, (supportCoeffIdentity_16 hinj P).le.trans hS.2⟩
  · have hcomp : (fun o : Option (Fin 𝒢'.s) => o.elim (ε.j f) 𝒢'.T) ∘ Option.map ε.e =
        fun o : Option (Fin 𝒢.s) => ε.j.toIntAlgHom (o.elim f 𝒢.T) := by
      funext o
      cases o <;> simp [ε.coord]
    rw [aeval_rename, hcomp, ← comp_aeval_apply, hP0, map_zero]

private def arithmeticPoint : Arithmetic.V.PointImpl ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩

private theorem isTranscendenceBasisInProof_24 :
    IsTranscendenceBasis ℚ (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun y => ?_⟩⟩
  exact isAlgebraic_algebraMap (⟨y, Subalgebra.algebraMap_mem _ y⟩ : Algebra.adjoin ℚ (Set.range Fin.elim0))

private def germInProof_11 : Germ ℚ where
  K := ℚ
  s := 0
  T := Fin.elim0
  basis := isTranscendenceBasisInProof_24
  D := Fin.elim0
  dual i := Fin.elim0 i
  z := arithmeticPoint
  isLocal _ _ _ := Subring.mem_top _
  mvPolynomialEqEval := by simp [arithmeticPoint, Subfield.closure_univ]
  mem i := Fin.elim0 i

private theorem aevalNeZero_36 {K : Type} [Field K] [CharZero K] (x : Fin 0 → K)
    {H : MvPolynomial (Fin 0) ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  have hc : H.coeff 0 ≠ 0 := fun h0 => hH (by rw [eq_C_of_isEmpty H, h0, map_zero])
  rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast]
  exact Int.cast_ne_zero.mpr hc

theorem zeroLeLeRfl : GermSizeCondition := by
  refine ⟨fun F₀ F _ _ _ 𝒢 𝒢' ε X L f h => injectiveMapInjective_2 ε h, germInProof_11, rfl, fun a L L' J ha hL hJImpl => ?_⟩
  refine ⟨Nat.zero_le a, ha, hL, le_rfl, 0, ?_, fun H hH _ => aevalNeZero_36 _ hH⟩
  have differentiableOnEqExp : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hpos : (0 : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [zero_add]
  calc ((2 ^ size L' : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left differentiableOnEqExp hpos
    _ ≤ J := by rw [mul_one]; exact hJImpl

end Arithmetic.V.SharpForm
