module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.ArithmeticCondition
public import P.DiophantineApplications.SuperellipticHeights.LogBound
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.ScaleLmulCharpoly

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)

namespace ArithmeticCondition_570

theorem addLePow_144 {e M S L : ℝ} (hM0Impl : 0 ≤ M) (hM : M + 2 ≤ e) (hL0Impl : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL hL0Impl (by linarith)
  have toIntegerInProof : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have hprodImpl : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hM0Impl hL0Impl)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right toIntegerInProof (by linarith)

theorem valueNonneg_2 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem logBound_10 {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), Corollaries.algebraMapIdentity_10]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

theorem addLeArithmetic_4 (M g : ℕ) : M + 2 ≤ Arithmetic.PolynomialElimination.arithmeticInProof_13 M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

end ArithmeticCondition_570

open ArithmeticCondition_570 in
theorem arithmeticCondition_61 : ArithmeticCondition_570 := by
  classical
  intro polynomialPadicAlgCl_2 oneLeExpExp γ ι κ F _ _ _ _ _ M g Y c hM hY aevalElim_16
  obtain ⟨y, n, P, hy, hl⟩ := polynomialPadicAlgCl_2 γ ι κ F M g Y c hM hY aevalElim_16
  have he2Impl := addLeArithmetic_4 M g
  set e := Arithmetic.PolynomialElimination.arithmeticInProof_13 M g
  have hdegImpl : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, hNeInProof, logHeightLeFinrank⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) hNeInProof logHeightLeFinrank)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (hdegImpl l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.HEfinHouseTheory.finrankLeMinpoly_4 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hdegImpl l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hdegImpl l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have hvalImpl : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => valueNonneg_2 _
  have hLogNonneg : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have hLogIdentity_38 : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast he2Impl
  have hfinalImpl := addLePow_144 (Nat.cast_nonneg M) hM2 hLogNonneg hLogIdentity_38 hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, hNeInProof, logHeightLeFinrank⟩⟩ := hl l
    · have hzlImpl : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [hzlImpl]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := logBound_10 hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have hmapImpl : (P l).map (aeval c').toRingHom =
          ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K) := by
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 2
        funext j
        rcases j with j | i <;> simp [hc']
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) hNeInProof
      rw [← hmapImpl] at hne'
      have hMvPolynomialIdentity_3 : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact logHeightLeFinrank
      rw [← hmapImpl] at hMvPolynomialIdentity_3
      have hb := oneLeExpExp (γ ⊕ ι) K e (P l) c' (z l) hPb hne' hMvPolynomialIdentity_3
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Corollaries.algebraMapIdentity_10]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => logBound_10 (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := hfinalImpl
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((hvalImpl (Y i)).trans (hy i)).trans (map_zero _).symm

end Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory
