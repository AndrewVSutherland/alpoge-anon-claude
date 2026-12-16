module
public import P.DiophantineApplications.SuperellipticHeights.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section Helpers
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma natDegreeLeCoeff_4 [NumberField F] {ι : Type} [Finite ι] (p : ι → F[X]) :
    ∃ (n : ℕ) (H : ℝ), ∀ i, (p i).natDegree ≤ n ∧ ∀ j, ht ((p i).coeff j) ≤ H := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup fun i => (p i).natDegree, |ht (0 : F)| +
    ∑ i, ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)|,
    fun i => ⟨Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i), fun j => ?_⟩⟩
  have h0 : 0 ≤ |ht (0 : F)| := abs_nonneg _
  have hi : ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)| ≤
      ∑ i', ∑ j ∈ Finset.range ((p i').natDegree + 1), |ht ((p i').coeff j)| :=
    Finset.single_le_sum (f := fun i' => ∑ j ∈ Finset.range ((p i').natDegree + 1),
      |ht ((p i').coeff j)|) (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  by_cases hj : j ≤ (p i).natDegree
  · have hle : |ht ((p i).coeff j)| ≤
        ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)| :=
      Finset.single_le_sum (f := fun j => |ht ((p i).coeff j)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    linarith [le_abs_self (ht ((p i).coeff j))]
  · have hs : 0 ≤ ∑ j ∈ Finset.range ((p i).natDegree + 1), |ht ((p i).coeff j)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj)]
    linarith [le_abs_self (ht (0 : F))]

private lemma existsCorollariesCurves_2 [NumberField F] (𝓑 : MatrixIsSymmHermiteHermiteData F K) {ι : Type} [Fintype ι]
    (v : ι → K) (f : K)
    (h : ∃ c : Fin (𝓑.m + 1) → ι → F[X], f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i) :
    ∃ n H, 𝓑.PrimeIsAlgClosedCondition n H v f := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, H, hb⟩ := natDegreeLeCoeff_4 fun x : Fin (𝓑.m + 1) × ι => c x.1 x.2
  exact ⟨n, H, c, fun l i => hb (l, i), hc⟩

private lemma existsCorollariesCurves [NumberField F] (𝓑 : MatrixIsSymmHermiteHermiteData F K) {ι : Type} [Fintype ι]
    (v : ι → K) (f : K)
    (h : ∃ c : Fin (𝓑.m + 1) → ι → F[X],
      f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i) :
    ∃ n H, 𝓑.NatDegreeCoeffCondition_8 n H v f := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, H, hb⟩ := natDegreeLeCoeff_4 fun x : Fin (𝓑.m + 1) × ι => c x.1 x.2
  exact ⟨n, H, c, fun l i => hb (l, i), hc⟩

private lemma isIntegralAdjoin_37 (x : K) {m : ℕ} (v : Fin (m + 1) → K) (hvImpl : v 0 = 1)
    (q : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])
    (hq : ∀ l l', v l * v l' = ∑ a, aeval x (q l l' a) * v a) (f : K)
    (hf : ∃ c : Fin (m + 1) → F[X], f = ∑ l, aeval x (c l) * v l) :
    IsIntegral (Algebra.adjoin F {x}) f := by
  let N : Submodule (Algebra.adjoin F {x}) K := Submodule.span (Algebra.adjoin F {x}) (Set.range v)
  have hmem : ∀ (p : F[X]) (a : Fin (m + 1)), aeval x p * v a ∈ N := fun p a => by
    simpa [Subalgebra.smul_def] using
      N.smul_mem (⟨aeval x p, aeval_mem_adjoin_singleton F x⟩ : Algebra.adjoin F {x})
        (Submodule.subset_span ⟨a, rfl⟩ : v a ∈ N)
  obtain ⟨c, hc⟩ := hf
  have hstepImpl : ∀ a, f * v a ∈ N := fun a => by
    rw [hc, Finset.sum_mul]
    refine N.sum_mem fun l _ => ?_
    rw [mul_assoc, hq, Finset.mul_sum]
    refine N.sum_mem fun b _ => ?_
    rw [← mul_assoc, ← map_mul]
    exact hmem _ _
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range v)) f
    fun n hn => ?_
  · intro h
    have h1 : (1 : K) ∈ N := hvImpl ▸ Submodule.subset_span ⟨0, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hn
    rw [smul_eq_mul, Finset.mul_sum]
    refine N.sum_mem fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
    simpa [Subalgebra.smul_def] using N.smul_mem (d i) (hstepImpl i)

private lemma powEqAeval_16 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') = ∑ a, aeval 𝓑.t⁻¹
      ((𝓑.table l l' a).reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have ht0Impl : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let _ : Invertible 𝓑.t := invertibleOfNonzero ht0Impl
  rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : 𝓑.table l l' a = 0
  · simp [hp]
  have hle := 𝓑.hTableLeAdd l l' a hp
  have key := eval₂_reflect_mul_pow (algebraMap F K) 𝓑.t (𝓑.d l + 𝓑.d l' - 𝓑.d a)
    (𝓑.table l l' a) (by omega)
  rw [invOf_eq_inv] at key
  have hN : 𝓑.d l + 𝓑.d l' = (𝓑.d l + 𝓑.d l' - 𝓑.d a) + 𝓑.d a := by omega
  generalize 𝓑.d l + 𝓑.d l' - 𝓑.d a = e at key hN ⊢
  rw [aeval_def, aeval_def, ← key, ← pow_add, hN, pow_add]
  field_simp

private lemma isIntegralIffMonic (𝓑 : MatrixIsSymmHermiteHermiteData F K)
    (h : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) (f : K) :
    IsIntegral (Algebra.adjoin F {𝓑.t}) f ↔
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l :=
  ⟨h f, isIntegralAdjoin_37 𝓑.t (⇑𝓑.ω) 𝓑.hOneIdentity_2 𝓑.table 𝓑.mul_eq f⟩

private lemma coeffEqZero_18 (𝓑 : MatrixIsSymmHermiteHermiteData F K)
    (h : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (f : K) :
    IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f ↔
      ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) :=
  ⟨h f, isIntegralAdjoin_37 𝓑.t⁻¹ (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
    (by simp [𝓑.hOneIdentity_2, 𝓑.d_zero]) _ (powEqAeval_16 𝓑) f⟩

private lemma unfoldDerivation {t s : K} (ht : t ≠ 0) (h : RelIndexCondition F t s) :
    RelIndexCondition F t⁻¹ (-(t ^ 2) * s) := by
  unfold RelIndexCondition at h ⊢
  convert h using 1
  rw [Derivation.leibniz_inv, smul_smul]
  congr 1
  field_simp

private lemma powEqOne_69 (𝓑 : MatrixIsSymmHermiteHermiteData F K) : ((-(𝓑.t ^ 2)) • 𝓑.D) 𝓑.t⁻¹ = 1 := by
  have ht0Impl : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  rw [Derivation.smul_apply, Derivation.leibniz_inv, 𝓑.hOneIdentity, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma elimEqAlgebraMap (𝓑 : MatrixIsSymmHermiteHermiteData F K) (j : Option (Fin (𝓑.m + 1))) :
    j.elim 1 (fun l => ((-(𝓑.t ^ 2)) • 𝓑.D) (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) =
      algebraMap F K (j.elim (1 : F) fun _ => -1) * 𝓑.elimInProof_50 j := by
  cases j with
  | none => simp [MatrixIsSymmHermiteHermiteData.elimInProof_50]
  | some l => simp [MatrixIsSymmHermiteHermiteData.elimInProof_50]

private lemma powEqDet_4 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (a b : 𝓑.CardCarrier) :
    -(𝓑.t ^ 2) * 𝓑.s a * ((-(𝓑.t ^ 2)) • 𝓑.D) (-(𝓑.t ^ 2) * 𝓑.s b) -
      -(𝓑.t ^ 2) * 𝓑.s b * ((-(𝓑.t ^ 2)) • 𝓑.D) (-(𝓑.t ^ 2) * 𝓑.s a) =
      -(𝓑.t ^ 6 * 𝓑.detInProof a b) := by
  simp only [Derivation.smul_apply, Derivation.leibniz, Derivation.leibniz_pow, map_neg, 𝓑.hOneIdentity,
    smul_eq_mul, nsmul_eq_mul, MatrixIsSymmHermiteHermiteData.detInProof]
  ring

end Helpers

theorem transcendentalNeZero : CorollariesCurvesCondition_8 := by
  intro hF hW F K _ _ _ _ 𝓑 P y g H hS a b
  have ht0Impl : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  have htrImpl : Transcendental F 𝓑.t⁻¹ := fun h => 𝓑.transcendental (IsAlgebraic.inv_iff.1 h)
  have hfin := isIntegralIffMonic 𝓑 hS.integral
  have hinf := coeffEqZero_18 𝓑 hS.integral_inv
  have hIdealEqBy_3 : ∀ a, RelIndexCondition F 𝓑.t⁻¹ (-(𝓑.t ^ 2) * 𝓑.s a) := fun a =>
    unfoldDerivation ht0Impl (hS.smooth a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact existsCorollariesCurves_2 𝓑 _ _ (hF F K 𝓑.t 𝓑.m 𝓑.ω 𝓑.D (𝓑.s a) hS.aevalEqAlgebraMap 𝓑.transcendental
      𝓑.hOneIdentity hfin (hS.smooth a))
  · obtain ⟨c, hc⟩ := hF F K 𝓑.t⁻¹ 𝓑.m (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l) ((-(𝓑.t ^ 2)) • 𝓑.D)
      (-(𝓑.t ^ 2) * 𝓑.s a) hS.aevalEqAlgebraMap htrImpl (powEqOne_69 𝓑) hinf (hIdealEqBy_3 a)
    refine existsCorollariesCurves 𝓑 _ _
      ⟨fun l i => C (-(i.elim (1 : F) fun _ => -1)) * c l i, ?_⟩
    have hneg : 𝓑.t ^ 2 * 𝓑.s a = -(-(𝓑.t ^ 2) * 𝓑.s a) := by ring
    rw [hneg, hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [elimEqAlgebraMap 𝓑 i]
    simp only [map_mul, aeval_C, map_neg]
    ring
  · exact existsCorollariesCurves_2 𝓑 _ _ (hW F K 𝓑.t 𝓑.m 𝓑.ω 𝓑.D (𝓑.s a) (𝓑.s b) hS.aevalEqAlgebraMap
      𝓑.transcendental 𝓑.hOneIdentity hfin (hS.smooth a) (hS.smooth b))
  · obtain ⟨c, hc⟩ := hW F K 𝓑.t⁻¹ 𝓑.m (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l) ((-(𝓑.t ^ 2)) • 𝓑.D)
      (-(𝓑.t ^ 2) * 𝓑.s a) (-(𝓑.t ^ 2) * 𝓑.s b) hS.aevalEqAlgebraMap htrImpl (powEqOne_69 𝓑) hinf (hIdealEqBy_3 a)
      (hIdealEqBy_3 b)
    refine existsCorollariesCurves 𝓑 _ _ ⟨fun l i => C (-((i.1.elim (1 : F) fun _ => -1) *
      (i.2.1.elim (1 : F) fun _ => -1) * (i.2.2.elim (1 : F) fun _ => -1))) * c l i, ?_⟩
    rw [← neg_neg (𝓑.t ^ 6 * 𝓑.detInProof a b), ← powEqDet_4, hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [corollariesCurves_4, elimEqAlgebraMap 𝓑, map_mul, aeval_C, map_neg]
    ring

end Corollaries.Curves
