module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial

variable {K : Type} [Field K] [CharZero K]

private theorem mvPolynomialIdentity_9 {ι : Type} [Fintype ι] (D : Derivation ℚ K K) (x : ι → K)
    (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

private theorem dEqZero_19 {ι : Type} {w : ι → K} (hw : gen w = ⊤)
    (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

section EvalMvPolynomialCondition
variable {σ ν : Type} [Finite σ] [Fintype ν] [DecidableEq ν]
  {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K}

private theorem dEqZero (hgen : gen x = ⊤) (hzeroImpl : ∀ i, aeval x (ρ i) = 0)
    (hdetImpl : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (D : Derivation ℚ K K) (hD : ∀ s, D (x (.inl s)) = 0) : D = 0 := by
  have hvImpl : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec
      (fun j => D (x (.inr j))) = 0 := by
    have := Fintype.ofFinite σ
    ext i
    have h := congrArg D (hzeroImpl i)
    rw [map_zero, mvPolynomialIdentity_9, Fintype.sum_sum_type] at h
    simpa [hD, Matrix.mulVec, dotProduct] using h
  refine dEqZero_19 hgen D ?_
  rintro (s | j)
  · exact hD s
  · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hvImpl) j

private theorem isIntegralDistinct_2 (hSpanGtWithLp : DualCondition_2) {ι : Type} [Finite ι] [DecidableEq ι]
    {T : ι → K} (hT : IsTranscendenceBasis ℚ T) :
    ∃ D : ι → Derivation ℚ K K, ∀ i j, D i (T j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (T ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hT)
  obtain ⟨D, -, hD⟩ := hSpanGtWithLp K ⊥ _ (T ∘ e.symm) hT'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem isTranscendenceBasisInl (hSpanGtWithLp : DualCondition_2) (hgen : gen x = ⊤)
    (hzeroImpl : ∀ i, aeval x (ρ i) = 0)
    (hdetImpl : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, hsuImpl, tendstoAtTop_26, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range (x ∘ .inl)) (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Finite u := (Set.finite_range x).subset tendstoAtTop_26
  obtain ⟨D, hD⟩ := isIntegralDistinct_2 hSpanGtWithLp hu
  have maxInProof_112 : u = Set.range (x ∘ .inl) := by
    refine Set.Subset.antisymm (fun a ha => ?_) hsuImpl
    by_contra hna
    have h0 := dEqZero hgen hzeroImpl hdetImpl (D ⟨a, ha⟩) fun s => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨x (.inl s), hsuImpl ⟨s, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨s, (congrArg Subtype.val h).symm⟩ hna
  subst maxInProof_112
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

end EvalMvPolynomialCondition

theorem hzeroDerivation : DualConditionLiftCondition_4 := by
  intro hSpanGtWithLp _ σ ν K _ _ _ _ _ _ ρ x hgen hzeroImpl hdetImpl hind
  obtain ⟨D, hD⟩ := isIntegralDistinct_2 hSpanGtWithLp (isTranscendenceBasisInl hSpanGtWithLp hgen hzeroImpl hdetImpl hind)
  let ev : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun E t => E (x (.inl t)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have logHeightLeFinrank (s : σ) : ev (D s) = fun t => if s = t then 1 else 0 := funext (hD s)
  have hli : LinearIndependent K D := by
    refine LinearIndependent.of_comp ev ?_
    convert (Pi.basisFun K σ).linearIndependent using 1
    ext s t
    simp [logHeightLeFinrank, Pi.single_apply, eq_comm]
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro E _
    have hE : E = ∑ s, ev E s • D s := by
      rw [← sub_eq_zero]
      refine dEqZero hgen hzeroImpl hdetImpl _ fun s => ?_
      have h : ev (E - ∑ s, ev E s • D s) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        simp only [map_smul, logHeightLeFinrank]
        exact pi_eq_sum_univ (ev E)
      exact congrFun h s
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨Module.Basis.mk hli hspImpl, ?_⟩
  simp only [Module.Basis.mk_apply]
  refine ⟨hzeroImpl, hdetImpl, hD, fun s i => ?_⟩
  have h := congrArg (D s) (hzeroImpl i)
  rw [map_zero, mvPolynomialIdentity_9] at h
  simpa [mul_comm] using h

end Arithmetic.V.EffectiveForm.Field
