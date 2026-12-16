import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.MvPowerSeries2
import P.PointedCurveHeights.SmoothPlaneCurves.ValueEqZero

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves
open PderivPowPderivCMulTheory NsmulZeroSumXMulPderivTheory

namespace SumEqAddSumComplMemSpanInsertTheory

abbrev SumEqAddSumComplCarrier : Type := Fin 3 ⊕ (Fin 3 →₀ ℕ)

abbrev CardSubmoduleCondition_2 : Type := MvPolynomial SumEqAddSumComplCarrier ℤ

def denInProof (i : Fin 3) : Fin 3 → CardSubmoduleCondition_2 := fun j => if j = i then 1 else X (Sum.inl j)

def finsuppAntidiagUniv_2 (δ : ℕ) : SubfieldWittVectorCondition CardSubmoduleCondition_2 :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (X (Sum.inr m))

def idealMvPolynomial_22 (i : Fin 3) (δ : ℕ) : Ideal CardSubmoduleCondition_2 :=
  Ideal.span (insert (eval (denInProof i) (finsuppAntidiagUniv_2 δ))
    (Set.range fun j => eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ))))

def specialize {R : Type} [CommRing R] (G : SubfieldWittVectorCondition R) (x : Fin 3 → R) : CardSubmoduleCondition_2 →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim x fun m => G.coeff m)

private theorem finsuppAntidiagIffDegree_3 {δ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Finset.finsuppAntidiag Finset.univ δ ↔ m.degree = δ := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem finsuppAntidiagEqP {R : Type} [CommRing R] {δ : ℕ} {P : SubfieldWittVectorCondition R}
    (hP : P.IsHomogeneous δ) :
    ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (P.coeff m) = P := by
  conv_rhs => rw [P.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [finsuppAntidiagIffDegree_3]
    by_contra h
    exact (mem_support_iff.mp hm) (hP.coeff_eq_zero h)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

private theorem pIdentity_64 {R : Type} [CommRing R] {δ : ℕ} (φ : CardSubmoduleCondition_2 →+* R) {P : SubfieldWittVectorCondition R}
    (hP : P.IsHomogeneous δ) (hφ : ∀ m, m.degree = δ → φ (X (Sum.inr m)) = P.coeff m) :
    map φ (finsuppAntidiagUniv_2 δ) = P := by
  conv_rhs => rw [← finsuppAntidiagEqP hP]
  simp only [finsuppAntidiagUniv_2, map_sum, map_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ m (finsuppAntidiagIffDegree_3.mp hm)]

private theorem coeffEqFinsuppAntidiag {δ : ℕ} {m : Fin 3 →₀ ℕ} (hm : m.degree = δ) :
    (finsuppAntidiagUniv_2 δ).coeff m = X (Sum.inr m) := by
  classical
  rw [finsuppAntidiagUniv_2, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [finsuppAntidiagIffDegree_3.mpr hm]

private theorem evalIdentity_141 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : SubfieldWittVectorCondition R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem gIdentity_28 {R : Type} [CommRing R] {δ : ℕ} {G : SubfieldWittVectorCondition R} (x : Fin 3 → R)
    (hG : G.IsHomogeneous δ) : map (specialize G x) (finsuppAntidiagUniv_2 δ) = G :=
  pIdentity_64 _ hG fun m _ => by simp [specialize]

theorem evalIdentity_212 {R : Type} [CommRing R] {i : Fin 3} (G : SubfieldWittVectorCondition R) {x : Fin 3 → R}
    (hx : x i = 1) (p : SubfieldWittVectorCondition CardSubmoduleCondition_2) :
    specialize G x (eval (denInProof i) p) = eval x (map (specialize G x) p) := by
  have hc : specialize G x ∘ denInProof i = x := by
    funext j
    by_cases h : j = i
    · subst h; simp [denInProof, hx]
    · simp [denInProof, h, specialize]
  rw [evalIdentity_141, hc]

def matrixInProof_137 (i : Fin 3) (δ : ℕ) : CardSubmoduleCondition_2 →+* CardSubmoduleCondition_2 :=
  eval₂Hom (Int.castRingHom CardSubmoduleCondition_2) (Sum.elim (fun j => X (Sum.inl j))
    fun m => X (Sum.inr m) - (mvPowerSeries_5 i δ (finsuppAntidiagUniv_2 δ) (denInProof i)).coeff m)

theorem isHomogeneousInProof_55 (δ : ℕ) : (finsuppAntidiagUniv_2 δ).IsHomogeneous δ :=
  IsHomogeneous.sum _ _ _ fun _ hm => isHomogeneous_monomial _ (finsuppAntidiagIffDegree_3.mp hm)

theorem matrixEqDen_2 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) :
    map (matrixInProof_137 i δ) (finsuppAntidiagUniv_2 δ) = finsuppAntidiagUniv_2 δ - mvPowerSeries_5 i δ (finsuppAntidiagUniv_2 δ) (denInProof i) :=
  pIdentity_64 _ ((isHomogeneousInProof_55 δ).sub (isHomogeneousInProof_31 i _ _ hδ)) fun m hm => by
    simp [matrixInProof_137, coeffEqFinsuppAntidiag hm]

theorem matrixEqDen (i j : Fin 3) (δ : ℕ) : matrixInProof_137 i δ (denInProof i j) = denInProof i j := by
  by_cases h : j = i
  · simp [denInProof, h]
  · simp only [denInProof, h, ↓reduceIte, matrixInProof_137, coe_eval₂Hom, eval₂_X, Sum.elim_inl]

private theorem matrixEqDen_3 (i : Fin 3) (δ : ℕ) : matrixInProof_137 i δ ∘ denInProof i = denInProof i := by
  funext j
  exact matrixEqDen i j δ

private theorem denMembership_2 (i : Fin 3) (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (mvPowerSeries_5 i δ (finsuppAntidiagUniv_2 δ) (denInProof i)).coeff m ∈ idealMvPolynomial_22 i δ := by
  have haddImpl : ∀ p q : SubfieldWittVectorCondition CardSubmoduleCondition_2, (p + q).coeff m = p.coeff m + q.coeff m := fun p q => by simp
  rw [mvPowerSeries_5, haddImpl, coeff_sum]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j _ => ?_)
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem matrixMembership_36 (i : Fin 3) (δ : ℕ) (p : CardSubmoduleCondition_2) : p - matrixInProof_137 i δ p ∈ idealMvPolynomial_22 i δ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [matrixInProof_137]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, show p * X v - matrixInProof_137 i δ p * matrixInProof_137 i δ (X v) =
      (p - matrixInProof_137 i δ p) * X v + matrixInProof_137 i δ p * (X v - matrixInProof_137 i δ (X v)) by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with j | m
    · simp [matrixInProof_137]
    · simpa [matrixInProof_137] using denMembership_2 i δ m

theorem matrixEqEval_5 {i j k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (hj : j ≠ i) (hk : k ≠ i) :
    matrixInProof_137 i δ (eval (denInProof i) (pderiv j (pderiv k (finsuppAntidiagUniv_2 δ)))) =
      eval (denInProof i) (pderiv j (pderiv k (finsuppAntidiagUniv_2 δ))) := by
  rw [evalIdentity_141, matrixEqDen_3, ← pderiv_map, ← pderiv_map, matrixEqDen_2 i hδ, map_sub, map_sub,
    pderivEqZero_10 δ _ _ hj hk, sub_zero]

theorem matrixEqZero_77 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : IsHomogeneousSupportCondition δ Δ) : matrixInProof_137 i δ (valueImpl Δ (finsuppAntidiagUniv_2 δ)) = 0 := by
  rw [← valueEqAlgebraMap, matrixEqDen_2 i hδ]
  have hp : denInProof i i = 1 := by simp [denInProof]
  exact valueEqZero_398 hΔ _ (denInProof i) i
    ((isHomogeneousInProof_55 δ).sub (isHomogeneousInProof_31 i _ _ hδ)) hp
    (evalEqZero_50 δ _ hp) fun k hk => evalEqZero_45 δ _ hp hk

private def sumEqAddSumCompl (i : Fin 3) (δ : ℕ) : SubfieldWittVectorCondition ℤ := X i ^ (δ - 2) * (X (i + 1) ^ 2 + X (i + 2) ^ 2)

theorem evalNeZero_32 (i : Fin 3) {δ : ℕ} (hδ : 2 ≤ δ) :
    eval (denInProof i) (pderiv (i + 1) (pderiv (i + 1) (finsuppAntidiagUniv_2 δ))) *
        eval (denInProof i) (pderiv (i + 2) (pderiv (i + 2) (finsuppAntidiagUniv_2 δ))) -
      eval (denInProof i) (pderiv (i + 1) (pderiv (i + 2) (finsuppAntidiagUniv_2 δ))) *
        eval (denInProof i) (pderiv (i + 2) (pderiv (i + 1) (finsuppAntidiagUniv_2 δ))) ≠ 0 := by
  intro h
  let ψ : CardSubmoduleCondition_2 →+* ℤ := eval₂Hom (RingHom.id ℤ)
    (Sum.elim (fun _ => 0) fun m => (sumEqAddSumCompl i δ).coeff m)
  have hT : (sumEqAddSumCompl i δ).IsHomogeneous δ := by
    have h2 : δ = (δ - 2) + 2 := by omega
    rw [sumEqAddSumCompl]; conv_rhs => rw [h2]
    exact ((isHomogeneous_X_pow _ _).mul
      (((isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)))
  have hmapImpl : map ψ (finsuppAntidiagUniv_2 δ) = sumEqAddSumCompl i δ := pIdentity_64 ψ hT fun m _ => by simp [ψ]
  have hptImpl : ψ ∘ denInProof i = fun j => if j = i then 1 else 0 := by
    funext j; by_cases hj : j = i
    · simp [denInProof, hj]
    · simp [denInProof, hj, ψ]
  have key : ∀ j k, ψ (eval (denInProof i) (pderiv j (pderiv k (finsuppAntidiagUniv_2 δ)))) =
      eval (fun l => if l = i then 1 else 0) (pderiv j (pderiv k (sumEqAddSumCompl i δ))) := by
    intro j k
    rw [evalIdentity_141, hptImpl, ← pderiv_map, ← pderiv_map, hmapImpl]
  have e := congrArg ψ h
  rw [map_sub, map_mul, map_mul, key, key, key, key, map_zero] at e
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [sumEqAddSumCompl, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h1, h2, h12,
    h1.symm, h2.symm, h12.symm] at e

theorem evalIdentity_221 {i : Fin 3} {δ : ℕ} {p : CardSubmoduleCondition_2} (hp : p ∈ idealMvPolynomial_22 i δ) :
    ∃ (a : CardSubmoduleCondition_2) (b : Fin 3 → CardSubmoduleCondition_2), p = eval (denInProof i) (finsuppAntidiagUniv_2 δ) * a +
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ)) * b j := by
  obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  have hi : denInProof i i = 1 := by simp [denInProof]
  have euler : eval (denInProof i) (pderiv i (finsuppAntidiagUniv_2 δ)) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      denInProof i j * eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ)) = δ * eval (denInProof i) (finsuppAntidiagUniv_2 δ) := by
    have e := congrArg (eval (denInProof i)) (isHomogeneousInProof_55 δ).sum_X_mul_pderiv
    rw [map_sum, Fintype.sum_eq_add_sum_compl i, map_nsmul, nsmul_eq_mul] at e
    simp only [map_mul, eval_X, hi, one_mul] at e
    exact e
  refine ⟨a + c i * δ, fun j => c j - c i * denInProof i j, ?_⟩
  have hs : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ)) *
      (c j - c i * denInProof i j) = ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ)) -
      c i * ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), denInProof i j * eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_add_sum_compl i, hs]
  linear_combination (c i) * euler

end SumEqAddSumComplMemSpanInsertTheory

end Arithmetic.MilnorWood.PlaneCurves
