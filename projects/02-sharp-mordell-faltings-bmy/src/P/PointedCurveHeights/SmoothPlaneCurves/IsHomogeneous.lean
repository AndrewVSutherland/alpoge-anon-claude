import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomial

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.NumberFieldFinrankCondition_15.CoeTsubCastChooseTwoTheory

open CardFinsuppAntidiagNatEqChooseCastTheory

variable {R : Type*} [CommRing R]

private theorem unfoldSumUnivThreeLt {α μ : Fin 3 →₀ ℕ} {j : Fin 3}
    (hμ : ∑ i, μ i = ∑ i, α i + 1) (h : arithmeticInProof_139 α μ = j) : α j < μ j := by
  unfold arithmeticInProof_139 at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hμ
  split_ifs at h with h0 h1 <;> subst h
  · exact h0
  · exact h1
  · simp only [not_lt] at h0 h1
    show α 2 < μ 2
    omega

private theorem isHomogeneousInProof_83 {n : ℕ} {α : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    (mvPolynomialInProof_280 n α F j).IsHomogeneous (n - (α j + 1)) := by
  unfold mvPolynomialInProof_280
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  split_ifs with h
  · rw [Finset.mem_finsuppAntidiag] at hμ
    have hlt := unfoldSumUnivThreeLt (hμ.1.trans hα.symm) h
    refine isHomogeneous_monomial _ ?_
    have hsum := hμ.1
    rw [Fin.sum_univ_three] at hsum
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    rw [Fin.sum_univ_three] at hα
    fin_cases j <;> simp at hlt ⊢ <;> omega
  · exact isHomogeneous_zero _ _ _

private theorem detIsHomogeneous_6 {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)}
    {d : Fin 3 → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (d 0 + d 1 + d 2) := by
  have e : ∀ {p : MvPolynomial (Fin 3) R} {a b : ℕ}, p.IsHomogeneous a → a = b →
      p.IsHomogeneous b := fun h e => e ▸ h
  rw [det_fin_three]
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact e (((h _ _).mul (h _ _)).mul (h _ _)) (by omega)

theorem isHomogeneousInProof_39 {δ : ℕ} (hδ : 2 ≤ δ) {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (r : UnivImageCarrier δ) :
    (mvPolynomialInProof_347 δ G r).IsHomogeneous (2 * δ - 4) := by
  rcases r with ⟨i, β, hβ⟩ | ⟨α, hα⟩
  · unfold univImage_6 at hβ
    split_ifs at hβ with h3
    · rw [Finset.mem_finsuppAntidiag] at hβ
      have := (isHomogeneous_monomial (1 : R)
        (show β.degree = δ - 3 by rw [Finsupp.degree_eq_sum]; exact hβ.1)).mul (hG.pderiv (i := i))
      simp only [mvPolynomialInProof_347]
      convert this using 1
      omega
    · simp at hβ
  · rw [Finset.mem_finsuppAntidiag] at hα
    have hα' : ∑ i, α i = δ - 2 := hα.1
    have hα3 : α 0 + α 1 + α 2 = δ - 2 := by rw [← Fin.sum_univ_three]; exact hα'
    simp only [mvPolynomialInProof_347]
    have := detIsHomogeneous_6 (M := matrixMvPolynomial_12 (δ - 1) α fun i => pderiv i G)
      (d := fun j => δ - 1 - (α j + 1)) (fun i j => isHomogeneousInProof_83 (by omega) _ j)
    convert this using 1
    omega

private def CoeffIsHomogeneousCondition (k : ℕ) (p : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) :
    Prop :=
  ∀ γ, (p.coeff γ).IsHomogeneous k

variable {p q : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)} {k l : ℕ}

private theorem CoeffIsHomogeneousCondition.add (hp : CoeffIsHomogeneousCondition k p) (hq : CoeffIsHomogeneousCondition k q) :
    CoeffIsHomogeneousCondition k (p + q) := fun γ => (hp γ).add (hq γ)

private theorem CoeffIsHomogeneousCondition.intermediateFieldGt (hp : CoeffIsHomogeneousCondition k p) (hq : CoeffIsHomogeneousCondition k q) :
    CoeffIsHomogeneousCondition k (p - q) := fun γ => by
  rw [MvPolynomial.coeff_sub]; exact (hp γ).sub (hq γ)

private theorem CoeffIsHomogeneousCondition.mul (hp : CoeffIsHomogeneousCondition k p) (hq : CoeffIsHomogeneousCondition l q) :
    CoeffIsHomogeneousCondition (k + l) (p * q) := fun γ => by
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem sumMembership_91 {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))
    (h : ∀ i ∈ s, CoeffIsHomogeneousCondition k (f i)) : CoeffIsHomogeneousCondition k (∑ i ∈ s, f i) := fun γ => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi γ

private theorem monomialInProof_11 {s : Fin 3 →₀ ℕ} {a : MvPolynomial (Fin 3 →₀ ℕ) ℤ}
    (ha : a.IsHomogeneous k) : CoeffIsHomogeneousCondition k (monomial s a) := fun γ => by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [ha, isHomogeneous_zero _ _ _]

private theorem CoeffIsHomogeneousCondition.evalGt_2 (hp : CoeffIsHomogeneousCondition k p) (i : Fin 3) :
    CoeffIsHomogeneousCondition k (pderiv i p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine sumMembership_91 _ _ fun s _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine monomialInProof_11 ?_
  rw [← nsmul_eq_mul', ← mem_homogeneousSubmodule]
  exact nsmul_mem ((mem_homogeneousSubmodule _ _).2 (hp s)) _

private theorem CoeffIsHomogeneousCondition.mvPolynomialInProof_280 (hp : CoeffIsHomogeneousCondition k p) (n : ℕ)
    (α : Fin 3 →₀ ℕ) (j : Fin 3) : CoeffIsHomogeneousCondition k (mvPolynomialInProof_280 n α p j) := by
  unfold CardFinsuppAntidiagNatEqChooseCastTheory.mvPolynomialInProof_280
  refine sumMembership_91 _ _ fun μ _ => ?_
  split_ifs
  · exact monomialInProof_11 (hp μ)
  · exact fun _ => isHomogeneous_zero _ _ _

private theorem detInProof_22
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))}
    (h : ∀ i j, CoeffIsHomogeneousCondition 1 (M i j)) : CoeffIsHomogeneousCondition 3 M.det := by
  rw [det_fin_three]
  refine CoeffIsHomogeneousCondition.intermediateFieldGt (CoeffIsHomogeneousCondition.add (CoeffIsHomogeneousCondition.add
    (CoeffIsHomogeneousCondition.intermediateFieldGt (CoeffIsHomogeneousCondition.intermediateFieldGt ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact ((h _ _).mul (h _ _)).mul (h _ _)

private theorem sumMembershipMonomial (δ : ℕ) : CoeffIsHomogeneousCondition 1 (mvPolynomialInProof_287 δ) :=
  sumMembership_91 _ _ fun _ _ => monomialInProof_11 (isHomogeneous_X _ _)

private def inlInr_109 {δ : ℕ} : UnivImageCarrier δ → ℕ
  | .inl _ => 1
  | .inr _ => 3

private theorem inlInr_131 (δ : ℕ) (r : UnivImageCarrier δ) :
    CoeffIsHomogeneousCondition (inlInr_109 r) (mvPolynomialInProof_347 δ (mvPolynomialInProof_287 δ) r) := by
  rcases r with ⟨i, β⟩ | α
  · have := (monomialInProof_11 (s := β.1) (isHomogeneous_one _ _)).mul
      ((sumMembershipMonomial δ).evalGt_2 i)
    simpa [mvPolynomialInProof_347, inlInr_109] using this
  · exact detInProof_22 fun i j => ((sumMembershipMonomial δ).evalGt_2 i).mvPolynomialInProof_280 _ _ _

private theorem inlInrEqPow {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ c, inlInr_109 (equivOfCardEqCardIdentity δ c) = 3 * (δ - 1) ^ 2 := by
  rw [Equiv.sum_comp (equivOfCardEqCardIdentity δ) inlInr_109, Fintype.sum_sum_type]
  simp only [inlInr_109, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, mul_one, univImageEqRange, univImageEqAdd]
  rcases Nat.lt_or_ge δ 3 with h | h
  · obtain rfl : δ = 2 := by omega
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 * 3 : ℕ) : ℚ) = ((3 * (k + 2) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [key, key]; push_cast; ring
    exact_mod_cast this

theorem isHomogeneousInProof_35 {δ : ℕ} (hδ : 2 ≤ δ) :
    (mvPolynomialInProof_323 δ).IsHomogeneous (3 * (δ - 1) ^ 2) := by
  have hentry : ∀ c γ, ((matrixInProof_463 δ (mvPolynomialInProof_287 δ)) c γ).IsHomogeneous
      (inlInr_109 (equivOfCardEqCardIdentity δ c)) :=
    fun c γ => inlInr_131 δ (equivOfCardEqCardIdentity δ c) γ.1
  rw [← inlInrEqPow hδ]
  unfold mvPolynomialInProof_323
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  refine zsmul_mem ?_ _
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => matrixInProof_463 δ (mvPolynomialInProof_287 δ) (σ i) i)
    (fun i => inlInr_109 (equivOfCardEqCardIdentity δ (σ i))) (fun i _ => hentry _ _)
  rwa [Equiv.sum_comp σ (fun c => inlInr_109 (equivOfCardEqCardIdentity δ c))] at this

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.NumberFieldFinrankCondition_15.CoeTsubCastChooseTwoTheory
