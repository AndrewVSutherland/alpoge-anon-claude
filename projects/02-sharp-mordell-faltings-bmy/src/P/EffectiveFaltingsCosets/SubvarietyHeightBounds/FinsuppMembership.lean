module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Coeff
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open MvPolynomial
variable {r : ℕ} {ι' : Type} {F : Type} [Field F] [DecidableEq F]

abbrev ArithmeticHyperbolicCarrier (σ : ι' → MvPolynomial (Fin (r + 1)) F) : Type :=
  (i : ι') × ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)

def elimCoeff_3 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (s : ArithmeticHyperbolicCarrier σ) : F := (σ s.1).coeff s.2

def supportCoeff_4 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (i : ι') (α : Fin (r + 1) →₀ ℕ) : Option (ArithmeticHyperbolicCarrier σ × Fin 4) :=
  if h : α ∈ (σ i).support ∧ (σ i).coeff α ≠ 1 then some (⟨i, α, Finset.mem_filter.2 h⟩, 0) else none

variable [Fintype ι'] [DecidableEq ι']

def finsuppMembership (k : Type) [Field k] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (p : Fin (r + 1) × ι') :
    MvPolynomial (Fin (dim (ArithmeticHyperbolicCarrier σ) r + 1)) k :=
  ∑ α ∈ (σ p.2).support, Y (p.1, supportCoeff_4 σ p.2 α) * ∏ m, Y (m, none) ^ α m

variable {k : Type} [Field k]

theorem homogeneousFinsuppMembership {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hσ : Homogeneous σ) :
    Homogeneous (finsuppMembership k σ) := by
  rintro ⟨l, i⟩
  obtain ⟨e, he⟩ := hσ i
  refine ⟨1 + e, ?_⟩
  simp only [finsuppMembership, Y]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hdegImpl : ∑ m, α m = e := by
    have := he (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have := (isHomogeneous_X k (oneLeValuation _ r (l, supportCoeff_4 σ i α))).mul
    (IsHomogeneous.prod Finset.univ (fun m => (X (oneLeValuation _ r (m, none)) : MvPolynomial _ k) ^ α m)
      (fun m => 1 * α m) fun m _ => (isHomogeneous_X _ _).pow _)
  simpa [hdegImpl] using this

theorem aevalIdentity_393 [Algebra k F] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (z : Fin (r + 1) → F)
    (p : Fin (r + 1) × ι') : aeval (isHomogeneousEqEval_2 z (elimCoeff_3 σ)) (finsuppMembership k σ p) = z p.1 * aeval z (σ p.2) := by
  have hvImpl : ∀ α ∈ (σ p.2).support, inlIdentity (elimCoeff_3 σ) (supportCoeff_4 σ p.2 α) = (σ p.2).coeff α := by
    intro α hα
    by_cases h1 : (σ p.2).coeff α = 1
    · simp [supportCoeff_4, h1, inlIdentity]
    · simp [supportCoeff_4, hα, h1, inlIdentity, elimCoeff_3]
  have hnone : inlIdentity (elimCoeff_3 σ) (none : CorollariesLogCotangentCarrier (ArithmeticHyperbolicCarrier σ)) = 1 := rfl
  simp only [finsuppMembership, Y, map_sum, map_mul, map_prod, map_pow, aeval_X]
  simp only [isHomogeneousEqEval_2, Equiv.symm_apply_apply, hnone, mul_one]
  conv_rhs => rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hvImpl α hα]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem aevalEqZero_51 {K : Type} [Field K] [Algebra k K] [Algebra F K] (σ : ι' → MvPolynomial (Fin (r + 1)) F)
    (x : Fin (dim (ArithmeticHyperbolicCarrier σ) r + 1) → K) (o : Fin (r + 1)) (ho : x (oneLeValuation _ r (o, none)) = 1)
    (hc : ∀ s, x (oneLeValuation _ r (o, some (s, 0))) = algebraMap F K (elimCoeff_3 σ s))
    (hx : ∀ i, aeval x (finsuppMembership k σ (o, i)) = 0) (i : ι') :
    aeval (fun l => x (oneLeValuation _ r (l, none))) (σ i) = 0 := by
  have hvImpl : ∀ α ∈ (σ i).support, x (oneLeValuation _ r (o, supportCoeff_4 σ i α)) = algebraMap F K ((σ i).coeff α) := by
    intro α hα
    by_cases h1 : (σ i).coeff α = 1
    · simp [supportCoeff_4, h1, ho]
    · simp [supportCoeff_4, hα, h1, hc, elimCoeff_3]
  have h := hx i
  simp only [finsuppMembership, Y, map_sum, map_mul, map_prod, map_pow, aeval_X] at h
  rw [← h, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  exact Finset.sum_congr rfl fun α hα => by rw [hvImpl α hα]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
