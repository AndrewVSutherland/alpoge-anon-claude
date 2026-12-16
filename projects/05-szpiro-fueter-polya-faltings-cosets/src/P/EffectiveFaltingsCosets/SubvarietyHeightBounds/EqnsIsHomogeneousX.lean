module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.InteriorDim

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

variable (S) in
def eqnsInProof (ω : LogForms ρ) : LogForms (eqns (S := S) ρ) where
  M := ω.M + 1
  g := ω.g + Fintype.card (S × Fin 2)
  c := coeff ω
  Λ := dimInProof_10 ω.Λ
  homogeneous := finSuccEquivCoeff ω
  unit := valueNeZero_232 ω
  radial := logValueEqZero ω
  glue := interiorDim ω

theorem aevalEqAlgebraMap_2 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem homogeneousEqns (hρ : Homogeneous ρ) : Homogeneous (eqns (S := S) ρ) := by
  rintro (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
  · obtain ⟨e, he⟩ := hρ i
    exact ⟨e, he.rename_isHomogeneous⟩
  · fin_cases t
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩
    · exact ⟨1, ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩

@[simp] theorem aevalEqInlIdentity {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (c : S → F)
    (p : Fin (r + 1) × CorollariesLogCotangentCarrier S) : aeval (isHomogeneousEqEval_2 z c) (Y p : MvPolynomial _ k) = z p.1 * inlIdentity c p.2 := by
  simp [Y, isHomogeneousEqEval_2]

theorem aevalEqZero_90 {F : Type} [Field F] [Algebra k F] (hρ : Homogeneous ρ) {z : Fin (r + 1) → F}
    (hz : ∀ i, aeval z (ρ i) = 0) {c : S → F} (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) (i : rowInProof S r ι) :
    aeval (isHomogeneousEqEval_2 z c) (eqns ρ i) = 0 := by
  rcases i with (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · simp only [eqns, map_sub, map_mul, aevalEqInlIdentity]
    ring
  · obtain ⟨e, he⟩ := hρ i
    simp only [eqns, aeval_rename]
    have hf : isHomogeneousEqEval_2 z c ∘ (fun m => oneLeValuation S r (m, κ)) = inlIdentity c κ • z := by
      funext m
      simp [isHomogeneousEqEval_2, mul_comm]
    rw [hf, aevalEqAlgebraMap_2 he, hz i, mul_zero]
  · have h1 : (1 : F) - c s ≠ 0 := sub_ne_zero.2 (hc1 s).symm
    have h0 := hc0 s
    fin_cases t
    · simp [eqns, hNeBoundedDegree, inlIdentity]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h0
    · simp [eqns, hNeBoundedDegree, inlIdentity]
      ring
    · simp [eqns, hNeBoundedDegree, inlIdentity]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h1

theorem interiorDim_2 {F : Type} [Field F] {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {z : Fin (r + 1) → F}
    (hz : Interior Λ z) (c : S → F) : Interior (dimInProof_10 Λ) (isHomogeneousEqEval_2 z c) := by
  obtain ⟨o, hΛ, ho⟩ := hz
  refine ⟨oneLeValuation S r (o, none), ?_, by simpa [isHomogeneousEqEval_2, inlIdentity] using ho⟩
  ext j
  simp [dimInProof_10, hΛ]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
