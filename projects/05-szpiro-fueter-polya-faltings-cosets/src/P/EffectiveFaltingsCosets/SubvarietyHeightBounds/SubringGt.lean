module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.MvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_7
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {E : Type} [Field E] [Algebra k E]

private theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem aevalEqZero_131 (G : ω.GroupLaw) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous σ) {P Q : G.Point E} {x y : Fin (r + 1) → E} (hx : P.SrcCompatAevalIffTgtData x) (hy : Q.SrcCompatAevalIffTgtData y)
    (hPQ : (P - Q).subringInProof_3 σ) (i : ι') (j : Fin G.n) : aeval x (mvPolynomialInProof_292 (σ i) (G.law j) y) = 0 := by
  obtain ⟨e, he⟩ := hσ i
  rw [aevalIdentity_403]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h0 : (fun l => aeval (Sum.elim x y) (G.law j l)) = 0
  · obtain ⟨z, hz⟩ : ∃ z, (P - Q).SrcCompatAevalIffTgtData z := ⟨_, LogForms.Point.repInProof _⟩
    have h1 := aevalEqAlgebraMap_2 he (0 : E) z
    rw [zero_smul, (hz.subringIffEval hσ).1 hPQ i, mul_zero] at h1
    rw [h0]
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs : (P - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P Q x y hx hy j l hl
    exact (hs.subringIffEval hσ).1 hPQ i

theorem subringInProof_288 (hρ : Homogeneous ρ) (G : ω.GroupLaw) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous σ) {P' Q : G.Point E} {x y : Fin (r + 1) → E} (hx : P'.SrcCompatAevalIffTgtData x) (hy : Q.SrcCompatAevalIffTgtData y)
    (h : ∀ i j, aeval x (mvPolynomialInProof_292 (σ i) (G.law j) y) = 0) : (P' - Q).subringInProof_3 σ := by
  obtain ⟨j, l, hjl⟩ := G.complete E P' Q x y hx hy
  have hs : (P' - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P' Q x y hx hy j l hjl
  refine (hs.subringIffEval hσ).2 fun i => ?_
  have := h i j
  rw [aevalIdentity_403] at this
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using this

theorem mvPolynomialEqZero_5 [Infinite E] (hρ : Homogeneous ρ) (G : ω.GroupLaw)
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : Homogeneous σ) {P Q : G.Point E} {x y : Fin (r + 1) → E}
    (hx : P.SrcCompatAevalIffTgtData x) (hy : Q.SrcCompatAevalIffTgtData y) (hPQ : (P - Q).subringInProof_3 σ) (i : ι') (j : Fin G.n) (d : ℕ) :
    aeval x (homogeneousComponent d (mvPolynomialInProof_292 (σ i) (G.law j) y)) = 0 := by
  set p := mvPolynomialInProof_292 (σ i) (G.law j) y
  have hsum : ∀ t : E, aeval (t • x) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * aeval x (homogeneousComponent d p) := by
    intro t
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous d p) t x
  set F : Polynomial E := ∑ d ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (aeval x (homogeneousComponent d p)) * Polynomial.X ^ d with hArgIdentity
  have hF : ∀ t, F.eval t = aeval (t • x) p := by
    intro t
    simp only [hArgIdentity, hsum, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.diff (Set.finite_singleton (0 : E))).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact aevalEqZero_131 G hσ (hx.smul ht) hy hPQ i j
  by_cases hd : d ≤ p.totalDegree
  · have := congrArg (fun q : Polynomial E => q.coeff d) hF0
    simp only [hArgIdentity, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at this
    simpa [Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]

theorem subringGt_14 (hρ : Homogeneous ρ) (G : ω.GroupLaw) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous σ) (f : E →ₐ[k] E) {P Q : G.Point E} {x y : Fin (r + 1) → E} (hx : P.SrcCompatAevalIffTgtData x)
    (hfx : ∀ l, f (x l) = x l) (hy : Q.SrcCompatAevalIffTgtData y) (hPQ : (P - Q).subringInProof_3 σ) :
    ∃ Q' : G.Point E, Q'.SrcCompatAevalIffTgtData (fun l => f (y l)) ∧ (P - Q').subringInProof_3 σ := by
  refine ⟨G.map hρ f Q, G.pointGtHIdentityGt hρ f hy, ?_⟩
  have hP : G.map hρ f P = P := by
    refine LogForms.Point.SrcCompatAevalIffTgtData.ext ?_ hx
    have := G.pointGtHIdentityGt hρ f hx
    simpa only [hfx] using this
  obtain ⟨z, hz⟩ : ∃ z, (P - Q).SrcCompatAevalIffTgtData z := ⟨_, LogForms.Point.repInProof _⟩
  have hfz := G.pointGtHIdentityGt hρ f hz
  rw [map_sub, hP] at hfz
  refine (hfz.subringIffEval hσ).2 fun i => ?_
  have hcomp := congrArg (fun φ : MvPolynomial (Fin (r + 1)) k →ₐ[k] E => φ (σ i)) (MvPolynomial.comp_aeval z f)
  simp only [AlgHom.comp_apply] at hcomp
  rw [← hcomp, (hz.subringIffEval hσ).1 hPQ i, map_zero]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_7
