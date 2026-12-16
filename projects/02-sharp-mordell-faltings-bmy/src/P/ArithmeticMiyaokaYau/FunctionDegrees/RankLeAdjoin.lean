import P.ArithmeticMiyaokaYau.FunctionDegrees.LinearIndependentGtPow

noncomputable section
namespace Arithmetic.EffectiveFormImpl.OfCompSumPreimageTheory
open FunctionFieldCurves IntermediateField
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)

include L in
theorem algebraicIndependentElim_4 {x y : K} (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → k)
    (hs : ∀ p ∈ s, p.2 < Module.finrank k⟮x⟯ K)
    (h0 : ∑ p ∈ s, g p • (x ^ p.1 * y ^ p.2) = 0) : ∀ p ∈ s, g p = 0 := by
  have hli := linearIndependentGtPow_6 L hxc htop
  let f : ℕ × Fin (Module.finrank k⟮x⟯ K) → ℕ × ℕ := fun q => (q.1, q.2)
  have hf : Set.InjOn f (f ⁻¹' ↑s) := by
    intro a _ b _ hab
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Fin.ext hab.2)
  have hsum : ∑ q ∈ s.preimage f hf, g (f q) • (x ^ q.1 * y ^ (q.2 : ℕ)) = 0 := by
    rw [← h0]
    exact Finset.sum_preimage f s hf (fun p => g p • (x ^ p.1 * y ^ p.2)) (by
      intro p hp hnot; exact absurd ⟨(p.1, ⟨p.2, hs p hp⟩), rfl⟩ hnot)
  have := (linearIndependent_iff'.mp hli) (s.preimage f hf) (fun q => g (f q)) hsum
  intro p hp
  have hq : ((p.1, ⟨p.2, hs p hp⟩) : ℕ × Fin (Module.finrank k⟮x⟯ K)) ∈ s.preimage f hf := by
    rw [Finset.mem_preimage]; exact hp
  exact this _ hq

omit [IrreducibleSubmoduleCondition k K] in
theorem mvPolynomialEqSupport_14 (x y : K) (G : MvPolynomial (Fin 2) k) :
    MvPolynomial.aeval ![x, y] G = ∑ d ∈ G.support, G.coeff d • (x ^ d 0 * y ^ d 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, Algebra.smul_def]
  simp

theorem dEqFinsupp (d : Fin 2 →₀ ℕ) : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i; fin_cases i <;> simp

include L in
theorem rankLeAdjoin {x y : K} (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (G : MvPolynomial (Fin 2) k) (hG : G ≠ 0) (n : ℕ)
    (hd : G.totalDegree ≤ n) (h0 : MvPolynomial.aeval ![x, y] G = 0) :
    Module.finrank k⟮x⟯ K ≤ n := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨d, hd0Impl⟩ : G.support.Nonempty :=
    Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty])
  let e : (Fin 2 →₀ ℕ) → ℕ × ℕ := fun d => (d 0, d 1)
  have he : Set.InjOn e ↑G.support := by
    intro a _ b _ h
    simp only [e, Prod.mk.injEq] at h
    rw [dEqFinsupp a, dEqFinsupp b, h.1, h.2]
  let g : ℕ × ℕ → k := fun p => G.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
  have hsum : ∑ p ∈ G.support.image e, g p • (x ^ p.1 * y ^ p.2) = 0 := by
    rw [Finset.sum_image (by intro a ha b hb hab; exact he ha hb hab), ← h0, mvPolynomialEqSupport_14]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [g, e]
    rw [← dEqFinsupp d]
  have hs : ∀ p ∈ G.support.image e, p.2 < Module.finrank k⟮x⟯ K := by
    intro p hp
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hp
    have := MvPolynomial.le_totalDegree hd'
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    simp only [e]; omega
  have := algebraicIndependentElim_4 L hxc htop _ g hs hsum (e d) (Finset.mem_image_of_mem e hd0Impl)
  simp only [g, e] at this
  rw [← dEqFinsupp d] at this
  exact (MvPolynomial.mem_support_iff.mp hd0Impl) this

end Arithmetic.EffectiveFormImpl.OfCompSumPreimageTheory
