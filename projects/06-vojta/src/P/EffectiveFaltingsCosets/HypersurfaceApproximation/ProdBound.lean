module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.MvPolynomialDistinct

@[expose] public section

noncomputable section
namespace Arithmetic.V.PairForm.PosMatrixSubData
open AbcStatement NumberField MvPolynomial

theorem aevalEqAlgebraMap_3 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) : aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]

theorem oneBound_52 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

theorem oneBound_13 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using oneBound_52 w (n : ℤ)

theorem aevalLeOne_2 (w : FinitePlace F) {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1)
    (p : MvPolynomial σ ℤ) : w (aeval ξ p) ≤ 1 := by
  induction p using MvPolynomial.induction_on
  next a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact oneBound_52 w a
  next p q hp hq =>
    rw [map_add]
    exact (FinitePlace.add_le w _ _).trans (max_le hp hq)
  next p i hp =>
    rw [map_mul, aeval_X, map_mul]
    calc w (aeval ξ p) * w (ξ i) ≤ 1 * 1 := mul_le_mul hp (hξ i) (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1

theorem sumLeM (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, w (g i) ≤ M) : w (∑ i ∈ s, g i) ≤ M :=
  Finset.sum_induction g (fun v => w v ≤ M) (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem infinitePlaceNormEmbeddingEqEq (w : InfinitePlace F) (n : ℤ) : w (n : F) = |(n : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem nIdentity_6 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end primeAlgebraicNumbers

theorem aevalLeL_2 {σ : Type} (p : MvPolynomial σ ℤ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) (ξ : σ → F),
      (∀ i, w (ξ i) ≤ 1) → w (aeval ξ p) ≤ L := by
  induction p using MvPolynomial.induction_on
  next a =>
    refine ⟨|(a : ℝ)|, abs_nonneg _, ?_⟩
    intro F _ _ w ξ _
    exact (show w (aeval ξ (C a)) = |(a : ℝ)| by
      rw [aeval_C, algebraMap_int_eq, eq_intCast, infinitePlaceNormEmbeddingEqEq]).le
  next p q ihp ihq =>
    obtain ⟨L₁, h₁, hp⟩ := ihp
    obtain ⟨L₂, h₂, hq⟩ := ihq
    refine ⟨L₁ + L₂, add_nonneg h₁ h₂, ?_⟩
    intro F _ _ w ξ hξ
    rw [map_add]
    exact (w.1.add_le _ _).trans (add_le_add (hp F w ξ hξ) (hq F w ξ hξ))
  next p i ihp =>
    obtain ⟨L, hL, hp⟩ := ihp
    refine ⟨L, hL, ?_⟩
    intro F _ _ w ξ hξ
    rw [map_mul, aeval_X, map_mul]
    calc w (aeval ξ p) * w (ξ i) ≤ L * 1 := mul_le_mul (hp F w ξ hξ) (hξ i) (apply_nonneg _ _) hL
      _ = L := mul_one L

theorem aevalLeL {σ ι : Type} [Fintype ι] (p : ι → MvPolynomial σ ℤ) :
    ∃ L : ℕ, ∀ i (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) (ξ : σ → F),
      (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (p i)) ≤ L := by
  choose L hnGe hL using fun i => aevalLeL_2 (p i)
  refine ⟨⌈∑ i, L i⌉₊, ?_⟩
  intro i F _ _ w ξ hξ
  exact (hL i F w ξ hξ).trans
    ((Finset.single_le_sum (fun j _ => hnGe j) (Finset.mem_univ i)).trans (Nat.le_ceil _))

theorem prodBound_13 {F T L : Type} [Field F] [Fintype T] [Fintype L] (v : F → ℝ) (hv₀ : v 0 = 0)
    (hvImpl : ∀ x, x ≠ 0 → 0 < v x) (J : T → L → F) (h : ∃ a, ∏ l, J a l ≠ 0) :
    ∃ a, (∀ l, J a l ≠ 0) ∧ ∀ a', ∏ l, v (J a' l) ≤ ∏ l, v (J a l) := by
  obtain ⟨a₀, h₀⟩ := h
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => ∏ l, v (J a l)) ⟨a₀, Finset.mem_univ _⟩
  refine ⟨a, fun l hl => ?_, fun a' => ha a' (Finset.mem_univ _)⟩
  have hpos : 0 < ∏ l, v (J a₀ l) :=
    Finset.prod_pos fun l _ => hvImpl _ (Finset.prod_ne_zero_iff.1 h₀ l (Finset.mem_univ _))
  have h0 : ∏ l, v (J a l) = 0 := Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, hv₀])
  have := ha a₀ (Finset.mem_univ _)
  linarith

end Arithmetic.V.PairForm.PosMatrixSubData
