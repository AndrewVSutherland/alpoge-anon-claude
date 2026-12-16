import P.VojtaSharpForm.GermDepthBounds.Depth

noncomputable section
namespace Arithmetic.V.SharpForm.OneCondition
open MvPolynomial Arithmetic.V.EffectiveForm

variable {σ τ : Type} (d : ℕ)

def mvPolynomialInProof_424 (n : ℕ) (s : σ) (v : τ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ :=
  X (.inr v) ^ n + ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), X (.inl (s, k)) * X (.inr v) ^ (k : ℕ)

theorem boundedDegreeMvPolynomial_46 (hB : MvPolynomialBoundedDegreeCondition) {n : ℕ} (hn : n ≤ d) (s : σ) (v : τ) :
    Bounded (2 * d + 1) (mvPolynomialInProof_424 d n s v) := by
  have mono : ∀ {g g' : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, g ≤ g' → Bounded g P → Bounded g' P :=
    fun h hP => (hB _ Unit _ _ _ 0).1 h hP
  have hX : ∀ i, Bounded 1 (X i : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := (hB _ Unit 0 0 0 0).2.2.1
  have hpowImpl : ∀ {g : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, Bounded g P → ∀ k, Bounded (k * g) (P ^ k) :=
    fun hP => (hB _ Unit _ 0 _ 0).2.2.2.2.2.2.2.1 hP
  have hxv : ∀ k, Bounded k (X (.inr v) ^ k : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := fun k => by
    simpa using hpowImpl (hX (.inr v)) k
  have htermImpl : ∀ k : Fin d, Bounded d (X (.inl (s, k)) * X (.inr v) ^ (k : ℕ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) :=
    fun k => mono (by omega) ((hB _ Unit 1 k _ _).2.2.2.2.2.2.1 (hX _) (hxv k))
  have hsum := ((hB ((σ × Fin d) ⊕ τ) (Fin d) d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.univ.filter fun k : Fin d => (k : ℕ) < n) _ fun k _ => htermImpl k).1
  have hcard : (Finset.univ.filter fun k : Fin d => (k : ℕ) < n).card ≤ d :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h1 : Bounded (2 * d) (X (.inr v) ^ n : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := mono (by omega) (hxv n)
  exact (hB _ Unit (2 * d) 0 _ _).2.2.2.2.2.1 h1 (mono (by omega) hsum)

theorem pderivEqZero_17 (n : ℕ) (s : σ) {u v : τ} (h : u ≠ v) : pderiv (.inr u) (mvPolynomialInProof_424 d n s v) = 0 := by
  classical
  simp [mvPolynomialInProof_424, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Ne.symm h]

theorem rangeIdentity_42 {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n ≤ d) (g : ℕ → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), g k = ∑ i ∈ Finset.range n, g i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < n then g i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem aevalEqZero_56 (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (mvPolynomialInProof_424 (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v) = 0 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have h0 := minpoly.aeval ℚ (x s)
  rw [hm.as_sum] at h0
  simp only [mvPolynomialInProof_424, map_add, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, hw]
  rw [rangeIdentity_42 _ hn (fun k => algebraMap ℚ F ((minpoly ℚ (x s)).coeff k) * x s ^ k)]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_finsetSum] using h0

theorem aevalNeZero_37 (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (pderiv (.inr v) (mvPolynomialInProof_424 (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v)) ≠ 0 := by
  classical
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have hsep := (Algebra.IsSeparable.isSeparable ℚ (x s)).aeval_derivative_ne_zero (minpoly.aeval ℚ (x s))
  rw [hm.as_sum] at hsep
  simp only [mvPolynomialInProof_424, map_add, map_sum, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Pi.single_apply]
  simp [hw]
  rw [rangeIdentity_42 _ hn (fun k => ((minpoly ℚ (x s)).coeff k : F) * ((k : F) * x s ^ (k - 1)))]
  simp [Polynomial.derivative_X_pow] at hsep
  convert hsep using 3

end Arithmetic.V.SharpForm.OneCondition
