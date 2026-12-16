import P.AbcPolynomialMethod.GrowthSteps.MvPolynomial

noncomputable section

namespace ExplicitBounds.WittVectorMonotoneTheory
open WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private theorem evalInProof_17 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A}
    (h : SharpInequalityReduction.CoeffCondition_7 m a b) : SharpInequalityReduction.CoeffCondition_7 m (f.eval a) (f.eval b) := by
  rw [addIffWittVector] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

private theorem verschiebungInProof {j : ℕ} (θ t : WittVector p A) :
    SharpInequalityReduction.CoeffCondition_7 j (θ + verschiebung^[j] t) θ := by
  have hz : SharpInequalityReduction.CoeffCondition_7 j (verschiebung^[j] t) 0 := fun i hi => by
    rw [iterate_verschiebung_coeff_eq_zero _ hi, zero_coeff]
  rw [addIffWittVector] at hz ⊢
  rw [map_add, hz, map_zero, add_zero]

private theorem evalIdentity_472 [CharP A p] (g : Polynomial (WittVector p A))
    {j : ℕ} (hj : 0 < j) {θ : WittVector p A} (h0 : SharpInequalityReduction.CoeffCondition_7 j (g.eval θ) 0) (t :
        WittVector p A) :
    (g.eval (θ + verschiebung^[j] t)).coeff j =
      (g.eval θ).coeff j + t.coeff 0 * ((Polynomial.derivative g).eval θ).coeff 0 ^ p ^ j := by
  obtain ⟨k, hk⟩ := g.binomExpansion θ (verschiebung^[j] t)
  have hs := eq_iterate_verschiebung (x := g.eval θ) fun i hi => (h0 i hi).trans (zero_coeff _ _ _)
  have he : g.eval (θ + verschiebung^[j] t) = verschiebung^[j] ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) := by
    rw [hk, iterate_map_add, iterate_map_add, ← iterate_verschiebung_mul_left,
      ← iterate_verschiebung_mul_left, ← hs]
    ring
  have hc := iterate_verschiebung_coeff (p := p) ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) j 0
  rw [zero_add] at hc
  rw [he, hc]
  simp only [add_coeff_zero, mul_coeff_zero, iterate_frobenius_coeff, shift_coeff, add_zero,
    iterate_verschiebung_coeff_eq_zero _ hj, zero_mul, mul_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

private def wittVector_108 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) :
    WittVector p A :=
  θ + verschiebung^[j] (teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

private theorem evalWittVector_11 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A} (h0 : SharpInequalityReduction.CoeffCondition_7 j (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    SharpInequalityReduction.CoeffCondition_7 (j + 1) (g.eval (wittVector_108 g j θ)) 0 ∧ SharpInequalityReduction.CoeffCondition_7 j (wittVector_108 g j θ)
        θ := by
  refine ⟨fun i hi => ?_, verschiebungInProof _ _⟩
  rcases Nat.lt_or_ge i j with hij | hij
  · exact evalInProof_17 g (verschiebungInProof _ _) i hij |>.trans (h0 i hij)
  · obtain rfl : i = j := by omega
    rw [wittVector_108, evalIdentity_472      g hj h0, teichmuller_coeff_zero, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, zero_coeff]
    ring

private def wittVector_80 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) :
    ℕ → WittVector p A
  | 0 => θ
  | k + 1 => wittVector_108 g (n + k) (wittVector_80 g n θ k)

private theorem evalEqPolynomial_7 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A} (h0 : SharpInequalityReduction.CoeffCondition_7 n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    SharpInequalityReduction.CoeffCondition_7 (n + k) (g.eval (wittVector_80 g n θ k)) 0 ∧ SharpInequalityReduction.CoeffCondition_7 n (wittVector_80 g n
        θ k) θ ∧
      ((Polynomial.derivative g).eval (wittVector_80 g n θ k)).coeff 0 =
        ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := evalWittVector_11 g (by omega) ih1 (ih3 ▸ hu)
    refine ⟨s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact evalInProof_17 _ (fun i hi => s2 i (by omega)) 0 one_pos

private theorem wittVector_110 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ}
    (hn : 0 < n) {θ : WittVector p A} (h0 : SharpInequalityReduction.CoeffCondition_7 n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ} (existsDenCast : k ≤ l) :
    SharpInequalityReduction.CoeffCondition_7 (n + k) (wittVector_80 g n θ l) (wittVector_80 g n θ k) := by
  induction l, existsDenCast using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l existsDenCast ih =>
    obtain ⟨h1, -, h3⟩ := evalEqPolynomial_7 g hn h0 hu l
    have s := (evalWittVector_11 g (by omega) h1 (h3 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem wittVectorWittVector_2 : PrimeCharPCondition_139 := by
  intro p _ A _ _ n g θ hn h0 hu
  set θ' : WittVector p A := WittVector.mk p fun i => (wittVector_80 g n θ (i + 1)).coeff i
  have hIcoMembership (m : ℕ) : SharpInequalityReduction.CoeffCondition_7 (m + 1) θ' (wittVector_80 g n θ (m + 1)) := fun i hi =>
    (wittVector_110 g hn h0 hu (k := i + 1) (by omega) i (by omega)).symm
  refine ⟨θ', WittVector.ext fun i => ?_, fun i hi => ?_⟩
  · rw [evalInProof_17 g (hIcoMembership i) i i.lt_succ_self, (evalEqPolynomial_7 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (evalEqPolynomial_7 g hn h0 hu (i + 1)).2.1 i hi

end ExplicitBounds.WittVectorMonotoneTheory
