module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubmoduleMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AevalToRingHomCondition

theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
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

theorem aevalIdentity_52 {σ τ S : Type} [CommRing S] [Algebra k S] (f : τ → S) (g : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) : aeval f (aeval g p) = aeval (fun i => aeval f (g i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem idealEqAeval_2 {σ : Type} (J : Ideal (MvPolynomial (Fin (r + 1)) k)) (f : σ → MvPolynomial (Fin (r + 1)) k)
    (p : MvPolynomial σ k) : Ideal.Quotient.mk J (aeval f p) = aeval (fun i => Ideal.Quotient.mk J (f i)) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, comp_aeval]

theorem aevalIdentity_864 {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : ∀ j, aeval x (ρ j) = 0) {p q : MvPolynomial (Fin (r + 1)) k} (h : p - q ∈ Ideal.span (Set.range ρ)) :
    aeval x p = aeval x q := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.2 (hx j)
  have := RingHom.mem_ker.1 (hle h)
  rwa [map_sub, sub_eq_zero] at this

theorem isHomogeneousInProof_22 {σ : Type} {p : MvPolynomial σ k} {m n : ℕ} (h : p.IsHomogeneous m) (e : m = n) :
    p.IsHomogeneous n :=
  e ▸ h

variable (F : AevalToRingHomCondition ρ)

theorem isHomogeneousInProof_52 (d : Fin (F.r₁ + 1)) : (F.Φ d).IsHomogeneous F.D := by
  rw [F.eq_mul d]
  exact isHomogeneousInProof_22 ((isHomogeneous_X k (F.chartImpl d)).mul (F.isHomogeneousInProof_27 d))
    (by have := F.pos; omega)

theorem mvPolynomialIsHomogeneous_71 (b l : Fin (r + 1)) :
    (X l * X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (1 * F.D) := by
  exact isHomogeneousInProof_22 ((isHomogeneous_X k l).mul
    (show (X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (F.D - 1) from isHomogeneous_X_pow _ _))
    (by have := F.pos; omega)

def natDegreeNeEval (b l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.isHomogeneousMemIdeal 1 (F.mvPolynomialIsHomogeneous_71 b l)).choose

theorem isHomogeneousInProof_6 (b l : Fin (r + 1)) : (F.natDegreeNeEval b l).IsHomogeneous 1 :=
  (F.isHomogeneousMemIdeal 1 (F.mvPolynomialIsHomogeneous_71 b l)).choose_spec.1

theorem aevalMemIdeal_9 (b l : Fin (r + 1)) :
    aeval F.Φ (F.natDegreeNeEval b l) - X l * X b ^ (F.D - 1) ∈ Ideal.span (Set.range ρ) :=
  (F.isHomogeneousMemIdeal 1 (F.mvPolynomialIsHomogeneous_71 b l)).choose_spec.2

def expBound (c : Fin (F.r₁ + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.isHomogeneousMemIdeal (F.D - 1) ((F.isHomogeneousInProof_27 c).pow F.D)).choose

theorem expBoundIsHomogeneous (c : Fin (F.r₁ + 1)) : (F.expBound c).IsHomogeneous (F.D - 1) :=
  (F.isHomogeneousMemIdeal (F.D - 1) ((F.isHomogeneousInProof_27 c).pow F.D)).choose_spec.1

theorem aevalMemIdeal_10 (c : Fin (F.r₁ + 1)) :
    aeval F.Φ (F.expBound c) - F.polynomialMvPolynomial_7 c ^ F.D ∈ Ideal.span (Set.range ρ) :=
  (F.isHomogeneousMemIdeal (F.D - 1) ((F.isHomogeneousInProof_27 c).pow F.D)).choose_spec.2

def coordImpl (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.natDegreeNeEval (F.chartImpl c) l * F.expBound c

theorem coordIsHomogeneous (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : (F.coordImpl c l).IsHomogeneous F.D := by
  exact isHomogeneousInProof_22 ((F.isHomogeneousInProof_6 (F.chartImpl c) l).mul (F.expBoundIsHomogeneous c))
    (by have := F.pos; omega)

theorem idealIdentity_133 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.coordImpl c l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * (X (F.chartImpl c) ^ (F.D - 1) * F.polynomialMvPolynomial_7 c ^ F.D)) := by
  rw [coordImpl, map_mul, map_mul, Ideal.Quotient.eq.2 (F.aevalMemIdeal_9 _ l), Ideal.Quotient.eq.2 (F.aevalMemIdeal_10 c),
    ← map_mul, mul_assoc]

theorem aevalMemIdeal_14 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    aeval F.Φ (F.coordImpl c l) - X l * (X (F.chartImpl c) ^ (F.D - 1) * F.polynomialMvPolynomial_7 c ^ F.D) ∈ Ideal.span (Set.range ρ) :=
  Ideal.Quotient.eq.1 (F.idealIdentity_133 c l)

abbrev EqMulCarrier : Type := Fin (F.r₁ + 1) ⊕ (Fin (F.r₁ + 1) × Fin F.n₀) ⊕ (Fin (F.r₁ + 1) × Fin (F.r₁ + 1))

def hNeBoundedDegree : F.EqMulCarrier → MvPolynomial (Fin (F.r₁ + 1)) k
  | .inl c => F.natDegreeNeEval (F.chartImpl c) (F.chartImpl c) * F.expBound c - X c ^ F.D
  | .inr (.inl (c, j)) => aeval (F.coordImpl c) (ρ (F.eqn j))
  | .inr (.inr (c, d)) => X d * X c ^ (F.D * F.D) - F.natDegreeNeEval (F.chartImpl c) (F.chartImpl c) * aeval (F.coordImpl c) (F.Φ d)

def cardInProof_74 : ℕ := Fintype.card F.EqMulCarrier

def valueEqZero_46 (i : Fin F.cardInProof_74) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.hNeBoundedDegree ((Fintype.equivFin F.EqMulCarrier).symm i)

theorem existsIsHomogeneous_3 (hρ : Homogeneous ρ) (i : F.EqMulCarrier) : ∃ e, (F.hNeBoundedDegree i).IsHomogeneous e := by
  have hD := F.pos
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · have h1 : (F.natDegreeNeEval (F.chartImpl c) (F.chartImpl c) * F.expBound c).IsHomogeneous F.D := by
      convert (F.isHomogeneousInProof_6 _ _).mul (F.expBoundIsHomogeneous c) using 1
      omega
    exact ⟨F.D, h1.sub (isHomogeneous_X_pow _ _)⟩
  · obtain ⟨e, he⟩ := hρ (F.eqn j)
    exact ⟨F.D * e, he.aeval _ (F.coordIsHomogeneous c)⟩
  · exact ⟨1 + F.D * F.D, ((isHomogeneous_X k d).mul (isHomogeneous_X_pow _ _)).sub
      ((F.isHomogeneousInProof_6 _ _).mul ((F.isHomogeneousInProof_52 d).aeval _ (F.coordIsHomogeneous c)))⟩

theorem homogeneousInProof (hρ : Homogeneous ρ) : Homogeneous F.valueEqZero_46 :=
  fun i => F.existsIsHomogeneous_3 hρ _

theorem aevalMemIdeal_12 (hρ : Homogeneous ρ) (i : F.EqMulCarrier) :
    aeval F.Φ (F.hNeBoundedDegree i) ∈ Ideal.span (Set.range ρ) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hl : ∀ b l, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.natDegreeNeEval b l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * X b ^ (F.D - 1)) := fun b l => Ideal.Quotient.eq.2 (F.aevalMemIdeal_9 b l)
  have hΦ : ∀ d, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.Φ d) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.chartImpl d)) * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.polynomialMvPolynomial_7 d) := fun d => by
    rw [F.eq_mul, map_mul]
  have hsub : ∀ (e : ℕ) (p : MvPolynomial (Fin (r + 1)) k), p.IsHomogeneous e → ∀ c,
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (aeval (F.coordImpl c) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.chartImpl c) ^ (F.D - 1) * F.polynomialMvPolynomial_7 c ^ F.D) ^ e * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) p := by
    intro e p hp c
    rw [aevalIdentity_52, idealEqAeval_2]
    have : (fun l => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.coordImpl c l))) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.chartImpl c) ^ (F.D - 1) * F.polynomialMvPolynomial_7 c ^ F.D) •
          fun l : Fin (r + 1) => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l : MvPolynomial (Fin (r + 1)) k) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [F.idealIdentity_133, map_mul, mul_comm]
    rw [this, aevalEqAlgebraMap_2 hp, ← idealEqAeval_2, aeval_X_left_apply]
  obtain ⟨D', hD⟩ : ∃ D' : ℕ, F.D = D' + 1 := ⟨F.D - 1, by have := F.pos; omega⟩
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · simp only [hNeBoundedDegree, map_sub, map_mul, map_pow, aeval_X, hl, hΦ,
      Ideal.Quotient.eq.2 (F.aevalMemIdeal_10 c)]
    rw [hD, Nat.add_sub_cancel]
    ring
  · simp only [hNeBoundedDegree]
    obtain ⟨e, he⟩ := hρ (F.eqn j)
    rw [hsub e _ he, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (F.eqn j))), mul_zero]
  · simp only [hNeBoundedDegree, map_sub, map_mul, map_pow, aeval_X]
    rw [hsub _ _ (F.isHomogeneousInProof_52 d) c]
    simp only [map_mul, map_pow, hl, hΦ]
    rw [hD, Nat.add_sub_cancel]
    ring

def RelativeInequalityAt (T : MvPolynomialGroupMapIdDualNumberData ρ) {R : Type} [CommRing R] [Algebra k R] (P : T.Pt R) (c : Fin (F.r₁ + 1))
    (z : Fin (F.r₁ + 1) → R) : Prop :=
  z c = 1 ∧ ∃ x u, T.RelativeInequalityAt P (F.chartImpl c) x ∧ ∀ d, z d = u * aeval x (F.Φ d)

theorem aevalEqZero_91 (hρ : Homogeneous ρ) {T : MvPolynomialGroupMapIdDualNumberData ρ} {R : Type} [CommRing R] [Algebra k R]
    {P : T.Pt R} {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (h : F.RelativeInequalityAt T P c z) (i : Fin F.cardInProof_74) :
    aeval z (F.valueEqZero_46 i) = 0 := by
  obtain ⟨-, x, u, hx, hz⟩ := h
  obtain ⟨-, aevalInProof_83⟩ := T.relativeInequalityAtIff hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  obtain ⟨e, he⟩ := F.existsIsHomogeneous_3 hρ ((Fintype.equivFin F.EqMulCarrier).symm i)
  change aeval z (F.hNeBoundedDegree _) = 0
  rw [hz', aevalEqAlgebraMap_2 he, ← aevalIdentity_52,
    aevalIdentity_864 aevalInProof_83 (q := 0) (by rw [sub_zero]; exact F.aevalMemIdeal_12 hρ _), map_zero, mul_zero]

theorem existsRelativeInequalityAt {T : MvPolynomialGroupMapIdDualNumberData ρ} (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) {R : Type} [CommRing R] [Algebra k R]
    {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (hc : z c = 1) (hz : ∀ i, aeval z (F.valueEqZero_46 i) = 0) :
    ∃ P, F.RelativeInequalityAt T P c z := by
  have hrel : ∀ i, aeval z (F.hNeBoundedDegree i) = 0 := fun i => by
    have := hz (Fintype.equivFin F.EqMulCarrier i)
    change aeval z (F.hNeBoundedDegree ((Fintype.equivFin F.EqMulCarrier).symm (Fintype.equivFin F.EqMulCarrier i))) = 0 at this
    rwa [Equiv.symm_apply_apply] at this
  have hxb : aeval z (F.coordImpl c (F.chartImpl c)) = 1 := by
    have := hrel (.inl c)
    simp only [hNeBoundedDegree, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, sub_eq_zero] at this
    rw [coordImpl, map_mul, this]
  have hx0 : ∀ i, aeval (fun l => aeval z (F.coordImpl c l)) (ρ (F.eqn i)) = 0 := fun i => by
    have := hrel (.inr (.inl (c, i)))
    rwa [hNeBoundedDegree, aevalIdentity_52] at this
  have hx : ∀ j, aeval (fun l => aeval z (F.coordImpl c l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range fun i => ρ (F.eqn i)) ≤
        RingHom.ker (aeval (fun l => aeval z (F.coordImpl c l)) : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.2 (hx0 i)
    exact RingHom.mem_ker.1 (hle (F.mem_span j))
  obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt (hT (F.chartImpl c)) hxb hx
  refine ⟨P, hc, _, aeval z (F.natDegreeNeEval (F.chartImpl c) (F.chartImpl c)), hP, fun d => ?_⟩
  have := hrel (.inr (.inr (c, d)))
  simp only [hNeBoundedDegree, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, mul_one, sub_eq_zero] at this
  rw [this, aevalIdentity_52]

theorem xEqAeval {T : MvPolynomialGroupMapIdDualNumberData ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.Pt R} {c : Fin (F.r₁ + 1)}
    {z : Fin (F.r₁ + 1) → R} {x : Fin (r + 1) → R} {u : R} (hx : T.RelativeInequalityAt P (F.chartImpl c) x) (hc : z c = 1)
    (hz : ∀ d, z d = u * aeval x (F.Φ d)) : x = fun l => aeval z (F.coordImpl c l) := by
  obtain ⟨hxb, aevalInProof_83⟩ := T.relativeInequalityAtIff hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  have hu : u * aeval x (F.polynomialMvPolynomial_7 c) = 1 := by
    have := hz c
    rw [hc, F.eq_mul, map_mul, aeval_X, hxb, one_mul] at this
    exact this.symm
  funext l
  rw [hz', aevalEqAlgebraMap_2 (F.coordIsHomogeneous c l), ← aevalIdentity_52,
    aevalIdentity_864 aevalInProof_83 (F.aevalMemIdeal_14 c l)]
  simp only [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end AevalToRingHomCondition
end Corollaries.LogCotangent
