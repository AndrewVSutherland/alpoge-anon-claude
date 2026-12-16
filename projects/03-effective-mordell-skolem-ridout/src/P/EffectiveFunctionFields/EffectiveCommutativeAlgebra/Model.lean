module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype
open scoped Nat Matrix

section PairFilterLogUpdateCommData
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem boundedDegree (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_3 : Bounded g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := boundedDegree_2 σ σ g g 0 0
  exact h

private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := boundedDegree_2 σ σ 0 0 0 0
  exact h i

private theorem boundedDegreeMvPolynomial_4 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := boundedDegree_2 σ σ g g 0 0
  exact h m hm

private theorem boundedDegree_5 (hP : Bounded g P) : Bounded g (-P) := by
  obtain ⟨-, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g P P
  exact h hP

private theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g' P Q
  exact h hP hQ

private theorem boundedDegree_4 (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g P P
  exact h hP k

private theorem aevalLeSupportCoeff {τ : Type} (hP : Bounded g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g g' P 0
  exact h hP f hf

private theorem boundedDegreeMembership_2 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g g 0 0
  exact (h s f hf).1

private theorem boundedDegreeMembership_3 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g g 0 0
  exact (h s f hf).2

private theorem mvPolynomialOptionEquivLeft_3 (R : MvPolynomial (Option σ) ℤ) (hR : Bounded g R) :
    NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g 0 0
  exact h R hR

private theorem boundedDegree_16 (R : MvPolynomial (Option σ) ℤ)
    (hR : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R)) : Bounded (2 * g + 1) R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := boundedDegree_2 σ σ g g 0 0
  exact h R hR

private theorem polynomialInProof_9 (hP : Bounded g P) : NatDegreeBoundedDegreeCondition g (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, boundedDegreeMvPolynomial_3]

private theorem boundedDegreeOptionEquivLeft_4 {p : Polynomial (MvPolynomial σ ℤ)} (hp : NatDegreeBoundedDegreeCondition g p) :
    Bounded (2 * g + 1) ((optionEquivLeft ℤ σ).symm p) :=
  boundedDegree_16 _ (by rwa [AlgEquiv.apply_symm_apply])

private theorem modelInProof_42 {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : Bounded g ((optionEquivLeft ℤ σ).symm p)) : NatDegreeBoundedDegreeCondition g p := by
  simpa using mvPolynomialOptionEquivLeft_3 _ hp

private theorem boundedDegreeMvPolynomial_78 {n : ℕ} (hn : n ≤ g) (i : σ) :
    Bounded (g + 1) (n • (X i : MvPolynomial σ ℤ)) := by
  rw [nsmul_eq_mul, ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
  refine boundedDegree_3 (boundedDegreeMvPolynomial_4 _ ?_) (boundedDegreeMvPolynomial i)
  simpa using hn.trans Nat.lt_two_pow_self.le

end PairFilterLogUpdateCommData

namespace ModelInProof
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ModelInProof g w)

def mvPolynomialInProof_550 (l : ι) : MvPolynomial ι ℤ :=
  (M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ))

theorem mvPolynomialMembership_40 (l : ι) : M.mvPolynomialInProof_550 l ∈ evalEqZero_4 w := M.hEqnMembership l

theorem eqnLtAdd (l : ι) (p : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    (p %ₘ M.eqn l).natDegree < g + 1 :=
  Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le p (M.eqnMonic_2 l)).trans (M.size.2.2.2.2.1 l).1.1)

theorem leadMemIdeal_2 (l : ι) (j : ℕ) :
    (M.lead • (X l : MvPolynomial ι ℤ)) ^ j - ((Polynomial.X ^ j) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) ∈ Ideal.span (Set.range M.mvPolynomialInProof_550) := by
  have h := congrArg (Polynomial.eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ j) (M.eqn l))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  rw [← h, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

variable [Fintype ι] [DecidableEq ι]

def powerSeriesExpand (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : MvPolynomial ι ℤ :=
  ∑ β, aeval M.base (a β) * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ (β l : ℕ)

theorem addEqAeval (r r' : MvPolynomial (Fin M.dim) ℤ) (a a' : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.powerSeriesExpand (fun β => r * a β + r' * a' β) = aeval M.base r * M.powerSeriesExpand a + aeval M.base r' * M.powerSeriesExpand a' := by
  simp only [powerSeriesExpand, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem sumEqAeval {m : ℕ} (c : (ι → Fin (g + 1)) → Fin m → MvPolynomial (Fin M.dim) ℤ)
    (z : Fin m → MvPolynomial (Fin M.dim) ℤ) :
    M.powerSeriesExpand (fun β => ∑ j, c β j * z j) = ∑ j, aeval M.base (z j) * M.powerSeriesExpand (fun β => c β j) := by
  simp only [powerSeriesExpand, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

def mvPolynomialDim_5 (u : ι →₀ ℕ) (β : ι → Fin (g + 1)) : MvPolynomial (Fin M.dim) ℤ :=
  ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).coeff (β l)

theorem polynomialIdentity_167 (u : ι →₀ ℕ) :
    ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)) =
      M.powerSeriesExpand (M.mvPolynomialDim_5 u) := by
  have h : ∀ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) = ∑ i : Fin (g + 1), aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
        (M.lead • (X l : MvPolynomial ι ℤ)) ^ (i : ℕ) := fun l => by
    rw [Polynomial.eval₂_eq_sum_range' _ (M.eqnLtAdd l _)]
    exact (Fin.sum_univ_eq_sum_range (fun i => aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
      (M.lead • (X l : MvPolynomial ι ℤ)) ^ i) (g + 1)).symm
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, mvPolynomialDim_5, map_prod]

theorem leadMemIdeal (u : ι →₀ ℕ) (c : ℤ) :
    (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c - M.powerSeriesExpand (fun β => C c * M.mvPolynomialDim_5 u β) ∈
      Ideal.span (Set.range M.mvPolynomialInProof_550) := by
  have h1 : (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c =
      C c * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [nsmul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have h2 : M.powerSeriesExpand (fun β => C c * M.mvPolynomialDim_5 u β) = C c * M.powerSeriesExpand (M.mvPolynomialDim_5 u) := by
    simp only [powerSeriesExpand, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum, mul_assoc]
  have h3 : ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l - M.powerSeriesExpand (M.mvPolynomialDim_5 u) ∈
      Ideal.span (Set.range M.mvPolynomialInProof_550) := by
    rw [← M.polynomialIdentity_167, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.mpr (M.leadMemIdeal_2 l (u l))
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h3

theorem mvPolynomialMemIdeal_6 (F : MvPolynomial ι ℤ) : ∃ (k : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ),
    (M.lead : MvPolynomial ι ℤ) ^ k * F - M.powerSeriesExpand a ∈ Ideal.span (Set.range M.mvPolynomialInProof_550) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => exact ⟨_, _, M.leadMemIdeal u c⟩
  | add p q hp hq =>
    obtain ⟨k, a, ha⟩ := hp
    obtain ⟨k', a', ha'⟩ := hq
    refine ⟨k + k', fun β => ((M.lead ^ k' : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a β +
      ((M.lead ^ k : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a' β, ?_⟩
    rw [M.addEqAeval, map_natCast, map_natCast]
    have : (M.lead : MvPolynomial ι ℤ) ^ (k + k') * (p + q) - (((M.lead ^ k' : ℕ) : MvPolynomial ι ℤ) * M.powerSeriesExpand a +
        ((M.lead ^ k : ℕ) : MvPolynomial ι ℤ) * M.powerSeriesExpand a') =
        (M.lead : MvPolynomial ι ℤ) ^ k' * ((M.lead : MvPolynomial ι ℤ) ^ k * p - M.powerSeriesExpand a) +
          (M.lead : MvPolynomial ι ℤ) ^ k * ((M.lead : MvPolynomial ι ℤ) ^ k' * q - M.powerSeriesExpand a') := by
      push_cast
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')

end ModelInProof

private theorem sumLeCard_41 {ι : Type} [Fintype ι] {g : ℕ} (β : ι → Fin (g + 1)) : ∑ l, (β l : ℕ) ≤ card ι * g := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun l => (β l : ℕ)) g fun l _ => Nat.lt_succ_iff.mp (β l).2
  simpa using this

namespace ModelInProof
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ModelInProof g w)

abbrev dimInProof_25 : Fin M.dim → K := fun k => aeval w (M.base k)

theorem aevalIdentity_308 (p : MvPolynomial (Fin M.dim) ℤ) : aeval w (aeval M.base p) = aeval M.dimInProof_25 p := by
  rw [← AlgHom.comp_apply, comp_aeval]

def polynomialMvPolynomial_62 : Polynomial (MvPolynomial (Fin M.dim) ℤ) →+* K :=
  (aeval w).toRingHom.comp (Polynomial.eval₂RingHom (aeval M.base).toRingHom M.prim)

theorem aevalIdentity_783 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    M.polynomialMvPolynomial_62 q = aeval w (q.eval₂ (aeval M.base).toRingHom M.prim) := rfl

theorem polynomialEqAeval_30 (p : MvPolynomial (Fin M.dim) ℤ) : M.polynomialMvPolynomial_62 (Polynomial.C p) = aeval M.dimInProof_25 p := by
  rw [aevalIdentity_783, Polynomial.eval₂_C]
  exact M.aevalIdentity_308 p

theorem numEqAeval (l : ι) : M.polynomialMvPolynomial_62 (M.num l) = aeval M.dimInProof_25 M.den * w l := by
  have h := M.den_mul l
  rw [RingHom.mem_ker, map_sub, map_mul, aeval_X, sub_eq_zero] at h
  rw [aevalIdentity_783, ← h]
  exact congrArg (· * w l) (M.aevalIdentity_308 M.den)

theorem aevalNeZero_77 : aeval M.dimInProof_25 M.den ≠ 0 := by
  intro h
  apply M.den_ne_zero
  have h0 : map (algebraMap ℤ ℚ) M.den = map (algebraMap ℤ ℚ) 0 :=
    M.indep (by rw [aeval_map_algebraMap, map_zero, map_zero]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int h0

variable [Fintype ι] [DecidableEq ι]

def domainGtForm (β : ι → Fin (g + 1)) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  Polynomial.C M.den ^ (card ι * g - ∑ l, (β l : ℕ)) *
    ∏ l, (Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)

def polynomialMvPolynomial_29 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (a β) * M.domainGtForm β

theorem aevalIdentity_494 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.polynomialMvPolynomial_62 (M.polynomialMvPolynomial_29 a) = aeval M.dimInProof_25 M.den ^ (card ι * g) * aeval w (M.powerSeriesExpand a) := by
  simp only [polynomialMvPolynomial_29, powerSeriesExpand, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [domainGtForm, map_mul, map_pow, map_prod, polynomialEqAeval_30, numEqAeval, nsmul_eq_mul, map_natCast,
    aeval_X, M.aevalIdentity_308]
  have hs := sumLeCard_41 β
  set δ := aeval M.dimInProof_25 M.den
  have h1 : ∏ l, ((M.lead : K) * (δ * w l)) ^ (β l : ℕ) =
      δ ^ (∑ l, (β l : ℕ)) * ∏ l, ((M.lead : K) * w l) ^ (β l : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]
    ring
  rw [h1, ← pow_sub_mul_pow δ hs]
  ring

theorem minimalIff (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.powerSeriesExpand a ∈ evalEqZero_4 w ↔ M.minimal ∣ M.polynomialMvPolynomial_29 a := by
  rw [← M.polynomialMvPolynomial_33, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ M.polynomialMvPolynomial_62 (M.polynomialMvPolynomial_29 a) = 0
  rw [aevalIdentity_494, mul_eq_zero, or_iff_right (pow_ne_zero _ M.aevalNeZero_77)]

end ModelInProof

def modelInProof_39 (g c : ℕ) : ℕ := c * g * g + 1

def modelInProof_48 (g c : ℕ) : ℕ := c * g * g + g + 1

namespace ModelInProof
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ModelInProof g w) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem natDegreeLeCard_6 (β : ι → Fin (g + 1)) : (M.domainGtForm β).natDegree ≤ card ι * g * g := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [← Polynomial.C_pow, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ l, ((Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)).natDegree ≤ (β l : ℕ) * g := by
    intro l
    have h2 := Polynomial.natDegree_C_mul_le (C (M.lead : ℤ)) (M.num l)
    have h3 := (M.size.2.2.2.2.1 l).2.1
    have h4 := Polynomial.natDegree_pow_le (p := Polynomial.C (C (M.lead : ℤ)) * M.num l) (n := (β l : ℕ))
    exact h4.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
  rw [← Finset.sum_mul] at h5
  exact h5.trans (Nat.mul_le_mul_right _ (sumLeCard_41 β))

def polynomialMvPolynomial_77 (x : (ι → Fin (g + 1)) ⊕ Fin (modelInProof_39 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (x (.inl β)) * M.domainGtForm β -
    ∑ j, Polynomial.C (x (.inr j)) * (M.minimal * Polynomial.X ^ (j : ℕ))

theorem natDegreeLtCard (x : (ι → Fin (g + 1)) ⊕ Fin (modelInProof_39 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    (M.polynomialMvPolynomial_77 x).natDegree < modelInProof_48 g (card ι) := by
  have hminImpl := (M.size.2.2.2.2.2.1).1
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (M.natDegreeLeCard_6 β)) ?_
    unfold modelInProof_48
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := card ι * g * g + g) fun j _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
      have hj := j.2
      unfold modelInProof_39 at hj
      have := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin M.dim) ℤ) (j : ℕ)
      omega
    · unfold modelInProof_48
      omega

def matrixCard : Matrix (Fin (modelInProof_48 g (card ι))) ((ι → Fin (g + 1)) ⊕ Fin (modelInProof_39 g (card ι)))
    (MvPolynomial (Fin M.dim) ℤ) :=
  Matrix.of fun i => Sum.elim (fun β => (M.domainGtForm β).coeff i) (fun j => -(M.minimal * Polynomial.X ^ (j : ℕ)).coeff i)

theorem matrixCardEqCoeff (x : (ι → Fin (g + 1)) ⊕ Fin (modelInProof_39 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (i : Fin (modelInProof_48 g (card ι))) : (M.matrixCard *ᵥ x) i = (M.polynomialMvPolynomial_77 x).coeff i := by
  rw [polynomialMvPolynomial_77, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, matrixCard, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (x _)]

theorem matrixCardIff (x : (ι → Fin (g + 1)) ⊕ Fin (modelInProof_39 g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    M.matrixCard *ᵥ x = 0 ↔ M.polynomialMvPolynomial_77 x = 0 := by
  constructor
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    by_cases hn : n < modelInProof_48 g (card ι)
    · rw [← M.matrixCardEqCoeff x ⟨n, hn⟩, h, Pi.zero_apply]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((M.natDegreeLtCard x).trans_le (not_lt.mp hn))
  · intro h
    funext i
    rw [M.matrixCardEqCoeff, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem inlMembership_6 (x : (ι → Fin (g + 1)) ⊕ Fin (modelInProof_39 g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (h : M.matrixCard *ᵥ x = 0) : M.powerSeriesExpand (fun β => x (.inl β)) ∈ evalEqZero_4 w := by
  rw [M.minimalIff]
  have h' := sub_eq_zero.mp ((M.matrixCardIff x).mp h)
  refine ⟨∑ j, Polynomial.C (x (.inr j)) * Polynomial.X ^ (j : ℕ), ?_⟩
  rw [polynomialMvPolynomial_29, h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mvPolynomialEqZero_58 (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (h : M.powerSeriesExpand a ∈ evalEqZero_4 w) :
    ∃ s : Fin (modelInProof_39 g (card ι)) → MvPolynomial (Fin M.dim) ℤ, M.matrixCard *ᵥ Sum.elim a s = 0 := by
  obtain ⟨r, hr⟩ := (M.minimalIff a).mp h
  have hdegImpl : r.natDegree < modelInProof_39 g (card ι) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [modelInProof_39]
    · have h1 := Polynomial.Monic.natDegree_mul' M.minimalMonic hr0
      have h2 : (M.polynomialMvPolynomial_29 a).natDegree ≤ card ι * g * g :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (M.natDegreeLeCard_6 β)
      rw [hr, h1] at h2
      unfold modelInProof_39
      omega
  refine ⟨fun j => r.coeff j, (M.matrixCardIff _).mpr ?_⟩
  have hsum : ∑ j : Fin (modelInProof_39 g (card ι)), Polynomial.C (r.coeff j) * (M.minimal * Polynomial.X ^ (j : ℕ)) =
      M.minimal * r := by
    conv_rhs => rw [Polynomial.as_sum_range' r _ hdegImpl]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  simp only [polynomialMvPolynomial_77, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, ← hr, polynomialMvPolynomial_29, sub_self]

end ModelInProof

def modelInProof_36 (g : ℕ) : ℕ := g + g * g + g * (g + 1) + (g + 1)

def modelInProof_9 (g c : ℕ) : ℕ := c * g * (2 * g + 1) + c * (g * (2 * g + 1 + (2 * g + 1)))

def factorialInProof_20 (g c : ℕ) : ℕ := g + modelInProof_48 g c + ((g + 1) ^ c + modelInProof_39 g c) + (g + modelInProof_9 g c)

def modelInProof_44 (g c b : ℕ) : ℕ := b + b * g + c * (g * (g + 1)) + (g + 1) ^ c

namespace ModelInProof
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ModelInProof g w)

theorem boundedDegreeMvPolynomial_48 (l : ι) : Bounded (modelInProof_36 g) (M.mvPolynomialInProof_550 l) := by
  obtain ⟨-, hlead, hbase, -, hConeMemRange, -⟩ := M.size
  rw [mvPolynomialInProof_550, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hConeMemRange l).1.1)]
  have h := boundedDegreeMembership_2 (Finset.range (g + 1)) _ fun i hi => boundedDegree_3
    (aevalLeSupportCoeff ((hConeMemRange l).1.2 i) M.base hbase)
    (boundedDegree (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (boundedDegree_4 (boundedDegreeMvPolynomial_78 hlead l) i))
  rw [Finset.card_range] at h
  exact h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem cardInProof_105 (β : ι → Fin (g + 1)) : NatDegreeBoundedDegreeCondition (modelInProof_9 g (card ι)) (M.domainGtForm β) := by
  obtain ⟨-, hlead, -, -, hConeMemRange, -, hden⟩ := M.size
  refine modelInProof_42 ?_
  simp only [domainGtForm, map_mul, map_pow, map_prod]
  have hC : Bounded g (C (M.lead : ℤ) : MvPolynomial (Fin M.dim) ℤ) :=
    boundedDegreeMvPolynomial_4 _ (by simpa using hlead.trans Nat.lt_two_pow_self.le)
  have hpowImpl : ∀ l, Bounded (g * (2 * g + 1 + (2 * g + 1)))
      (((optionEquivLeft ℤ (Fin M.dim)).symm (Polynomial.C (C (M.lead : ℤ))) *
        (optionEquivLeft ℤ (Fin M.dim)).symm (M.num l)) ^ (β l : ℕ)) := fun l =>
    boundedDegree (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
      (boundedDegree_4 (boundedDegree_3 (boundedDegreeOptionEquivLeft_4 (polynomialInProof_9 hC)) (boundedDegreeOptionEquivLeft_4 (hConeMemRange l).2)) _)
  have hprodImpl := boundedDegreeMembership_3 Finset.univ _ fun l _ => hpowImpl l
  rw [Finset.card_univ] at hprodImpl
  have hBoundedDegreeIdentity_17 := boundedDegree (Nat.mul_le_mul_right _ (Nat.sub_le (card ι * g) (∑ l, (β l : ℕ))))
    (boundedDegree_4 (boundedDegreeOptionEquivLeft_4 (polynomialInProof_9 hden)) (card ι * g - ∑ l, (β l : ℕ)))
  exact boundedDegree_3 hBoundedDegreeIdentity_17 hprodImpl

theorem factorialCard : MatrixDerivationCondition (factorialInProof_20 g (card ι)) M.matrixCard := by
  obtain ⟨hdim, -, -, -, -, hminImpl, -⟩ := M.size
  refine ⟨?_, fun i j => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_fun]
    unfold factorialInProof_20
    omega
  · rcases j with β | j
    · exact boundedDegree (by unfold factorialInProof_20; omega) ((M.cardInProof_105 β).2 i)
    · refine boundedDegree (show g ≤ factorialInProof_20 g (card ι) by unfold factorialInProof_20; omega) ?_
      simp only [matrixCard, Matrix.of_apply, Sum.elim_inr, Polynomial.coeff_mul_X_pow']
      split_ifs
      exacts [boundedDegree_5 (hminImpl.2 _), boundedDegree_5 boundedDegreeMvPolynomial_3]

theorem boundedDegreeCard_13 {b : ℕ} (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (ha : ∀ β, Bounded b (a β)) :
    Bounded (modelInProof_44 g (card ι) b) (M.powerSeriesExpand a) := by
  obtain ⟨-, hlead, hbase, -⟩ := M.size
  have h := boundedDegreeMembership_2 Finset.univ _ fun β (_ : β ∈ Finset.univ) => boundedDegree_3
    (aevalLeSupportCoeff (ha β) M.base hbase)
    (by
      have := boundedDegreeMembership_3 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        boundedDegree (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
          (boundedDegree_4 (boundedDegreeMvPolynomial_78 (σ := ι) hlead l) (β l : ℕ))
      rwa [Finset.card_univ] at this)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end ModelInProof

end Arithmetic.EffectiveAlgebra
