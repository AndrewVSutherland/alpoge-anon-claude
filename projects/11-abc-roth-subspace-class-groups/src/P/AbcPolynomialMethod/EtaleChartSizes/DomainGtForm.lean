import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

namespace NumDenCondition

variable {τ Ψ : Type} [Fintype Ψ]

def domainGtForm (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem supportEqFinsupp {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aevalIdentity_83 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (domainGtForm g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [domainGtForm, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g :=
      fun f => (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.totalDegreeBound h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [supportEqFinsupp, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem boundedDegreeMonomial {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeff _ ≤ _
    rw [JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeffLeNatAbs]
    simpa using Nat.one_le_two_pow

theorem boundedDegreeNum {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded e num)
    (hd : Bounded e den)
    (hk : k ≤ g) : Bounded (g * e) (num ^ k * den ^ (g - k)) := by
  have := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 hn k)
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem boundedDegreeMemMul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded G (T a)) :
    Bounded (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeff _ ≤ _
    have htermImpl : ∀ a ∈ s, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeff (C (c a) * T a) ≤ (c a).natAbs * 2 ^
        G := fun a ha => by
      refine (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeffBound_2 _ _).trans ?_
      rw [C_apply, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeffLeNatAbs]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeff (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^
          G :=
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeffBound _ _).trans (Finset.sum_le_sum htermImpl)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem boundedDegreeCard_5 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded e (num f) ∧ Bounded e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded g h) :
    Bounded (g + (g + card Ψ * (g * e))) (domainGtForm g num den h) := by
  refine boundedDegreeMemMul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (boundedDegreeMonomial hh.1 ha) ?_
  have := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      boundedDegreeNum (hnd f).1 (hnd f).2 ((JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.totalDegreeBound h
          ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end NumDenCondition

theorem numDen_2 : NumDenCondition := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw cardInProof_136 h hh h0
  have hK := NumDenCondition.aevalIdentity_83 num den hh.1 y q fun f => (hy f).2
  have hS := NumDenCondition.aevalIdentity_83 num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded (2 * (g + 1) * (card Ψ * e + 1)) (NumDenCondition.domainGtForm g num den h) :=
    JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (NumDenCondition.boundedDegreeCard_5 num den hnd hh)
  have h1 := cardInProof_136 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end ExplicitBounds.NumberFieldAbc.ChartSizes
