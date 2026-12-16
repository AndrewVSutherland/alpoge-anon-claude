import P.AbcPolynomialMethod.EffectiveAlgebraBounds.MonotoneConditionCondition2
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps

def mvPolynomialInProof_211 {τ σ F : Type} [CommRing F] (w : τ → F) :
    MvPolynomial (τ ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F :=
  aeval (Sum.elim (fun k => C (w k)) X)

theorem mvPolynomialIdentity_64 {τ σ F : Type} [CommRing F] (w : τ → F) (R : MvPolynomial (τ ⊕ σ) ℤ) :
    JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst w R = mvPolynomialInProof_211 w R := rfl

def specIdentity {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    MvPolynomial (τ ⊕ σ) ℤ :=
  ∑ α : Q.support, X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) 1

theorem aevalIdentity_236 {τ σ F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    (Q : MvPolynomial σ F)
    (p : Q.support → τ) (φ : τ ⊕ σ → S) (hφ : ∀ α, φ (Sum.inl (p α)) = algebraMap F S (Q.coeff α)) :
    aeval φ (specIdentity Q p) = aeval (φ ∘ Sum.inr) Q := by
  classical
  conv_rhs => rw [Q.as_sum]
  rw [specIdentity, map_sum, map_sum, ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, hφ, aeval_monomial, aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

theorem mvPolynomialEqQ {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ)
    (w : τ → F)
    (hw : ∀ α, w (p α) = Q.coeff α) : mvPolynomialInProof_211 w (specIdentity Q p) = Q := by
  have h := aevalIdentity_236 (S := MvPolynomial σ F) Q p (Sum.elim (fun k => C (w k)) X)
    (fun α => by simp [hw, MvPolynomial.algebraMap_eq])
  simp only [Function.comp_def, Sum.elim_inr, aeval_X_left_apply] at h
  rw [mvPolynomialInProof_211]
  convert h using 3 <;> exact Subsingleton.elim _ _

theorem specIdentityBound {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    Bounded (Q.totalDegree + 1 + Q.support.card) (specIdentity Q p) := by
  classical
  have hm : ∀ α : Q.support, Bounded Q.totalDegree
      (monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ) : MvPolynomial (τ ⊕ σ) ℤ) := by
    intro α
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact le_totalDegree α.2
    · change JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeff _ ≤ _
      rw [JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.supportCoeffLeNatAbs]
      simpa using Nat.one_le_two_pow
  have h := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 (σ := τ ⊕ σ) (g := 1 + Q.totalDegree)
      Finset.univ
    (fun α : Q.support => X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ))
        (1 : ℤ))
    (fun α _ => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _) (hm α))
  simpa [specIdentity, Finset.card_univ, Fintype.card_coe, add_comm] using h

theorem mvPolynomialEqAeval_9 {π σ F : Type} [CommRing F] (w : π → F) (R : MvPolynomial (π ⊕ σ) ℤ)
    (β : σ →₀ ℕ) :
    (mvPolynomialInProof_211 w R).coeff β = aeval w ((sumAlgEquiv ℤ σ π (rename Sum.swap R)).coeff β) := by
  have h : (mvPolynomialInProof_211 w : MvPolynomial (π ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F).toRingHom =
      (map (aeval w).toRingHom).comp ((sumAlgEquiv ℤ σ π).toRingHom.comp
          (rename Sum.swap).toRingHom) := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | i <;> simp [mvPolynomialInProof_211, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  have := congrArg (fun f => (f R).coeff β) h
  simpa [coeff_map] using this

theorem pderivEqPolynomial {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (f : σ → MvPolynomial σ' A) (i : σ) (i' : σ')
    (hf : ∀ j, pderiv i' (f j) = if j = i then 1 else 0)
    (P : MvPolynomial σ R) : pderiv i' (aeval f P) = aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp [mul_comm]

theorem polynomialLeNatDegree {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ → MvPolynomial σ' A) (hf : ∀ j, (f j).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hα

theorem supportLeTotalDegree_2 {σ F : Type} [Fintype σ] [CommRing F] (Q : MvPolynomial σ F) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have h : Fintype.card Q.support ≤ Fintype.card (σ → Fin (Q.totalDegree + 1)) :=
    Fintype.card_le_of_injective (fun α i => ⟨(α : σ →₀ ℕ) i,
      Nat.lt_succ_of_le ((monomial_le_degreeOf i α.2).trans (degreeOf_le_totalDegree Q i))⟩)
      (fun α β h => Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

def aevalIdentity_20 {τ : Type} {s : ℕ} (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ (τ ⊕ Fin s) (rename (Sum.elim (fun k => some (Sum.inl k))
      (Option.map Sum.inr)) R)

theorem aevalIdentity_99 {τ : Type} {s g : ℕ} {R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ}
    (hR : Bounded g R) :
    NatDegreeBoundedDegreeCondition g (aevalIdentity_20 R) :=
  JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename hR _)

theorem aevalIdentityEqOptionEquivLeft {τ F : Type} [CommRing F] {s : ℕ} (w : τ → F)
    (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    (aevalIdentity_20 R).map (mvPolynomialInProof_211 w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial
      (Fin s) F).toRingHom = optionEquivLeft F (Fin s) (mvPolynomialInProof_211 w R) := by
  have h : (Polynomial.mapRingHom (mvPolynomialInProof_211 w :
      MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom).comp
      ((optionEquivLeft ℤ (τ ⊕ Fin s)).toRingHom.comp (rename (Sum.elim (fun k => some (Sum.inl k))
        (Option.map Sum.inr))).toRingHom) =
      (optionEquivLeft F (Fin s)).toRingHom.comp (mvPolynomialInProof_211 w).toRingHom := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | (_ | i) <;> simp [mvPolynomialInProof_211, optionEquivLeft_X_none, optionEquivLeft_X_some,
        optionEquivLeft_C]
  exact RingHom.congr_fun h R

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory

namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps

theorem algebraMapEqAeval_4 {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K) :
    mvPolynomialInProof_13 (algebraMap F K ∘ c') t = (aeval t).toRingHom.comp
      (mvPolynomialInProof_211 c' : MvPolynomial (γ' ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom :=
  ringHom_ext (fun r => by simp [mvPolynomialInProof_13])
      (fun i => by rcases i with k | i <;> simp [mvPolynomialInProof_13, mvPolynomialInProof_211])

theorem optionEquivLeftEqAeval_4 {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}
    (t : Fin s → K) (y : K)
    (Q : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) Q).eval₂ (aeval t).toRingHom y =
        aeval (fun o : Option (Fin s) => o.elim y t) Q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp
      (optionEquivLeft F (Fin s)).toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim y t)).toRingHom :=
    ringHom_ext (fun r => by simp [optionEquivLeft_C])
      (fun i => by rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some])
  exact RingHom.congr_fun h Q

def evalIff {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (q.coeff k * ℓ ^ (D - k)) * Polynomial.X ^ k

theorem aevalEqHomogeneousComponent {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) (k : ℕ) :
    (evalIff ℓ D q).coeff k = if k ≤ D then q.coeff k * ℓ ^ (D - k) else 0 := by
  rw [evalIff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem evalIffLeD {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) :
    (evalIff ℓ D q).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem evalIffEqRange {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ℓ : R) (D : ℕ)
    (q : Polynomial R)
    (y : S) : (evalIff ℓ D q).eval₂ f (f ℓ * y) = f ℓ ^ D * ∑ k ∈ Finset.range (D + 1),
        f (q.coeff k) * y ^ k := by
  rw [evalIff, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    ← pow_sub_mul_pow (f ℓ) hk]
  ring

theorem evalIff_15 {σ : Type} {m D : ℕ} {ℓ : MvPolynomial σ ℤ}
    {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition m q) (hℓ : Bounded m ℓ) : NatDegreeBoundedDegreeCondition (D + m + D * m) (evalIff ℓ D q) := by
  refine ⟨(evalIffLeD ℓ D q).trans (by omega), fun k => ?_⟩
  rw [aevalEqHomogeneousComponent]
  split_ifs with hk
  · refine JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ?_ (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
      (hq.2 k) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 hℓ (D - k)))
    have := Nat.mul_le_mul_right m (Nat.sub_le D k)
    linarith
  · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _

theorem polynomialInProof_20 {σ : Type} {m d : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : NatDegreeBoundedDegreeCondition m p)
    (hd : d ≤ m) : NatDegreeBoundedDegreeCondition (m + 1) (Polynomial.X ^ d + p) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := hp.1; omega)), fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  refine JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_6 ?_ (hp.2 k)
  split_ifs
  · simpa using JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := σ) (g := m) (m := 1)
      (by simpa using Nat.one_le_two_pow)
  · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 m

theorem algebraMapDerivation {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K)
    (germInProof_16 : K) (ℓ : MvPolynomial (γ' ⊕ Fin s) ℤ) (d : ℕ)
    (W : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
    (hW : W.degree = d) (hℓ : mvPolynomialInProof_211 c' ℓ ≠ 0)
    (hminImpl : ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < d →
      b.eval₂ (aeval t).toRingHom germInProof_16 = 0 → b = 0) :
    ExplicitBounds.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ c') t (mvPolynomialInProof_13 (algebraMap F K ∘ c') t ℓ * germInProof_16)
        W := by
  intro a ha hav k
  by_cases h0 : a = 0
  · simp [h0]
  have he := algebraMapEqAeval_4 c' t
  have sumBound : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hW ▸ ha)
  have hb : ((a.map (mvPolynomialInProof_211 c').toRingHom).comp
      (Polynomial.C (mvPolynomialInProof_211 c' ℓ) * Polynomial.X)).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have h1 : (Polynomial.C (mvPolynomialInProof_211 c' ℓ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : (a.map (mvPolynomialInProof_211 c').toRingHom).natDegree ≤ a.natDegree :=
        Polynomial.natDegree_map_le
    calc (a.map (mvPolynomialInProof_211 c').toRingHom).natDegree *
          (Polynomial.C (mvPolynomialInProof_211 c' ℓ) * Polynomial.X).natDegree
        ≤ a.natDegree * 1 := Nat.mul_le_mul h2 h1
      _ < d := by simpa using sumBound
  have logHeightLeFinrank : ((a.map (mvPolynomialInProof_211 c').toRingHom).comp
      (Polynomial.C (mvPolynomialInProof_211 c' ℓ) * Polynomial.X)).eval₂
      (aeval t).toRingHom germInProof_16 = 0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : (aeval t).toRingHom (mvPolynomialInProof_211 c' ℓ) = mvPolynomialInProof_13 (algebraMap F K ∘ c') t ℓ := by
      rw [he]; rfl
    rw [h1, ← he]
    exact hav
  rcases Polynomial.comp_eq_zero_iff.mp (hminImpl _ hb logHeightLeFinrank) with h | ⟨_, h⟩
  · have h1 := congrArg (fun q => q.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [he]
    change (aeval t) ((mvPolynomialInProof_211 c').toRingHom (a.coeff k)) = 0
    rw [h1, map_zero]
  · have h1 := congrArg (fun q => q.coeff 1) h
    simp at h1
    exact absurd h1 hℓ

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory

namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps

theorem pderivEqMvPolynomial {τ σ F : Type} [CommRing F] [DecidableEq σ] (w : τ → F) (i : σ)
    (R : MvPolynomial (τ ⊕ σ) ℤ) : pderiv i (mvPolynomialInProof_211 w R) =
        mvPolynomialInProof_211 w (pderiv (Sum.inr i) R) := by
  classical
  refine pderivEqPolynomial _ (Sum.inr i) i (fun j => ?_) R
  rcases j with k | j
  · simp
  · simp [pderiv_X, Pi.single_apply]

def mvPolynomialInProof_198 {τ ι : Type} {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ →ₐ[ℤ] MvPolynomial (τ ⊕ Option (Fin s)) ℤ :=
  aeval (Sum.elim (fun k => X (Sum.inl k))
      (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o))))

def mvPolynomialInProof_228 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (ι ⊕ Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  aeval (Sum.elim (fun l => C (μ l : F)) X)

theorem mvPolynomialIdentity_60 {τ ι F : Type} [CommRing F] {s : ℕ} (w : τ → F) (μ : ι → ℕ)
    (R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ) :
    mvPolynomialInProof_211 w (mvPolynomialInProof_198 μ R) = mvPolynomialInProof_228 μ (mvPolynomialInProof_211 w R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [mvPolynomialInProof_211, mvPolynomialInProof_198, mvPolynomialInProof_228]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rcases i with k | l | o <;> simp [mvPolynomialInProof_211, mvPolynomialInProof_198, mvPolynomialInProof_228]

theorem mvPolynomialLeTotalDegree_3 {ι F : Type} [Field F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    (mvPolynomialInProof_228 μ R).totalDegree ≤ R.totalDegree :=
  polynomialLeNatDegree _ (fun j => by
    rcases j with l | o
    · exact (totalDegree_C _).le.trans zero_le_one
    · exact (totalDegree_X o).le) R

theorem pderivEqMvPolynomial_2 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv none (mvPolynomialInProof_228 μ R) = mvPolynomialInProof_228 μ (pderiv (Sum.inr none) R) := by
  classical
  refine pderivEqPolynomial _ (Sum.inr none) none (fun j => ?_) R
  rcases j with l | o
  · simp
  · simp [pderiv_X, Pi.single_apply]

theorem totalDegreeBound_5 {σ F : Type} [Field F] {V W : MvPolynomial σ F} (hW : W ≠ 0)
    (h : V ∣ W) :
    V.totalDegree ≤ W.totalDegree := by
  obtain ⟨q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hW) (right_ne_zero_of_mul hW)]
  omega

theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBoundedDegreeCondition g q)
    (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' q :=
  ⟨h.1.trans hg, fun k => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hg (h.2 k)⟩

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
