import P.AbcPolynomialMethod.EffectiveAlgebraBounds.MonotoneConditionCondition
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps
open Fintype (card)

namespace DegreeDerivativeLtTotalDegreeLeOfTheory

theorem derivationEqAeval_3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    mvPolynomialInProof_13 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem evalDerivationEqAeval_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    evalMvPolynomial c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [evalMvPolynomial, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [mvPolynomialInProof_13]
  | add p q hp hq => simp [evalMvPolynomial, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalMvPolynomial, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, derivationEqAeval_3]

theorem aevalEqAlgebraMap_3 {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def mvPolynomialInProof_431 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem aevalIdentity_216 {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (mvPolynomialInProof_431 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [mvPolynomialInProof_431, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aevalEqAlgebraMap_3 (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem boundedDegreeHomogeneousComponent {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded g Q)
    (k : ℕ) :
    Bounded g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem boundedDegreeMvPolynomial_41 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded g Q) :
    Bounded (3 * g + 1) (mvPolynomialInProof_431 Q g) := by
  have h := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega)
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial none) (g - k))
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (boundedDegreeHomogeneousComponent hQ k) some))
  rw [Finset.card_range] at h
  exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) h

theorem derivationEqZero {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : AevalCondition_3 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : mvPolynomialInProof_13 (algebraMap F K ∘ c) t f = 0) : mvPolynomialInProof_13 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      mvPolynomialInProof_13 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (mvPolynomialInProof_13 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [mvPolynomialInProof_13, ψ]
      · cases i <;> simp [mvPolynomialInProof_13, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have hmapImpl : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have hMvPolynomialIdentity_32 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) hmapImpl
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) hMvPolynomialIdentity_32
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem aevalEqEvalDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        evalMvPolynomial c x Θ p := by
  rw [← evalDerivationEqAeval_2, AlgEquiv.apply_symm_apply]

theorem aevalEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        mvPolynomialInProof_13 c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl

theorem boundedDegreeOptionEquivLeft_3 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : NatDegreeBoundedDegreeCondition N p) :
    Bounded (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_16 (by rwa [AlgEquiv.apply_symm_apply])

theorem polynomialDerivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : NatDegreeBoundedDegreeCondition g W) :
    NatDegreeBoundedDegreeCondition (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (hW.2 (k + 1))
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem evalDerivationNeZero {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (maximalIdealValuation_2 : W.Monic) (hW : evalMvPolynomial c x ϑ W = 0)
    (hminImpl : ExplicitBounds.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c x ϑ W) : evalMvPolynomial c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [maximalIdealValuation_2.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [evalMvPolynomial] at hW
  have := hminImpl _ (Polynomial.degree_derivative_lt maximalIdealValuation_2.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      maximalIdealValuation_2.coeff_natDegree] at this
  simp [mvPolynomialInProof_13] at this
  exact_mod_cast this

theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ arithmeticInProof a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem mvPolynomialDistinct_2 {G : ℕ → ℕ} (inverse : PolynomialMvPolynomialCondition_3 G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (maximalIdealValuation_2 : W.Monic)
    (hW : NatDegreeBoundedDegreeCondition N W)
    (hEvalDerivationEqZero : evalMvPolynomial c t ϑ W = 0) (hminImpl : ExplicitBounds.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded N b₁) (h₂ : Bounded N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded (G N) D ∧
      Bounded (2 * G N + 1 + N) P ∧ mvPolynomialInProof_13 c t D ≠ 0 ∧
      mvPolynomialInProof_13 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', hq0Impl, hqe⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) maximalIdealValuation_2 hW
    (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof h₂) hEvalDerivationEqZero hminImpl
        (by rwa [evalDerivationEqAeval_2])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hb') h₁, hq0Impl, ?_⟩
  rw [map_mul, aevalEqEvalDerivation, hqe, evalDerivationEqAeval_2, mul_assoc, hy]

def mvPolynomialInProof_80 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem boundedDegreeEqEvalDerivation {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : NatDegreeBoundedDegreeCondition g B) (hA : ∀ l, NatDegreeBoundedDegreeCondition g (A l))
    (hBA : ∀ l, evalMvPolynomial c t ϑ B * x l = evalMvPolynomial c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : Bounded g Q) :
    Bounded (10 * (g + 1) ^ 2) (aeval (mvPolynomialInProof_80 B A) (mvPolynomialInProof_431 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (mvPolynomialInProof_80 B A) (mvPolynomialInProof_431 Q g)) =
        evalMvPolynomial c t ϑ B ^ g * mvPolynomialInProof_13 c x Q := by
  constructor
  · refine JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ?_
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.aevalLeSupportCoeff (boundedDegreeMvPolynomial_41 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) (boundedDegreeOptionEquivLeft_3 hB)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hB)
            (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _))
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by omega) (boundedDegreeOptionEquivLeft_3 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (mvPolynomialInProof_80 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (evalMvPolynomial c t ϑ B) fun i =>
            evalMvPolynomial c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aevalEqEvalDerivation c t ϑ B
      · simp only [mvPolynomialInProof_80, Option.elim_some, Sum.elim_inl, map_mul, aevalEqEvalDerivation,
            aeval_X]
      · simp only [mvPolynomialInProof_80, Option.elim_some, Sum.elim_inr, aevalEqEvalDerivation, hBA]
    rw [this, aevalIdentity_216 hQ.1, derivationEqAeval_3]

theorem derivationIdentity_30 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        mvPolynomialInProof_13 c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl

theorem toRingHomEqEvalDerivation {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = evalMvPolynomial c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalMvPolynomial]
  congr 1
  · ext q
    · simp [mvPolynomialInProof_13]
    · exact derivationIdentity_30 c x Θ v (X _)
  · simp [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21]

theorem aevalEqDerivation_3 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21 c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = mvPolynomialInProof_13 c (v ∘ co) p := by
  rw [aeval_rename, derivationEqAeval_3]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem addLePow_17 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem addLePow_24 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end DegreeDerivativeLtTotalDegreeLeOfTheory
end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
