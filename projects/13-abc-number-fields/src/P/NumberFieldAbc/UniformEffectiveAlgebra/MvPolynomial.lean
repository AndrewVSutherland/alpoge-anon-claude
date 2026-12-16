import P.NumberFieldAbc.UniformEffectiveAlgebra.Point
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition Arithmetic.V.GrowthSteps Arithmetic.V.WittTaylorExpansion
  Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

namespace DegreeDerivativeLtTotalDegreeLeOfTheory

theorem derivationEqAeval_3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem evalDerivationEqAeval_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    evalDerivation c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [evalDerivation, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [derivationInProof_2]
  | add p q hp hq => simp [evalDerivation, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalDerivation, map_mul, Polynomial.eval₂_mul] at *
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
  have h := boundedDegreeMembership_2 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => boundedDegree (by omega)
      (boundedDegree_3 (boundedDegree_4 (boundedDegreeMvPolynomial none) (g - k))
          (boundedDegreeRename (boundedDegreeHomogeneousComponent hQ k) some))
  rw [Finset.card_range] at h
  exact boundedDegree (by omega) h

theorem derivationEqZero {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : AevalCondition_2 (evalEqZero_4 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : derivationInProof_2 (algebraMap F K ∘ c) t f = 0) : derivationInProof_2 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      derivationInProof_2 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (derivationInProof_2 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [derivationInProof_2, ψ]
      · cases i <;> simp [derivationInProof_2, ψ]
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
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = evalDerivation c x Θ p := by
  rw [← evalDerivationEqAeval_2, AlgEquiv.apply_symm_apply]

theorem aevalEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        derivationInProof_2 c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl

theorem boundedDegreeOptionEquivLeft_3 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : NatDegreeBoundedDegreeCondition N p) :
    Bounded (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  boundedDegree_16 (by rwa [AlgEquiv.apply_symm_apply])

theorem polynomialDerivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : NatDegreeBoundedDegreeCondition g W) :
    NatDegreeBoundedDegreeCondition (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact boundedDegreeMvPolynomial_3 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact boundedDegree_3 (hW.2 (k + 1)) (boundedDegreeMvPolynomial_4
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem evalDerivationNeZero {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (maximalIdealValuation_2 : W.Monic) (hW : evalDerivation c x ϑ W = 0)
    (hminImpl : DegreeEvalDerivationCondition c x ϑ W) : evalDerivation c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [maximalIdealValuation_2.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [evalDerivation] at hW
  have := hminImpl _ (Polynomial.degree_derivative_lt maximalIdealValuation_2.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      maximalIdealValuation_2.coeff_natDegree] at this
  simp [derivationInProof_2] at this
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
    (hEvalDerivationEqZero : evalDerivation c t ϑ W = 0) (hminImpl : DegreeEvalDerivationCondition c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded N b₁) (h₂ : Bounded N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded (G N) D ∧
      Bounded (2 * G N + 1 + N) P ∧ derivationInProof_2 c t D ≠ 0 ∧
      derivationInProof_2 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', hq0Impl, hqe⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) maximalIdealValuation_2 hW
    (optionEquivLeftInProof h₂) hEvalDerivationEqZero hminImpl (by rwa [evalDerivationEqAeval_2])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hb') h₁, hq0Impl, ?_⟩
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
    (hBA : ∀ l, evalDerivation c t ϑ B * x l = evalDerivation c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : Bounded g Q) :
    Bounded (10 * (g + 1) ^ 2) (aeval (mvPolynomialInProof_80 B A) (mvPolynomialInProof_431 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (mvPolynomialInProof_80 B A) (mvPolynomialInProof_431 Q g)) =
        evalDerivation c t ϑ B ^ g * derivationInProof_2 c x Q := by
  constructor
  · refine boundedDegree ?_ (aevalLeSupportCoeff (boundedDegreeMvPolynomial_41 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact boundedDegree (by omega) (boundedDegreeOptionEquivLeft_3 hB)
    · exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hB) (boundedDegreeMvPolynomial _))
    · exact boundedDegree (by omega) (boundedDegreeOptionEquivLeft_3 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (mvPolynomialInProof_80 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (evalDerivation c t ϑ B) fun i =>
            evalDerivation c t ϑ B * Sum.elim c x i := by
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
    aeval (elimInProof_21 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = derivationInProof_2 c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl

theorem toRingHomEqEvalDerivation {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (elimInProof_21 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      evalDerivation c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalDerivation]
  congr 1
  · ext q
    · simp [derivationInProof_2]
    · exact derivationIdentity_30 c x Θ v (X _)
  · simp [elimInProof_21]

theorem aevalEqDerivation_3 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (elimInProof_21 c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      derivationInProof_2 c (v ∘ co) p := by
  rw [aeval_rename, derivationEqAeval_3]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem addLePow_17 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem addLePow_24 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end DegreeDerivativeLtTotalDegreeLeOfTheory
open DegreeDerivativeLtTotalDegreeLeOfTheory in
theorem coverInverse : MonotoneConditionCondition_2 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      maximalIdealValuation_2 hind hx0
    hnd hEvalDerivationEqZero hminImpl hHrest hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := derivationInProof_2 c' x θ with hValuePos_4
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, hk0Impl, hNatAbs_2, hk2Impl⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := evalDerivationNeZero c' t ϑ maximalIdealValuation_2 hEvalDerivationEqZero hminImpl
  let N₁ := 10 * (g + 1) ^ 2
  let ArithmeticSubmoduleMatrixCondition : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded N₁ b₁ ∧
      Bounded N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have honeImpl : ∀ N, Bounded N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using boundedDegreeMvPolynomial_4 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded N₁ p → ArithmeticSubmoduleMatrixCondition (ev p) := fun p hp => ⟨p, 1, hp, honeImpl N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = evalDerivation c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aevalEqEvalDerivation c' t ϑ B)
  have hLogEqBy_3 : Bounded N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (boundedDegree_4 (boundedDegreeOptionEquivLeft_3 hB) g)
  have aevalEqEvalEval : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded g Q → ∃ b, Bounded N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * derivationInProof_2 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := boundedDegreeEqEvalDerivation c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have filterInProof_54 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ hHrest
  have hDerivationIdentity_2 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded g Q → ArithmeticSubmoduleMatrixCondition (derivationInProof_2 c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := aevalEqEvalEval Q hQ
    exact ⟨b, _, hb, hLogEqBy_3, filterInProof_54, hbe.symm⟩
  have hinv : ∀ y, ArithmeticSubmoduleMatrixCondition y → y ≠ 0 → ArithmeticSubmoduleMatrixCondition y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let intermediateFieldInProof_8 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have elimInProof_170 : derivationInProof_2 c' x intermediateFieldInProof_8 = ∏ i, t i := by simp [intermediateFieldInProof_8, derivationInProof_2]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => derivationInProof_2 c' x (num f) / derivationInProof_2 c' x (den f)) ∪
    Finset.univ.image fun f => derivationInProof_2 c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), evalDerivation c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (boundedDegreeOptionEquivLeft_3 (hA l)),
        boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (boundedDegreeOptionEquivLeft_3 hB), ?_, ?_⟩
      · exact (aevalEqEvalDerivation c' t ϑ B).trans_ne hHrest
      · exact (congrArg (· * x l) (aevalEqEvalDerivation c' t ϑ B)).trans
          ((hBA l).trans (aevalEqEvalDerivation c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, hn0Impl, hd0Impl⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := aevalEqEvalEval _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := aevalEqEvalEval _ hd
      refine ⟨div_ne_zero hn0Impl hd0Impl, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero filterInProof_54 hd0Impl, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, hDerivationIdentity_2 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← elimInProof_170]
      exact hDerivationIdentity_2 intermediateFieldInProof_8 (boundedDegree (by simp; omega)
          (boundedDegreeMembership_3 Finset.univ _ fun i _ => boundedDegreeMvPolynomial _))
    · refine ⟨hNatAbs_2, ?_⟩
      have := hconst (X none + C k) (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (boundedDegree_6 (boundedDegreeMvPolynomial none) (boundedDegreeMvPolynomial_4 (by simpa using hk2Impl))))
      simpa [ev] using this
    · refine ⟨hk0Impl, ?_⟩
      have := hconst (C k) (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (boundedDegreeMvPolynomial_4 (g := 1) (by simpa using hk2Impl)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (boundedDegreeOptionEquivLeft_3 (polynomialDerivative hW)))
      rwa [aevalEqEvalDerivation] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ ArithmeticSubmoduleMatrixCondition y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have hMemUnionLeftIdentity_5 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have cardInProof_138 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have hWDvdN : NatDegreeBoundedDegreeCondition N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      Bounded N₂ D ∧ Bounded N₂ P ∧ derivationInProof_2 c' t D ≠ 0 ∧ derivationInProof_2 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, polynomialInProof_117⟩ := mvPolynomialDistinct_2 inverse c' t ϑ maximalIdealValuation_2 hWDvdN hEvalDerivationEqZero hminImpl h₁
        h₂ h0 hy
    exact ⟨D, P, boundedDegree (by omega) hD, hP, hD0, polynomialInProof_117⟩
  choose D P hD hP hD0 polynomialInProof_117 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have hValueNeZero_26 : derivationInProof_2 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {derivationInProof_2 c' t dl, (derivationInProof_2 c' t dl)⁻¹}
  have hcasesInProof : ∀ y ∈ F, y ∈ F₀ ∨ y = derivationInProof_2 c' t dl ∨ y = (derivationInProof_2 c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have hMemUnionLeftIdentity_2 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases hcasesInProof y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact hValueNeZero_26
    · exact inv_ne_zero hValueNeZero_26
  have hContinuousOnEqBy : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases hcasesInProof y hy with h | rfl | rfl
    · exact hMemUnionLeftIdentity_2 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := derivationInProof_2 c' t dl) (b := (derivationInProof_2 c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have hOneIdentity_13 : ∀ f : {y // y ∈ F}, ∃ p, Bounded N₃ p ∧ derivationInProof_2 c' t dl * f.1 = ev p := by
    intro f
    rcases hcasesInProof f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), boundedDegree ?_
        (boundedDegree_3 (hP _) (boundedDegreeRename (boundedDegreeMembership_3 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← polynomialInProof_117, aevalEqDerivation, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), boundedDegree ?_ (boundedDegreeRename (boundedDegree_3
        (boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f')
            (boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aevalEqDerivation, h, map_mul]
    · refine ⟨1, honeImpl N₃, ?_⟩
      rw [h, mul_inv_cancel₀ hValueNeZero_26, map_one]
  choose cInProof_6 cInProof_7 hOneIdentity_13 using hOneIdentity_13
  have subalgebraConditionGt_2 : ∀ y ∈ F₁, y ∈ F := fun y hy => hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_5 _ hy)
  have hCInProof_6 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => hContinuousOnEqBy _ (subalgebraConditionGt_2 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨derivationInProof_2 c' x (num f) / derivationInProof_2 c' x (den f), subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let fderivIdentity_6 : Ψ → Φ := fun f => ⟨(derivationInProof_2 c' x (den f))⁻¹, hCInProof_6 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let mulBoundInProof : Φ := ⟨ϑ + k, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let constantCoeffEqAdd : Φ := ⟨(derivationInProof_2 c' t dl)⁻¹, by simp [F]⟩
  let starIdentity_2 : Φ := ⟨(evalDerivation c' t ϑ (Polynomial.derivative W))⁻¹, hCInProof_6 (by simp [F₁])⟩
  let 𝓜 : ModelInProof γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (cInProof_6 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, hContinuousOnEqBy f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      primrecGtUnpair_2 := fun _ => pt
      monic := ⟨maximalIdealValuation_2, fun _ => Polynomial.monic_one⟩
      finrankBound_2 := fun _ => Nat.zero_le _
      finiteDimensionalLePow := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, derivationInProof_2 c' t 𝓜.dl * f.1 = evalDerivation c' t ϑ (𝓜.el f) := fun f =>
    (hOneIdentity_13 f).trans (evalDerivationEqAeval_2 c' t ϑ (cInProof_6 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCondition_2 (evalEqZero_4 c) c'' → IsUnit (derivationInProof_2 c'' T 𝓜.dl) → evalDerivation c'' T Θ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c'' T 𝓜.dl * v' f = evalDerivation c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (elimInProof_21 c' t ϑ Subtype.val) H = 0 →
        aeval (elimInProof_21 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' maximalIdealValuation_2 hminImpl hEvalDerivationEqZero hgen
      (fun f hf => derivationEqZero c t hind c'' T hc hf) hu hΘ hvImpl H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let submoduleInProof_6 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hcoord : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCondition_2 (evalEqZero_4 c) c'' → IsUnit (derivationInProof_2 c'' T 𝓜.dl) → evalDerivation c'' T Θ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c'' T 𝓜.dl * v' f = evalDerivation c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl i
    have h := spec S c'' T Θ v' hc hu hΘ hvImpl
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [elimInProof_21, co, t])
    simpa [elimInProof_21, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCondition_2 (evalEqZero_4 c) c'' → IsUnit (derivationInProof_2 c'' T 𝓜.dl) → evalDerivation c'' T Θ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c'' T 𝓜.dl * v' f = evalDerivation c'' T Θ (𝓜.el f)) →
      v' starIdentity_2 * evalDerivation c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl
    have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some starIdentity_2)) * submoduleInProof_6 - 1) (by
      rw [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X, sub_eq_zero] at h
  have theoremProved : AevalConditionIsUnitCondition 𝓜 (evalEqZero_4 c) := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ hvImpl), fun f => ?_,
      hcoord S c'' T Θ v' hc hu hΘ hvImpl, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [elimInProof_21, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [elimInProof_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [elimInProof_21, pt])
      simpa [elimInProof_21, sub_eq_zero] using h
  have complete : AevalConditionIsUnitCondition_2 𝓜 (evalEqZero_4 c) := by
    refine ⟨mulBoundInProof, sa', constantCoeffEqAdd, starIdentity_2, fun S _ c'' T Θ v' hc hu hΘ hvImpl =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ hvImpl⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl
          (X (Sum.inr (some mulBoundInProof)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [elimInProof_21, mulBoundInProof, sa'])
      simpa [elimInProof_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some constantCoeffEqAdd)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, derivationIdentity_30, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hValueNeZero_26))
      rwa [map_sub, map_mul, map_one, derivationIdentity_30, aeval_X, sub_eq_zero] at h
  have hPowEqMatrix := powBoundInProof_50 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := hPowEqMatrix b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hPowEqMatrix g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have ltTransPolynomialIdentityLt : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have hlinImpl : 6 * g + 11 ≤ G^[4] g :=
    le_trans (addLePow_17 g) ((hPowEqMatrix g).trans (h12.trans (h23.trans ltTransPolynomialIdentityLt)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := addLePow_24 _
    exact e1.trans (e2.trans ((hPowEqMatrix _).trans ltTransPolynomialIdentityLt))
  have bounded : CardBoundedDegreeCondition (G^[4] g) 𝓜 := by
    refine ⟨?_, boundedDegree ((?_ : _ ≤ N₃).trans hN₃) (boundedDegreeMembership_3 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => boundedDegree (by omega) (hW.2 j)⟩,
      fun f => optionEquivLeftInProof (boundedDegree hN₃ (cInProof_7 f)), fun _ => boundedDegreeMvPolynomial_3 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨theoremProved, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 hValueNeZero_26, hEvalDerivationEqZero, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, hvImpl⟩
  refine ⟨funext (hcoord S c'' T Θ v' hc hu hΘ hvImpl), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some (fderivIdentity_6 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ hvImpl
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ hvImpl (rename ρ h)
        (by rw [aevalEqDerivation_3]; exact hh)
    rwa [aevalEqDerivation_3] at h'

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
