import P.NumberFieldAbc.DenominatorBounds.Bottom

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

def MonInjectiveCondition : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, varLocalHeight (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        MvPolynomialIsHomogeneousCondition_5 κ L y

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

end

end

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Arithmetic.V (derivationInProof_2)

def MvPolynomialEvalCondition_22 : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (derivationInProof_2 c x g)

def PrimeDenCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    aevalIdentityInl p K n (β := β) den ≠ 0

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

end

end

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open MvPolynomial NumberField Module Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Arithmetic.V (derivationInProof_2)

namespace DegreeApplyMonTheory

variable {F : Type} [Field F] [NumberField F]

theorem valueEqZero_189 : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, NumberField.house]

theorem bGtEq (bGt : NumberFieldMaxCondition) (n : ℕ) : varLocalHeight (n : 𝓞 F) = intLogHeight n := by
  simpa using ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem valueEqZero_122 (bGt : NumberFieldMaxCondition) : varLocalHeight (1 : 𝓞 F) = 0 := by
  simpa [intLogHeight] using bGtEq (F := F) bGt 1

theorem prodLeCard (bGt : NumberFieldMaxCondition) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    varLocalHeight (∏ i ∈ s, g i) ≤ ∑ i ∈ s, varLocalHeight (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_122 bGt]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((bGt F).2 (g a) (∏ i ∈ s, g i)).1]

theorem powLeMul (bGt : NumberFieldMaxCondition) (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  simpa using prodLeCard bGt (Finset.range n) (fun _ => x)

theorem evalLeDegree (bGt : NumberFieldMaxCondition) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, varLocalHeight (y j) ≤ B) : varLocalHeight (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (prodLeCard bGt _ _).trans (Finset.sum_le_sum fun j _ =>
    (powLeMul bGt _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem sumLeLog (bGt : NumberFieldMaxCondition) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (g i) ≤ B) : varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_189, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((bGt F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (varLocalHeight (g a)) (varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem detLeCard_3 (bGt : NumberFieldMaxCondition) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, varLocalHeight (A i j) ≤ B) :
    varLocalHeight A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have htermImpl : ∀ π : Equiv.Perm μ, varLocalHeight (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : varLocalHeight (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (prodLeCard bGt _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((bGt F).2 _ 0).2.2.1]
  refine (sumLeLog bGt _ _ (by positivity) fun π _ => htermImpl π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end DegreeApplyMonTheory

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

end

end

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)

namespace MonInjectiveCondition

theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, NumberField.house]

theorem monomialIdentity_18 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (hmonImpl : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hmonImpl.ne hi]
  · simp

theorem monomialEqZero_2 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end MonInjectiveCondition

open MonInjectiveCondition in
theorem monMonomial : MonInjectiveCondition := by
  intro σ μ _ κ mon hmonImpl hdegImpl F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← monomialIdentity_18 mon hmonImpl c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (hdegImpl b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [monomialIdentity_18 mon hmonImpl c b]
      exact hc b
    · push Not at ha
      rw [monomialEqZero_2 mon c a ha, valueEqZero_189]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

end

end

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open MvPolynomial Arithmetic.V.DegreeOneTransfer
open Arithmetic.V (derivationInProof_2)

theorem mvPolynomialInductionOn : MvPolynomialEvalCondition_22 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, derivationInProof_2]
  | add p q hp hq => simp only [specialize, derivationInProof_2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, derivationInProof_2, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

end

end

section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

namespace PrimeDenCondition_3

theorem evalIdentity_225 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem aevalIdentityEqEval_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [mvPolynomialWittVector, coe_eval₂Hom, evalIdentity_225, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, evalIdentity_225]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [aevalIdentity, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _

end PrimeDenCondition_3

open PrimeDenCondition_3 in
theorem denKey : PrimeDenCondition_3 := by
  intro p _ K _ n α β den x hn hx hEqInProof_34
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) hEqInProof_34
  rw [aevalIdentityInl, map_pow, aevalIdentityEqEval_2 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

end

end
