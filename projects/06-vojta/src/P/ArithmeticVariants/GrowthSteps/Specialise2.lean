module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition2

@[expose] public section


noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

namespace CharZeroIsAlgClosedCondition_86

theorem sumIdentity_9 {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem algebraMapIdentity_140 (mulIdentity_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (fIdentity : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have hAlgebraicIndependentEqRestrict_2 : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp hAlgebraicIndependentEqRestrict_2
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, hUbImpl⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hUbImpl
  obtain ⟨δ, -, hδ⟩ := mulIdentity_31 L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', sumIdentity_9]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have hzeroImpl : d₁ - d₂ = 0 := by
    refine fIdentity κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) hzeroImpl

end CharZeroIsAlgClosedCondition_86

namespace CharZeroIsAlgClosedCondition_86

theorem mvPolynomialIdentity_9 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem hWElim (equationInProof : DerivationPolynomialCondition) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.RegularImpl c t ϑ) (hρ : ∀ i, aeval (𝒮.coordImpl c t ϑ) (ρ i) = 0) :
    𝒮.AevalCoordCondition ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have homogeneousComponentMemMove : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (evalDerivation c t ϑ f) = 𝒮.valuationIdentity_5 c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [homogeneousComponentMemMove] using equationInProof γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have hcoord : ∀ l, d (𝒮.coordImpl c t ϑ l) = 𝒮.coordImpl c t ϑ l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [FieldCharZeroCharZeroData.coordImpl, FieldCharZeroCharZeroData.valuationIdentity_9, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [mvPolynomialIdentity_9, map_zero] at h
  simpa [hcoord] using h

end CharZeroIsAlgClosedCondition_86

namespace CharZeroIsAlgClosedCondition_86
variable {Ω : Type} [Field Ω] {s : ℕ}

def specialiseImpl {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ

variable (Ω s) in
abbrev HfinjCarrier : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S

def PolynomialMvPolynomialCondition_14 (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : HfinjCarrier Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    specialiseImpl t ϑ u ≠ 0 → specialiseImpl t ϑ u ^ n * e S t ϑ = specialiseImpl t ϑ p

namespace PolynomialMvPolynomialCondition_14
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : HfinjCarrier Ω s}

theorem specialiseImpl (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    PolynomialMvPolynomialCondition_14 u fun _ _ _ t ϑ => CharZeroIsAlgClosedCondition_86.specialiseImpl t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩

theorem congr (h : PolynomialMvPolynomialCondition_14 u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    CharZeroIsAlgClosedCondition_86.specialiseImpl t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : PolynomialMvPolynomialCondition_14 u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩

theorem natAbsMvPolynomial (a : ℤ) : PolynomialMvPolynomialCondition_14 u fun S _ _ _ _ => (a : S) :=
  (PolynomialMvPolynomialCondition_14.specialiseImpl (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp

theorem add (h : PolynomialMvPolynomialCondition_14 u e) (h' : PolynomialMvPolynomialCondition_14 u e') : PolynomialMvPolynomialCondition_14 u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem intermediateFieldGt (h : PolynomialMvPolynomialCondition_14 u e) (h' : PolynomialMvPolynomialCondition_14 u e') : PolynomialMvPolynomialCondition_14 u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem mul (h : PolynomialMvPolynomialCondition_14 u e) (h' : PolynomialMvPolynomialCondition_14 u e') : PolynomialMvPolynomialCondition_14 u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem evalLePow (h : PolynomialMvPolynomialCondition_14 u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    PolynomialMvPolynomialCondition_14 u fun S _ _ t ϑ => e S t ϑ / CharZeroIsAlgClosedCondition_86.specialiseImpl t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have hvImpl : CharZeroIsAlgClosedCondition_86.specialiseImpl t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring

theorem mprInProof {ι : Type} (F : Finset ι) (e : ι → HfinjCarrier Ω s) (h : ∀ i, PolynomialMvPolynomialCondition_14 u (e i)) :
    PolynomialMvPolynomialCondition_14 u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using natAbsMvPolynomial (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → HfinjCarrier Ω s) (h : ∀ l, PolynomialMvPolynomialCondition_14 u (x l)) :
    PolynomialMvPolynomialCondition_14 u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using natAbsMvPolynomial (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)

end PolynomialMvPolynomialCondition_14
end CharZeroIsAlgClosedCondition_86

namespace CharZeroIsAlgClosedCondition_86
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}

def mvPolynomialInProof_407 (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
theorem specialiseEqEvalDerivation (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    specialiseImpl t ϑ (h.map (mvPolynomialInProof_407 c)) = evalDerivation (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [specialiseImpl, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, evalDerivation]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [mvPolynomialInProof_407, derivationInProof_2]

def polynomialMvPolynomial_5 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (mvPolynomialInProof_407 c) * ∏ l, ((𝒮.A l).map (mvPolynomialInProof_407 c) * 𝒮.B.map (mvPolynomialInProof_407 c))

omit [Fintype γ] [DecidableEq σ] in
theorem regularIffCoeff (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.RegularImpl (algebraMap Ω S ∘ c) t ϑ ↔
      specialiseImpl t ϑ (𝒮.W.map (mvPolynomialInProof_407 c)) = 0 ∧ specialiseImpl t ϑ (polynomialMvPolynomial_5 𝒮 c) ≠ 0 := by
  simp [FieldCharZeroCharZeroData.RegularImpl, FieldCharZeroCharZeroData.coordImpl, polynomialMvPolynomial_5, specialiseEqEvalDerivation, Finset.prod_ne_zero_iff]

def pderivInProof (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    HfinjCarrier Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.coordImpl (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.coordImpl (algebraMap Ω S ∘ c) t ϑ l * 𝒮.valuationIdentity_9 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)

omit [Fintype γ] [DecidableEq σ] in
theorem evalDerivationGt (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    PolynomialMvPolynomialCondition_14 (polynomialMvPolynomial_5 𝒮 c) fun S _ _ t ϑ => evalDerivation (algebraMap Ω S ∘ c) t ϑ h :=
  (PolynomialMvPolynomialCondition_14.specialiseImpl (h.map (mvPolynomialInProof_407 c))).congr fun _ _ _ t ϑ _ => (specialiseEqEvalDerivation c t ϑ h).symm

omit [Fintype γ] [DecidableEq σ] in
theorem mvPolynomialDivisibility_6 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (mvPolynomialInProof_407 c) ∣ polynomialMvPolynomial_5 𝒮 c ∧ 𝒮.B.map (mvPolynomialInProof_407 c) ∣ polynomialMvPolynomial_5 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (mvPolynomialInProof_407 c) * 𝒮.B.map (mvPolynomialInProof_407 c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩

omit [Fintype γ] [DecidableEq σ] in
theorem coordGt_7 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    PolynomialMvPolynomialCondition_14 (polynomialMvPolynomial_5 𝒮 c) fun S _ _ t ϑ => 𝒮.coordImpl (algebraMap Ω S ∘ c) t ϑ l :=
  ((evalDerivationGt 𝒮 c (𝒮.A l)).evalLePow _ (mvPolynomialDivisibility_6 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [specialiseEqEvalDerivation]; rfl

omit [DecidableEq σ] in
theorem valuationIdentityGt_6 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    PolynomialMvPolynomialCondition_14 (polynomialMvPolynomial_5 𝒮 c) fun S _ _ t ϑ =>
      𝒮.valuationIdentity_5 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, PolynomialMvPolynomialCondition_14 (polynomialMvPolynomial_5 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (PolynomialMvPolynomialCondition_14.specialiseImpl (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [specialiseImpl]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolynomialMvPolynomialCondition_14 (polynomialMvPolynomial_5 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        evalDerivation (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    PolynomialMvPolynomialCondition_14.mprInProof _ _ fun k => (hz k).mul (evalDerivationGt 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (mvPolynomialInProof_407 c)) _ : _ ∣ polynomialMvPolynomial_5 𝒮 c)
  refine ((hd f).intermediateFieldGt (((evalDerivationGt 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).evalLePow _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [FieldCharZeroCharZeroData.valuationIdentity_5, specialiseEqEvalDerivation]

omit [DecidableEq σ] in
theorem valuationIdentityGt_8 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    PolynomialMvPolynomialCondition_14 (polynomialMvPolynomial_5 𝒮 c) fun S _ _ t ϑ =>
      𝒮.valuationIdentity_9 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((valuationIdentityGt_6 𝒮 c z (𝒮.A l)).evalLePow _ (mvPolynomialDivisibility_6 𝒮 c l).1).intermediateFieldGt
    ((valuationIdentityGt_6 𝒮 c z 𝒮.B).evalLePow _ (mvPolynomialDivisibility_6 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [FieldCharZeroCharZeroData.valuationIdentity_9, specialiseEqEvalDerivation]

omit [DecidableEq σ] in
theorem pderivInProof_7 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : PolynomialMvPolynomialCondition_14 (polynomialMvPolynomial_5 𝒮 c) (pderivInProof 𝒮 ρ c z i) :=
  PolynomialMvPolynomialCondition_14.mprInProof _ _ fun l => (PolynomialMvPolynomialCondition_14.aeval _ _ (coordGt_7 𝒮 c)).mul
    ((coordGt_7 𝒮 c l).mul (valuationIdentityGt_8 𝒮 c z l))

end CharZeroIsAlgClosedCondition_86

namespace CharZeroIsAlgClosedCondition_86

theorem specialiseEqPolynomial {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    specialiseImpl (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, specialiseImpl, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm

theorem algebraicIndependentGtAlgebraMap_6 (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj

end CharZeroIsAlgClosedCondition_86

open CharZeroIsAlgClosedCondition_86 in
theorem mulIdentityFIdentity : ArithmeticVariantsCondition_42 := by
  intro mulIdentity_31 fIdentity equationInProof hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := pderivInProof_7 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, hAlgebraMapEqBy_4, hdT⟩ := algebraMapIdentity_140 mulIdentity_31 fIdentity T (algebraicIndependentGtAlgebraMap_6 Ω s) κ hfg D
  have hgen : ∀ sumSubtypeAddSumSubtype : L, Polynomial.aeval sumSubtypeAddSumSubtype (𝒮.W.map (mvPolynomialInProof_407 c)) = 0 →
      Polynomial.aeval sumSubtypeAddSumSubtype (p * polynomialMvPolynomial_5 𝒮 c) = 0 := by
    intro sumSubtypeAddSumSubtype hW
    rw [← specialiseEqPolynomial] at hW ⊢
    by_cases hu : specialiseImpl T sumSubtypeAddSumSubtype (polynomialMvPolynomial_5 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have hIdealEqBy_3 := (regularIffCoeff 𝒮 c T sumSubtypeAddSumSubtype).2 ⟨hW, hu⟩
    have htan := hWElim equationInProof 𝒮 ρ (algebraMap Ω L ∘ c) T sumSubtypeAddSumSubtype (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using hAlgebraMapEqBy_4 ⟨c k, hc k⟩)
      hdT hIdealEqBy_3 (hvalid L T sumSubtypeAddSumSubtype hIdealEqBy_3).1 i
    have h := hp L T sumSubtypeAddSumSubtype hu
    rw [show pderivInProof 𝒮 ρ c z i L T sumSubtypeAddSumSubtype = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (regularIffCoeff 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : specialiseImpl t ϑ p = 0 := by
    have : specialiseImpl t ϑ (p * polynomialMvPolynomial_5 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)

end Arithmetic.Variants.Toolkit.ParameterDependence
