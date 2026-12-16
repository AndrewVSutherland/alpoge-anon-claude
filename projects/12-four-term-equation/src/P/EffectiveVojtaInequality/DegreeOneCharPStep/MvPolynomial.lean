module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.EvalDistinctEval

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open MvPolynomial Arithmetic.V.DegreeOneTransfer
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff supportCoeffBound_2 supportCoeffBound supportCoeffLeNatAbs supportCoeffBound_3 supportCoeffIdentity)
open Fintype (card)

namespace LiftCondition_125

def imLmEqReLm (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ LeadInlCarrier ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def sumElimInProof_4 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def sumElimInProof_3 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem sumElimEqSum_2 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    sumElimInProof_4 s + sumElimInProof_3 s = s.sum fun _ n => n := by
  unfold sumElimInProof_4 sumElimInProof_3
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem infinitePlaceEqIdeal {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ sumElimInProof_4 s * w ^ sumElimInProof_3 s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold sumElimInProof_4 sumElimInProof_3 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def aevalIdentity_19 {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (imLmEqReLm γ ι φ) (monomial s 1) * X (.inl none) ^ (K - sumElimInProof_4 s) *
    X (.inr (.inl none)) ^ (K - sumElimInProof_3 s)

theorem derivationEqInl_3 {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    derivationInProof_2 c' x (aevalIdentity_19 φ K P) = (c' none * x (.inl none)) ^ K * derivationInProof_2 c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [aevalIdentity_19, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := sumElimEqSum_2 s
  have hs' := (le_totalDegree hs).trans hK
  have hfunImpl : (Sum.elim c' x ∘ imLmEqReLm γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [imLmEqReLm, hc, hx]
  have h1 : c' none ^ K = c' none ^ sumElimInProof_4 s * c' none ^ (K - sumElimInProof_4 s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ sumElimInProof_3 s * x (.inl none) ^ (K - sumElimInProof_3 s) := by
    rw [← pow_add]; congr 1; omega
  simp only [derivationInProof_2, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, hfunImpl, eval₂_monomial,
    infinitePlaceEqIdeal, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded a P) : Bounded b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem boundedDegreeAevalIdentity {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded b P)
    (hK : b ≤ K) : Bounded (2 * K) (aevalIdentity_19 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (supportCoeffBound _ _).trans ?_⟩
  · have hd := sumElimEqSum_2 s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (imLmEqReLm γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - sumElimInProof_4 s)) (X (.inr (.inl none)) ^ (K - sumElimInProof_3 s) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (imLmEqReLm γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - sumElimInProof_4 s) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
      (rename (imLmEqReLm γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (imLmEqReLm γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have hBoundedDegreeIdentity : ∀ (v : Option γ ⊕ LeadInlCarrier ι φ) (k : ℕ), supportCoeff (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, supportCoeffLeNatAbs]
            rfl
          refine (supportCoeffBound_2 _ _).trans ?_
          rw [hBoundedDegreeIdentity, mul_one]
          refine (supportCoeffBound_2 _ _).trans ?_
          rw [hBoundedDegreeIdentity, mul_one]
          refine (supportCoeffBound_2 _ _).trans ?_
          rw [C_apply, supportCoeffLeNatAbs, rename_monomial, supportCoeffLeNatAbs]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = supportCoeff (X i : MvPolynomial σ ℤ) from rfl, X, supportCoeffLeNatAbs]; norm_num⟩

theorem boundedDegree_3 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem boundedDegree_4 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P) (k : ℕ) :
    Bounded (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact boundedDegree_3 ih hP

theorem boundedDegreeMembership_3 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded k (f i)) :
    Bounded (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact boundedDegree_3 (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem boundedDegreeMembership_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded k (f i)) :
    Bounded (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (supportCoeffBound _ _).trans ?_⟩
  calc ∑ i ∈ s, supportCoeff (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem boundedDegree_5 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P) : Bounded a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (supportCoeffIdentity P).le.trans hP.2⟩

theorem boundedDegree_21 {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded a Q) :
    Bounded (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (supportCoeffBound_3 _ _).trans ?_
  rw [supportCoeffIdentity, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem boundedDegreeEval {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : NatDegreeBoundedDegreeCondition g q) (hy : Bounded g y) : Bounded ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := boundedDegreeMembership_2 (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => boundedDegree (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (boundedDegree_3 (hq.2 i) (boundedDegree_4 hy i))
  rw [Finset.card_range] at h
  exact boundedDegree (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def mvPolynomialInProof_961 (A K : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (mvPolynomialInProof_1023 optionInProof_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
      (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ A * optionInProof_2 f)

def mvPolynomialInProof_966 (e K : ℕ) (mkSingle polynomialMvPolynomial_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (mvPolynomialInProof_1023 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * polynomialMvPolynomial_6 * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
    (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

def mvPolynomialInProof_925 (A K : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (mvPolynomialInProof_1023 optionInProof_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ A * optionInProof_2 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ A * optionInProof_2 f))
    fun inlInr_146 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, mvPolynomialInProof_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ A * optionInProof_2 f) *
      (X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 inlInr_146.1 inlInr_146.2.1)) * subringZMod (inlInr_146.1, inlInr_146.2.2))

open Arithmetic.V.DegreeOneTransfer.AlgebraicNumbersPlaceCondition_4 Classical in
theorem mvPolynomialMkSingle_2 (𝒜 : UniformlyEncardCondition γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (mkSingle polynomialMvPolynomial_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) (mvPolynomialInProof_1023 optionInProof_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        derivationInProof_2 c' x mkSingle = (c' none * x (.inl none)) ^ K * derivationInProof_2 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        derivationInProof_2 c' x polynomialMvPolynomial_6 = (c' none * x (.inl none)) ^ K * derivationInProof_2 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, derivationInProof_2 c' x (mvPolynomialInProof_1023 f) = (c' none * x (.inl none)) ^ K * derivationInProof_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZImpl : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ singleMembership : φ × ζ, derivationInProof_2 c' x (subringZMod singleMembership) =
          (c' none * x (.inl none)) ^ K * derivationInProof_2 c t ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, derivationInProof_2 c' x (optionInProof_2 f) = (c' none * x (.inl none)) ^ K *
          derivationInProof_2 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    XIdentityGetCondition 𝒜 A e (mvPolynomialInProof_961 A K mkSingle mvPolynomialInProof_1023 optionInProof_2) (mvPolynomialInProof_966 e K mkSingle polynomialMvPolynomial_6 mvPolynomialInProof_1023) (mvPolynomialInProof_925 A K mkSingle mvPolynomialInProof_1023 optionInProof_2 subringZMod) := by
  unfold mvPolynomialInProof_961 mvPolynomialInProof_966 mvPolynomialInProof_925
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, derivationEqElim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := derivationIdentity_10 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, derivationInProof_2 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.polynomialMvPolynomial_5 f s)) ^ A * optionInProof_2 f) =
        (c' none * x (.inl none)) ^ K *
          inrInl_2 A x (derivationInProof_2 c t 𝒜.D) (fun f => derivationInProof_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, derivationEqElim, Sum.elim_inr, hE R c' x c t hc hx, map_prod, inrInl_2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [oneLeExpExp, map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIff_6 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (mulIff_6 hu hD' (by ring)).mpr (hs f s i)


theorem sqrtBound_3 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have hPowEqLeTrans_2 : 1000 ≤ G^[2] g := hG.1.powBoundInProof_7 g
  have a1 : g + 1 ≤ G^[1] g := hG.1.valuationStrictBound_2 g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.derivIdealSheafIterate_pow_le a2 ((by norm_num : 3 ≤ 1000).trans hPowEqLeTrans_2)
  have b3Impl : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans hPowEqLeTrans_2) (by norm_num)
  have a4Impl : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.mulLeMax b3Impl a3
  have ackBound_2 : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.add_memInProof a4Impl (hG.1.up b3Impl (by norm_num))
  have ackBound_3 := hG.1.mulLeMax ackBound_2 ackBound_2
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.mulLeMax (hG.1.up ((by norm_num : 20 ≤ 1000).trans hPowEqLeTrans_2) (by norm_num)) ackBound_3
  exact hG.le a7 (by norm_num)

end LiftCondition_125

open LiftCondition_125 in
theorem liftCondition_38 : LiftCondition_125 := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨hDb, hsizeInProof_2, hzb, hLogEqBy_3⟩ := hS
  have hw := boundedDegree_5 (hsizeInProof_2.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hToNatIdentity : g ≤ (g + 1) ^ 3 := by nlinarith
  have hprodImpl : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => boundedDegreeEval (hLogEqBy_3 f) hw
  have frameFrame : Bounded ((g + 1) ^ 3) 𝒜.D := boundedDegree hToNatIdentity hDb
  have iMemRules : ∀ f, Bounded ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => boundedDegree h2 (hβ' f)
  have iZ : ∀ singleMembership : φ × ζ, Bounded ((g + 1) ^ 3) ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)) := fun singleMembership =>
    boundedDegree h2 (boundedDegreeEval (hzb singleMembership.1 singleMembership.2) hw)
  have hEvalDistinctEqPull : Bounded ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    boundedDegree ((Nat.le_add_left _ g).trans (hprodImpl _ (by simpa using hφ))) (boundedDegreeMembership_3 _ _ fun f _ => hβ' f)
  have hBoundedDegreeIdentity_2 : ∀ f, Bounded ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    boundedDegree (hprodImpl _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (boundedDegree_3 hDb (boundedDegreeMembership_3 _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ LeadInlCarrier ι φ, Bounded M (X v) := fun v => boundedDegree (by omega) (boundedDegreeMvPolynomial v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, Bounded K P → Bounded M (aevalIdentity_19 φ K P) := fun hP =>
    boundedDegree (by omega) (boundedDegreeAevalIdentity φ hP le_rfl)
  have hfin := sqrtBound_3 hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨mvPolynomialInProof_961 A K (aevalIdentity_19 φ K 𝒜.D) (fun f => aevalIdentity_19 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => aevalIdentity_19 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    mvPolynomialInProof_966 e K (aevalIdentity_19 φ K 𝒜.D) (aevalIdentity_19 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => aevalIdentity_19 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    mvPolynomialInProof_925 A K (aevalIdentity_19 φ K 𝒜.D) (fun f => aevalIdentity_19 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => aevalIdentity_19 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun singleMembership => aevalIdentity_19 φ K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    mvPolynomialMkSingle_2 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => derivationEqInl_3 _ frameFrame.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => derivationEqInl_3 _ hEvalDistinctEqPull.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => derivationEqInl_3 _ (iMemRules f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx singleMembership => derivationEqInl_3 _ (iZ singleMembership).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => derivationEqInl_3 _ (hBoundedDegreeIdentity_2 f).1 c' x c t hc hx)⟩
  · unfold mvPolynomialInProof_961
    refine boundedDegree (le_trans ?_ hfin) (boundedDegree_3 (boundedDegree_4 (boundedDegree_3 (hX _) (hX _)) _)
      (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (hX _) _) (hH frameFrame))
        (boundedDegreeMembership_3 _ _ fun f _ => hH (iMemRules f))) (boundedDegreeMembership_3 _ _ fun f _ => boundedDegree_3 (hX _) (hX _))) (hX _)) (hX _))
        (boundedDegreeMembership_2 _ _ fun f _ => boundedDegree_3 (boundedDegree_3 (hX _) (boundedDegree_4 (hX _) _)) (hH (hBoundedDegreeIdentity_2 f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold mvPolynomialInProof_966
    refine boundedDegree (le_trans ?_ hfin) (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3
      (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (hX _) (hX _)) (hH hEvalDistinctEqPull)) (hH frameFrame)) (boundedDegreeMembership_3 _ _ fun f _ => hH (iMemRules f)))
      (boundedDegreeMembership_3 _ _ fun f _ => boundedDegree_3 (hX _) (hX _))) (hX _)) (boundedDegree_4 (boundedDegree_3 (hX _) (hX _)) _))
      (boundedDegree_4 (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | inlInr_146)
    · refine boundedDegree (le_trans ?_ hfin) (boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (boundedDegree_3 (hX _) (hX _)) _)
        (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (hX _) _) (hH frameFrame))
          (boundedDegreeMembership_3 _ _ fun f _ => hH (iMemRules f))) (boundedDegreeMembership_3 _ _ fun f _ => boundedDegree_3 (hX _) (hX _))) (hX _)))
        (boundedDegree_21 (boundedDegree_3 (hX _) (boundedDegreeMembership_2 _ _ fun f _ =>
            boundedDegree_3 (boundedDegree_3 (hX _) (boundedDegree_4 (hX _) _)) (hH (hBoundedDegreeIdentity_2 f))))
          (boundedDegree_3 (hX _) (boundedDegreeMembership_2 _ _ fun f _ =>
            boundedDegree_3 (boundedDegree_3 (hX _) (boundedDegree_4 (hX _) _)) (hH (hBoundedDegreeIdentity_2 f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine boundedDegree (le_trans ?_ hfin) (boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (boundedDegree_3 (hX _) (hX _)) _)
        (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (hX _) _)
          (boundedDegreeMembership_3 _ _ fun f _ => hH (iMemRules f))) (boundedDegreeMembership_3 _ _ fun f _ => boundedDegree_3 (hX _) (hX _))) (hX _))
          (hX _)) (boundedDegreeMembership_2 _ _ fun f _ => boundedDegree_3 (boundedDegree_3 (hX _) (boundedDegree_4 (hX _) _)) (hH (hBoundedDegreeIdentity_2 f)))))
        (boundedDegree_3 (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end Arithmetic.V.EffectiveForm.ModelProximityRelations
