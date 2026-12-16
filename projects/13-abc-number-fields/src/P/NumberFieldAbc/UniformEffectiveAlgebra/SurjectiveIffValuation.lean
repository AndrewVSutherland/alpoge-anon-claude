import P.NumberFieldAbc.UniformEffectiveAlgebra.Coord

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionBoundedDegreeCondition_5

variable {σ : Type}

theorem boundedDegree (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem boundedDegreeMvPolynomial (hL : MvPolynomialBoundedDegreeCondition) (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem boundedDegree_3 (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem boundedDegree_4 (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, hpowImpl, -⟩ := hL σ σ g 0 P 0
  exact hpowImpl hP k

theorem boundedDegreeMembership_3 {τ : Type} (hL : MvPolynomialBoundedDegreeCondition) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, Bounded 1 (F i)) : Bounded n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hspImpl, -⟩ := hL σ τ 1 1 0 0
  have h := (hspImpl t F hF).2
  rw [mul_one] at h
  exact boundedDegree hL ht h

theorem logBound_6 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end CardConditionBoundedDegreeCondition_5

open CardConditionBoundedDegreeCondition_5 in
theorem boundedDegreeCoord : CardConditionBoundedDegreeCondition_5 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : Bounded (s + r) (∏ l, coordImpl (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    boundedDegreeMembership_3 hL Finset.univ _ (by simp) fun l _ => boundedDegreeMvPolynomial hL _
  have hd : Bounded (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, polyInProof_3 (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    boundedDegreeMembership_3 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [polyInProof_3, le_refl, ↓reduceIte]
      exact boundedDegreeMvPolynomial hL _
  unfold polyInProof_10
  exact boundedDegree hL (logBound_6 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (boundedDegree_3 hL (boundedDegree_4 hL hc D) (boundedDegree_4 hL hd _))

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

theorem arithmeticFixedDegree_14 : BoundedDegreeValuationIdentity := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs htrImpl hra hl hi hend hcol hSphereMembership
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (htrImpl j f q)
  · rcases o with _ | j
    · exact hF _ _ (hend f)
    · exact hF _ _ (hSphereMembership j f)

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

private theorem prodIdentity_87 {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem prodIdentityMulOne : ArithmeticFixedDegreeCondition_3 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prodIdentity_87 F N k hk, hE, mul_one]

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace DerivationPolyCondition

theorem derivationFieldIdentity {s r : ℕ} {φ γ R : Type} [CommRing R] (P : ShapeKindData s r φ) (c : γ → R)
    (x : ArithmeticFixedDegreeCarrier s r φ → R) (z : IterateClass s r φ R)
    (hν : ∀ l k, z.ν l k = derivationInProof_2 c x (polyInProof l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    derivationInProof_2 c x (P.fieldIdentity (polyInProof_6 (γ := γ)) j l k) = P.fieldIdentity z j l k := by
  unfold ShapeKindData.fieldIdentity
  split_ifs <;> simp [polyInProof_6, hν]

end DerivationPolyCondition

theorem ringHomMapDet : DerivationPolyCondition := by
  intro s r φ γ R _ P c x z hν
  refine ⟨DerivationPolyCondition.derivationFieldIdentity P c x z hν, fun j => ?_⟩
  rw [polyInProof_7, RingHom.map_det]
  congr 1
  ext a b
  simp [DerivationPolyCondition.derivationFieldIdentity P c x z hν]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace EvalDerivationCondition

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev surjectiveIffValuation : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ ArithmeticFixedDegreeCarrier s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem addIdentity_362 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem mulIdentity_366 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem mvPolynomialIdentity_31 (c : γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => derivationInProof_2 c x (coordImpl l)) (subst c P) =
      derivationInProof_2 c x (rename surjectiveIffValuation (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, derivationInProof_2]
  | add p q hp hq => simp only [addIdentity_362, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [mulIdentity_366, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, derivationInProof_2, coordImpl, surjectiveIffValuation]

theorem evalEqDerivation_7 (c : γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => derivationInProof_2 c x (coordImpl l)) (pderiv (Sum.inr j) (subst c P)) =
      derivationInProof_2 c x (rename surjectiveIffValuation (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [addIdentity_362, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => derivationInProof_2 c x (coordImpl l)) (pderiv (Sum.inr j) (subst c (X v))) =
        derivationInProof_2 c x (rename surjectiveIffValuation (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, derivationInProof_2, coordImpl, surjectiveIffValuation, pderiv_X, Pi.single_apply]
    simp only [mulIdentity_366, map_mul, pderiv_mul, map_add, hp, hX, mvPolynomialIdentity_31]

end EvalDerivationCondition

open EvalDerivationCondition in
theorem matrixDependentRingHom : EvalDerivationCondition := by
  intro s r φ R _ 𝓛 c x
  simp only [matrixDependent, matrixMvPolynomial_7]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact evalEqDerivation_7 c x j (𝓛.ρ i)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace DerivationCoordCondition

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem mvPolynomialIdentity_31 (c : γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = derivationInProof_2 c x (coordImpl (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = derivationInProof_2 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (derivationInProof_2 c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → ArithmeticFixedDegreeCarrier s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [derivationInProof_2]) fun i => by
      rcases i with g | l
      · simp [derivationInProof_2]
      · simp [hw l, coordImpl, derivationInProof_2]
  exact RingHom.congr_fun h Q

theorem pderivIdentity_21 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderivEqAeval_2 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderivIdentity_21 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end DerivationCoordCondition

open DerivationCoordCondition in
theorem elimMapSum : DerivationCoordCondition := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact mvPolynomialIdentity_31 c x z.x hx (𝓛.ρ i)
  · simp only [evalEqZero_4, polynomialFractionRing, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderivEqAeval_2, mvPolynomialIdentity_31 c x z.x hx]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V SumAssocPolyTheory

namespace CardConditionDerivationCondition_2

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem powIdentity_21 {α : Type} [CommMonoid α] (F : ArithmeticFixedDegreeCarrier_2 s r φ → α) (a : ArithmeticFixedDegreeCarrier_2 s r φ)
    (n : ℕ) : ∏ x, F x ^ derivativeEqHahnSeries a n x = F a ^ n := by
  simp [derivativeEqHahnSeries, pow_ite]

theorem prodEqShape {α : Type} [CommMonoid α] (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ)
    (F : ArithmeticFixedDegreeCarrier_2 s r φ → α) :
    ∏ x, F x ^ inrInlShape_2 P j f x = F (inrInl_6 (P.shape f).real) * ∏ i, F (inrInl_16 j f i) := by
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, powIdentity_21]
  rw [Finset.prod_comm]
  simp only [powIdentity_21, pow_one]

omit [Fintype φ] in
theorem addBound_136 (P : ShapeKindData s r φ) (j : Fin (s + 1)) (f : φ) (x : ArithmeticFixedDegreeCarrier_2 s r φ) :
    inrInlShape_2 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : ArithmeticFixedDegreeCarrier_2 s r φ, derivativeEqHahnSeries a 1 x ≤ 1 := fun a => by
    unfold derivativeEqHahnSeries; split_ifs <;> simp
  simp only [inrInlShape_2, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end CardConditionDerivationCondition_2

open CardConditionDerivationCondition_2 in
theorem dsimpHk : CardConditionDerivationCondition_2 := by
  intro hIsFractionRingEqHB hLinearIndependentGt s r D W T θ e t g φ _ _ P 𝓛 hsetImpl R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_2 P j f i)) = 0
    simp [basicOpenEqPresheaf, polyInProof_2, hk']
  · show derivationInProof_2 c x (polyInProof_3 j f q) = 0
    simp [polyInProof_3, not_le.mpr hq]
  set F : ArithmeticFixedDegreeCarrier_2 s r φ → R := fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)
  have hE : E * ∏ i, F i ^ kindInProof g = 1 := by
    rw [← hden, mul_comm]
    simp [polynomialMvPolynomial_5, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := hsetImpl; omega
  have hk : ∀ i, inrInlShape_2 P j f i ≤ kindInProof g := fun i =>
    (addBound_136 P j f i).trans (by unfold kindInProof; nlinarith)
  have hfr : ∀ (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) a,
      derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g k a) = derivationInProof_2 c x a * ∏ i, F i ^ (kindInProof g - k i) := by
    intro k a
    simp only [basicOpenEqPresheaf, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (matrixPoly_2 𝓛 j f).map (derivationInProof_2 c x)
  set M := (matrixPoly P 𝓛 j f).map (derivationInProof_2 c x)
  have hdetImpl : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show derivationInProof_2 c x (polyInProof_3 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [polyInProof_3, hki']
  have hProdEqDerivation : ∏ i, F i ^ inrInlShape_2 P j f i = derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * B.det := by
    rw [prodEqShape, hdetImpl]; rfl
  set w := E * ∏ i, F i ^ (kindInProof g - inrInlShape_2 P j f i) with hw
  have hwu : w * (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * B.det) = 1 := by
    have := hIsFractionRingEqHB R (ArithmeticFixedDegreeCarrier_2 s r φ) F (kindInProof g) (inrInlShape_2 P j f) E 1 hk hE
    rwa [one_mul, hProdEqDerivation] at this
  have hCoeffEqMulPos : (matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate).map (derivationInProof_2 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (derivationInProof_2 c x) _
  have hcol : ∀ i, derivationInProof_2 c x (polyInProof_13 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i) * B.det := by
    intro i
    rw [polyInProof_13, map_sub, map_mul, map_mul, map_intCast, map_prod, hdetImpl, ← hCoeffEqMulPos]
    rfl
  have hY : ∀ i, E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i)) =
      w * derivationInProof_2 c x (polyInProof_13 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have hradImpl : ∀ i, E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_2 P j f i)) =
      derivationInProof_2 c x (polyInProof_2 P j f i) := by
    intro i
    have := hIsFractionRingEqHB R (ArithmeticFixedDegreeCarrier_2 s r φ) F (kindInProof g) 0 E (derivationInProof_2 c x (polyInProof_2 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have hDerivationIdentity_10 : M l k = derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * derivationInProof_2 c x (size (P.shape f).real) ^
      P.σ j k * P.fieldIdentity (derivationCoord P 𝓛 D W T e t g c x E) j l k := by
    show derivationInProof_2 c x (matrixPoly P 𝓛 j f l k) = _
    simp only [matrixPoly, map_mul, map_pow]
    rw [(hLinearIndependentGt s r φ 𝓛.γ R P c x (derivationCoord P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * derivationInProof_2 c x (size (P.shape f).real) ^ P.σ j k *
      P.fieldIdentity (derivationCoord P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) *
      (E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (inrInlShape_2 P j f) (polyInProof_13 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 (polyInProof_2 P j f i)))) * B i k
  simp only [hY, hradImpl, hcol, ← hDerivationIdentity_10]
  have key : ∀ i, (derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i) * B.det)) +
      ((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i)) * B i k =
      derivationInProof_2 c x (valuationIdentity_2 (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * derivationInProof_2 c x (polyInProof_2 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end Arithmetic.FixedDegree

end
