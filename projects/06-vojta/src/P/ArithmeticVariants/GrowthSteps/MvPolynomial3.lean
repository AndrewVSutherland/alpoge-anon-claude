module
public import P.ArithmeticVariants.GrowthSteps.MatrixBound
public import P.ArithmeticVariants.GrowthSteps.IntermediateField

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)
open Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.LocLocalTensorTensorData Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.DegreeBoundCondition Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.FilterCondition

section MvPowerSeriesCondition
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (matrixInProof_23 : γ → k)

def mvPolynomialInProof_922 (derivationMvPolynomial : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (mvPolynomialInProof_352 𝒮 matrixInProof_23 derivationMvPolynomial I l) fun I' => mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I'

def mvPolynomialInProof_807 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquivLeftEqAeval_4 {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (valuationIdentity_4 t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, valuationIdentity_4]
    | some i => simp [optionEquivLeft_X_some, valuationIdentity_4]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquivLeftEqAeval_7 (ϑ : AlgebraicClosureFractionRingCarrier k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) p := by
  have hmapImpl : algebraMap (MvPolynomial (Fin s) k) (AlgebraicClosureFractionRingCarrier k s) = (aeval algebraMapMvPolynomial_6).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [algebraMapMvPolynomial_6])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (AlgebraicClosureFractionRingCarrier k s)]
  rw [Polynomial.aeval_def, hmapImpl, optionEquivLeftEqAeval_4]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquivLeftIdentity_2 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst matrixInProof_23 h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrixInProof_23 g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrixInProof_23 g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrixInProof_23 g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrixInProof_23 g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquivLeftMatrix : (optionEquivLeft k (Fin s) (subst matrixInProof_23 𝒮.W)).Monic := by
  rw [optionEquivLeftIdentity_2]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquivLeftLeNatDegree : (optionEquivLeft k (Fin s) (subst matrixInProof_23 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [optionEquivLeftIdentity_2]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem algebraicIndependent_31 : AlgebraicIndependent k (algebraMapMvPolynomial_6 : Fin s → AlgebraicClosureFractionRingCarrier k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (AlgebraicClosureFractionRingCarrier k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (AlgebraicClosureFractionRingCarrier k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (AlgebraicClosureFractionRingCarrier k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (AlgebraicClosureFractionRingCarrier k s)) ∘ X = algebraMapMvPolynomial_6 := by
    funext i
    simp [algebraMapMvPolynomial_6]
  rwa [he] at h

theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ arithmeticInProof a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem mulBoundInProof_105 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) : g * G (arithmeticInProof a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (powBoundInProof_50 hF _).1
  have h1 : arithmeticInProof a g ≤ G g := hF.2 g
  have h2 : G (arithmeticInProof a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (powBoundInProof_50 hF g).1.trans (powBoundInProof_50 hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (powBoundInProof_50 hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (arithmeticInProof a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem mvPolynomialLeTotalDegree {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem intermediateFieldInProof_114 {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end MvPowerSeriesCondition

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (matrixInProof_23 : γ → k)

theorem monicEqZero_8 {a : ℕ} {G : ℕ → ℕ} (lKCondition : CharZeroDenCondition a G) (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14)
    (finrankInProof_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (sumElimInProof_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (optionEquivLeftInProof_7 : DerivationPolynomialCondition)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.CardNatAbsCondition ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : AlgebraicClosureFractionRingCarrier k s)
    (hW : aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (subst matrixInProof_23 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (arithmeticInProof a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (arithmeticInProof a g)) ∧
      q.eval₂ (aeval fun i => aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l (some i)) /
          aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I)).toRingHom
        (aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l none) /
          aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I)) = 0 := by
  set pt := valuationIdentity_4 algebraMapMvPolynomial_6 ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → AlgebraicClosureFractionRingCarrier k s :=
    fun o => aeval pt (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l o) / aeval pt (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) with hf
  have hsa : s ≤ a := by omega
  have hPolynomialGtAlgebraMap : subst matrixInProof_23 𝒮.W ≠ 0 := by
    intro h0
    have := (optionEquivLeftMatrix 𝒮 matrixInProof_23).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have hdegImpl := fun I' => matrixBound_87 𝒮 matrixInProof_23 hg hs ha (fun x => D (matrixInProof_23 x)) I' l
  have hP : aeval pt (mvPolynomialInProof_356 𝒮 matrixInProof_23) ≠ 0 := by
    intro h0; apply hd; simp [mvPolynomialInProof_807, h0]
  have hnum : ∀ o, (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l o).totalDegree ≤ arithmeticInProof a g ∧
      aeval pt (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) * f o = aeval pt (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (hdegImpl I).2.2
    | some I' => exact (hdegImpl I').2.1
  have infinitePlaceInProof_41 : (f ∘ some) = fun I' => aeval pt (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') / aeval pt (mvPolynomialInProof_359 𝒮 matrixInProof_23 I) := by
    funext I'
    simp only [Function.comp, hf, mvPolynomialInProof_922, mvPolynomialInProof_807, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := isIntegralGtAeval 𝒮 matrixInProof_23 hLog finrankInProof_22 sumElimInProof_5 optionEquivLeftInProof_7 hfg D ϑ hW I hd l
  obtain ⟨q, hq, hNatDegreeStrictBound, hqc, hqe⟩ := lKCondition (arithmeticInProof a g) s k (AlgebraicClosureFractionRingCarrier k s) (Fin s → σ ⊕ Fin r) pt (subst matrixInProof_23 𝒮.W)
    (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l) f hsa hPolynomialGtAlgebraMap (hdegImpl I).1 hW (hdegImpl I).2.1 hd hnum
    (algebraicIndependent_31 (k := k)) (by rw [infinitePlaceInProof_41]; exact hint)
  exact ⟨q, hq, hNatDegreeStrictBound, hqc, hqe⟩

theorem aevalNeEval_4 {a : ℕ} {G G' : ℕ → ℕ} (stepsInProof : MatrixTranslateIsSymmPhaseCases a G G') (lKCondition : CharZeroDenCondition a G)
    (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14) (finrankInProof_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (sumElimInProof_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    (optionEquivLeftInProof_7 : DerivationPolynomialCondition) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.CardNatAbsCondition ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : AlgebraicClosureFractionRingCarrier k s,
        aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (subst matrixInProof_23 𝒮.W) = 0 → aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l (some i)) /
            aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I)).toRingHom
          (aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_922 𝒮 matrixInProof_23 (fun x => D (matrixInProof_23 x)) I l none) /
            aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I)) = 0 := by
  classical
  set DetSubmoduleCondition := optionEquivLeft k (Fin s) (subst matrixInProof_23 𝒮.W)
  set roots := (DetSubmoduleCondition.map (algebraMap (MvPolynomial (Fin s) k) (AlgebraicClosureFractionRingCarrier k s))).roots.toFinset
  have hNeInProof : DetSubmoduleCondition.map (algebraMap (MvPolynomial (Fin s) k) (AlgebraicClosureFractionRingCarrier k s)) ≠ 0 :=
    ((optionEquivLeftMatrix 𝒮 matrixInProof_23).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (subst matrixInProof_23 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hNeInProof, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, optionEquivLeftEqAeval_7]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((optionEquivLeftLeNatDegree 𝒮 matrixInProof_23).trans hg.2.1.1)))
  let good : AlgebraicClosureFractionRingCarrier k s → Prop := fun ϑ =>
    aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (subst matrixInProof_23 𝒮.W) = 0 ∧ aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) ≠ 0
  let liftAlgebraMap : AlgebraicClosureFractionRingCarrier k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (monicEqZero_8 𝒮 matrixInProof_23 lKCondition hLog finrankInProof_22 sumElimInProof_5 optionEquivLeftInProof_7 hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (liftAlgebraMap ϑ).Monic ∧ (liftAlgebraMap ϑ).natDegree ≤ G (arithmeticInProof a g) ∧
      ∀ n, ((liftAlgebraMap ϑ).coeff n).totalDegree ≤ G (arithmeticInProof a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (monicEqZero_8 𝒮 matrixInProof_23 lKCondition hLog finrankInProof_22 sumElimInProof_5 optionEquivLeftInProof_7 hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [liftAlgebraMap, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [liftAlgebraMap, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, liftAlgebraMap ϑ
  have inrInProof_38 : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (arithmeticInProof a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (mulBoundInProof_105 stepsInProof g)
  have hNatDegreeEqBy_14 : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have hCoeffEqBy_11 : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (coeffLeSum_2 roots liftAlgebraMap (fun _ => G (arithmeticInProof a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨isMaximalInProof_12, hNatDegreeEqLeAntisymm⟩ := polynomialEqN inrInProof_38 hNatDegreeEqBy_14
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), isMaximalInProof_12, hNatDegreeEqLeAntisymm,
    polynomialLeA_4 hCoeffEqBy_11 _, fun ϑ hW hd => ?_⟩
  have hgood : good ϑ := ⟨hW, hd⟩
  have oneLeExpExp : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero oneLeExpExp ?_) _
  have := Classical.choose_spec
    (monicEqZero_8 𝒮 matrixInProof_23 lKCondition hLog finrankInProof_22 sumElimInProof_5 optionEquivLeftInProof_7 hfg D hg hs ha ϑ hgood.1 I hgood.2 l)
  simp only [liftAlgebraMap, dite_eq_left hgood]
  exact this.2.2.2

end Relation

end Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42

namespace Arithmetic.Variants.Toolkit.ParameterDependence
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps CharZeroIsAlgClosedCondition_42
open Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.LocLocalTensorTensorData Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.DegreeBoundCondition Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.FilterCondition

theorem matrixIntermediateField : ArithmeticVariantsCondition_47 := by
  intro hLog finrankInProof_22 sumElimInProof_5 optionEquivLeftInProof_7 argumentInProof_26 a G G' stepsInProof lKCondition γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set matrixInProof_23 : γ → κ := fun x => ⟨c x, hc x⟩ with hTotalDegreeLePow
  set derivationMvPolynomial : γ → κ := fun x => D (matrixInProof_23 x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := intermediateFieldInProof_114 hκ
  choose Q isMaximalInProof_12 hNatDegreeEqLeAntisymm hQc hQe using
    fun I l => aevalNeEval_4 𝒮 matrixInProof_23 stepsInProof lKCondition hLog finrankInProof_22 sumElimInProof_5 optionEquivLeftInProof_7 hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (mvPolynomialLeTotalDegree _ _).trans (hQc I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y hminImpl v hvImpl l
  have he : ∀ h, evalDerivation c' t ϑ h = aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 h) := fun h => evalDerivationEqAeval matrixInProof_23 t ϑ h
  have hB : evalDerivation c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [FieldCharZeroCharZeroData.coordImpl, h0])
  have hA : ∀ l', evalDerivation c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [FieldCharZeroCharZeroData.coordImpl, h0])
  have hP : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ≠ 0 := by
    simp only [mvPolynomialInProof_356, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have hMatrixGt : ∀ I', 𝒮.adjugateEqPerm c' t ϑ I' * aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ s = aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') :=
    fun I' => algebraMapEqAeval_9 𝒮 matrixInProof_23 t ϑ hP I'
  have hμ : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I) ≠ 0 := by
    rw [← hMatrixGt I]
    exact mul_ne_zero hminImpl (pow_ne_zero _ hP)
  have hd : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) ≠ 0 := by
    simp only [mvPolynomialInProof_807, map_mul]
    exact mul_ne_zero hP hμ
  have hvl : v l = aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_922 𝒮 matrixInProof_23 derivationMvPolynomial I l none) / aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) :=
    eq_div_of_mul_eq hd (valuationIdentityEqAeval_4 𝒮 matrixInProof_23 t ϑ derivationMvPolynomial hP I y hvImpl l)
  have infinitePlaceInProof_41 : (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) =
      fun I' => aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_922 𝒮 matrixInProof_23 derivationMvPolynomial I l (some I')) / aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) := by
    funext I'
    simp only [mvPolynomialInProof_922, mvPolynomialInProof_807, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← hMatrixGt I', ← hMatrixGt I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := mvPolynomialInProof_807 𝒮 matrixInProof_23 I * domainGtForm (Q I l) (G' g) (G' g) (mvPolynomialInProof_922 𝒮 matrixInProof_23 derivationMvPolynomial I l) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst matrixInProof_23 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [optionEquivLeftEqAeval_7] at hθ ⊢
    by_cases h0 : aeval (valuationIdentity_4 algebraMapMvPolynomial_6 θ) (mvPolynomialInProof_807 𝒮 matrixInProof_23 I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, numEqEval _ (Q I l) _ _ (hNatDegreeEqLeAntisymm I l).le (hQc I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := argumentInProof_26 κ s _ _ (optionEquivLeftMatrix 𝒮 matrixInProof_23) hgen S' t ϑ
    (by rw [optionEquivLeftEqAeval_4, ← he]; exact hreg.1)
  rw [optionEquivLeftEqAeval_4, hF, map_mul, numEqEval _ (Q I l) _ _ (hNatDegreeEqLeAntisymm I l).le (hQc I l) _ _ hd] at hspec
  have hzeroImpl := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [evalEqCoeff_18 _ (isMaximalInProof_12 I l) (hNatDegreeEqLeAntisymm I l), ← infinitePlaceInProof_41, ← hvl] at hzeroImpl
  simpa [MvPolynomial.aeval_map_algebraMap] using hzeroImpl

end Arithmetic.Variants.Toolkit.ParameterDependence
