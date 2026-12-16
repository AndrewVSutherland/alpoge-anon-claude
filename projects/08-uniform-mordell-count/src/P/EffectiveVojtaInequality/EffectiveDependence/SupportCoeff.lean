module

public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

namespace CardGenCondition

variable {σ : Type}

def supportCoeff_6 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem supportCoeffEqCoeff_4 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    supportCoeff_6 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem supportCoeffBound_12 (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P + Q) ≤ supportCoeff_6 P + supportCoeff_6 Q := by
  classical
  rw [supportCoeffEqCoeff_4 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_4 P _ Finset.subset_union_left, supportCoeffEqCoeff_4 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem supportCoeffBound_19 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_6 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_6 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_6]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_12 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffEqNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff_6 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeff_6]
  · simp [supportCoeff_6, support_monomial, hc]

theorem supportCoeffBound_16 (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P * Q) ≤ supportCoeff_6 P * supportCoeff_6 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound_19 _ _).trans ?_
  unfold supportCoeff_6
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound_19 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supportCoeffEqNatAbs, Int.natAbs_mul]

theorem supportCoeffEqOne_5 : supportCoeff_6 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supportCoeffEqNatAbs]
  rfl

theorem supportCoeffBound_30 (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff_6 (P ^ k) ≤ supportCoeff_6 P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne_5]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_16 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (h : g ≤ g') : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change supportCoeff_6 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [supportCoeffEqOne_5]
  exact Nat.one_le_two_pow

theorem boundedDegree_87 {g : ℕ} {c a : MvPolynomial σ ℤ} (hc : Bounded g c) (ha : Bounded g a) (m : ℕ) :
    Bounded (g + m * g) (c * a ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hc.1 ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ha.1))), ?_⟩
  change supportCoeff_6 (c * a ^ m) ≤ _
  refine (supportCoeffBound_16 _ _).trans ((Nat.mul_le_mul hc.2 ((supportCoeffBound_30 _ _).trans
    (Nat.pow_le_pow_left ha.2 m))).trans (le_of_eq ?_))
  rw [← pow_mul, ← pow_add, Nat.mul_comm g m]

theorem boundedDegreeOptionEquivLeft {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded g H) (k : ℕ) :
    Bounded g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  constructor
  · by_cases hk : k ≤ H.totalDegree
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_optionEquivLeft_add_le ℤ σ H k hk).trans hH.1)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, totalDegree_zero]
      · exact Nat.zero_le _
      · rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans_lt (Nat.lt_of_not_le hk)
  · refine le_trans ?_ hH.2
    have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) := by
      intro d d' h
      ext i
      simpa using DFunLike.congr_fun h (some i)
    change ∑ d ∈ _, _ ≤ _
    simp_rw [optionEquivLeft_coeff_coeff]
    rw [← Finset.sum_image (f := fun u => (H.coeff u).natAbs) (fun d _ d' _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
    exact mem_support_iff.mpr hd

theorem optionEquivLeftLeN {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded g H) :
    (optionEquivLeft ℤ σ H).natDegree ≤ g := by
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans hH.1

theorem optionEquivLeftIntegral {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded g H) :
    NatDegreeBoundedDegreeCondition (g + g * g) (optionEquivLeft ℤ σ H).integralNormalization := by
  classical
  have hn := optionEquivLeftLeN hH
  refine ⟨Polynomial.natDegree_integralNormalization.le.trans (hn.trans (Nat.le_add_right _ _)), fun k => ?_⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  · exact boundedDegreeMvPolynomial_2 _
  · refine boundedDegree (boundedDegree_87 (boundedDegreeOptionEquivLeft hH k)
      (boundedDegreeOptionEquivLeft hH _) _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hn)

theorem optionEquivLeftEqAeval_4 {K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) : MvPolynomial σ ℤ →+* K) x = aeval (fun o : Option σ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o
    · rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    · rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]; simp

theorem injectiveAeval_2 (E : FieldCharZeroCharZeroQuotData) :
    Function.Injective ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) :=
  E.indep.restrictScalars (K := ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))

theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g ≤ G' g ∧ G (g + g * g) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have hitImpl : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hle _)
  refine ⟨(hitImpl 99 g).trans (hL.2 g), ?_⟩
  have hsq : g + g * g ≤ G g := by
    refine le_trans ?_ (hL.1.2 g)
    calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc G (g + g * g) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hL.1.1 hsq
    _ ≤ G^[2] (G^[97] g) := (hL.1.1.iterate 2) (hitImpl 97 g)
    _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
    _ ≤ G' g := hL.2 g

theorem isFractionRingEqX (E : FieldCharZeroCharZeroQuotData) {x : E.K} (hx : x ∈ gen E.y) :
    ∃ ξ : FractionRing (MvPolynomial E.τ ℤ), IsFractionRing.lift (injectiveAeval_2 E) ξ = x := by
  let φ : FractionRing (MvPolynomial E.τ ℤ) →+* E.K := IsFractionRing.lift (injectiveAeval_2 E)
  let T : IntermediateField ℚ E.K := φ.fieldRange.toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : gen E.y ≤ T := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap _ _ (X i), by rw [IsFractionRing.lift_algebraMap]; simp⟩)
  exact RingHom.mem_fieldRange.mp (hle hx)

theorem evalEqAeval_36 (E : FieldCharZeroCharZeroQuotData) {x : E.K} (hx : x ∈ gen E.y) {W : Polynomial (MvPolynomial E.τ ℤ)}
    (hW : W.Monic) (a : MvPolynomial E.τ ℤ)
    (hWx : W.eval₂ ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) (aeval E.y a * x) = 0) :
    ∃ q, W.eval q = 0 ∧ aeval E.y a * x = aeval E.y q := by
  obtain ⟨ξ, hξ⟩ := isFractionRingEqX E hx
  have hφ : ∀ r, IsFractionRing.lift (injectiveAeval_2 E)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) r) = aeval E.y r :=
    IsFractionRing.lift_algebraMap (injectiveAeval_2 E)
  have hEvalAlgebraMap : W.eval₂ (algebraMap _ _)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) a * ξ) = 0 := by
    apply (IsFractionRing.lift (injectiveAeval_2 E)).injective
    rw [Polynomial.hom_eval₂, map_mul, hφ, hξ, map_zero]
    convert hWx using 2
    exact RingHom.ext hφ
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (⟨W, hW, hEvalAlgebraMap⟩ : IsIntegral (MvPolynomial E.τ ℤ) (algebraMap _ (FractionRing (MvPolynomial E.τ ℤ)) a * ξ))
  refine ⟨q, IsFractionRing.injective (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) ?_, ?_⟩
  · rw [map_zero, ← Polynomial.eval₂_at_apply, hq]
    exact hEvalAlgebraMap
  · rw [← hφ q, hq, map_mul, hφ, hξ]

end CardGenCondition

open CardGenCondition in
theorem hmonoHG : LiftQuotCondition_2 := by
  intro G G' hL oneLeExpExp E g x hcard hx hxs
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hxs
  have hψ := injectiveAeval_2 E
  have hP0 : optionEquivLeft ℤ E.τ H ≠ 0 := fun h =>
    hH0 ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hPx := (optionEquivLeftEqAeval_4 E.y x H).trans hAevalIdentity_5
  have hdegImpl : 1 ≤ (optionEquivLeft ℤ E.τ H).natDegree := by
    by_contra h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_le h))
    rw [hC, Polynomial.eval₂_C] at hPx
    exact hP0 (by rw [hC, hψ (hPx.trans (map_zero _).symm), map_zero])
  have ha : aeval E.y (optionEquivLeft ℤ E.τ H).leadingCoeff ≠ 0 := fun h =>
    hP0 (Polynomial.leadingCoeff_eq_zero.mp (hψ (h.trans (map_zero _).symm)))
  obtain ⟨q, hPolynomialMonicIntegral, hq⟩ := evalEqAeval_36 E hx (Polynomial.monic_integralNormalization hP0)
    (optionEquivLeft ℤ E.τ H).leadingCoeff
    ((Polynomial.integralNormalization_eval₂_leadingCoeff_mul hdegImpl _ x).trans (by rw [hPx, mul_zero]))
  have hqb := oneLeExpExp (g + g * g) E.τ _ q (hcard.trans (Nat.le_add_right _ _))
    (Polynomial.monic_integralNormalization hP0) (optionEquivLeftIntegral boundedDegree_138) hPolynomialMonicIntegral
  obtain ⟨hg, hG⟩ := leAddRightLeSelfPowLe hL g
  exact ⟨q, _, boundedDegree hqb hG, boundedDegree (boundedDegreeOptionEquivLeft boundedDegree_138 _) hg, ha, hq⟩

end Arithmetic.V.EffectiveForm.SizeCalculus
