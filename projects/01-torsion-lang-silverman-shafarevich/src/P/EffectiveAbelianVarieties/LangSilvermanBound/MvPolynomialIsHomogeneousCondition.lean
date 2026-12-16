import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace PrimPartNeZeroIsGCDMonoidTheory

open MvPolynomial

section SubgroupCoreConditionCondition

variable {σ ν : Type}

theorem mvPolynomialIdentity_5 {H : MvPolynomial σ ℂ} {D : ℕ} (hH : H.IsHomogeneous D)
    (t : ℂ) (y : σ → ℂ) : eval (t • y) H = t ^ D * eval y H := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = D := by
    have := hH (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

def natDegreeLtDerivative : Option ν → Option (Option ν) := fun o => o.elim none fun k => some (some k)

theorem injectiveInProof_199 : Function.Injective (natDegreeLtDerivative (ν := ν)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [natDegreeLtDerivative]

noncomputable def mvPolynomialPolynomial_5 :
    MvPolynomial (Option (Option ν)) ℂ →ₐ[ℂ] MvPolynomial (Option ν) ℂ :=
  aeval fun o => o.elim (X none) fun o' => o'.elim 1 fun k => X (some k)

noncomputable def aevalIdentity_19 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    MvPolynomial (Option (Option ν)) ℂ :=
  ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename natDegreeLtDerivative B) * X (some none) ^ (D - j)

theorem aevalIdentityIsHomogeneous (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (aevalIdentity_19 D B).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have := (homogeneousComponent_isHomogeneous j (rename natDegreeLtDerivative B)).mul
    ((isHomogeneous_X ℂ (some none : Option (Option ν))).pow (D - j))
  convert this using 1
  rw [Finset.mem_range] at hj
  omega

theorem renameEqB (B : MvPolynomial (Option ν) ℂ) :
    mvPolynomialPolynomial_5 (rename natDegreeLtDerivative B) = B := by
  rw [mvPolynomialPolynomial_5, aeval_rename]
  convert aeval_X_left_apply B
  funext o
  rcases o with _ | _ <;> rfl

theorem aevalIdentityEqP {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) :
    mvPolynomialPolynomial_5 (aevalIdentity_19 D B) = B := by
  have e : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename natDegreeLtDerivative B) =
      rename natDegreeLtDerivative B := by
    conv_rhs => rw [← sum_homogeneousComponent (rename natDegreeLtDerivative B)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun j _ hj => ?_).symm
    · have := totalDegree_rename_le natDegreeLtDerivative B
      omega
    · refine homogeneousComponent_eq_zero _ _ ?_
      rw [Finset.mem_range] at hj
      omega
  have one : mvPolynomialPolynomial_5 (X (some none) : MvPolynomial (Option (Option ν)) ℂ) = 1 := by
    simp [mvPolynomialPolynomial_5]
  simp only [aevalIdentity_19, map_sum, map_mul, map_pow, one, one_pow, mul_one]
  rw [← map_sum, e, renameEqB]

theorem aevalIdentityLeDegreeOf (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (aevalIdentity_19 D B).degreeOf none ≤ B.degreeOf none := by
  classical
  refine (degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j _ => (degreeOf_mul_le _ _ _).trans ?_)
  have h1 : (homogeneousComponent j (rename natDegreeLtDerivative B)).degreeOf none ≤ B.degreeOf none := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [← degreeOf_rename_of_injective injectiveInProof_199 none]
    refine monomial_le_degreeOf _ ?_
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    rw [MvPolynomial.mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  have h2 : (X (some none) ^ (D - j) : MvPolynomial (Option (Option ν)) ℂ).degreeOf none = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
    simp [degreeOf_X]
  omega

theorem evalEqMvPolynomial_2 (y : Option (Option ν) → ℂ) (hy : y (some none) = 1)
    (H : MvPolynomial (Option (Option ν)) ℂ) : eval (y ∘ natDegreeLtDerivative) (mvPolynomialPolynomial_5 H) = eval y H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialPolynomial_5]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases o with _ | _ | k <;> simp [mvPolynomialPolynomial_5, natDegreeLtDerivative, hy]

theorem evalIdentity_371 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (y : Option (Option ν) → ℂ) (hy : y (some none) ≠ 0) :
    eval y H =
      y (some none) ^ D * eval (fun o => y (natDegreeLtDerivative o) / y (some none)) (mvPolynomialPolynomial_5 H) := by
  have e : y = y (some none) • fun o => y o / y (some none) := funext fun o => by
    simp [mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [mvPolynomialIdentity_5 hH]
  congr 1
  exact (evalEqMvPolynomial_2 _ (div_self hy) H).symm

theorem hEqZero_3 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (h : mvPolynomialPolynomial_5 H = 0) : H = 0 := by
  have : H * X (some none) = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y (some none) = 0
    · rw [hy, mul_zero]
    · rw [evalIdentity_371 hH y hy, h, map_zero, mul_zero, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right (X_ne_zero _)

end SubgroupCoreConditionCondition

section FinalStage

variable {ν A : Type} (q : A → Option (Option ν) → ℂ)

noncomputable def commonInProof (a : A) (o : Option ν) : ℂ := q a (natDegreeLtDerivative o) / q a (some none)

def EvalCondition (B : MvPolynomial (Option ν) ℂ) : Prop :=
  ∀ a, q a (some none) ≠ 0 → eval (commonInProof q a) B = 0

def MvPolynomialIsHomogeneousCondition_92 (D k : ℕ) : Prop := ∃ Q : MvPolynomial (Option (Option ν)) ℂ,
  Q ≠ 0 ∧ Q.IsHomogeneous D ∧ Q.degreeOf none ≤ k ∧ ∀ a, eval (q a) Q = 0

variable {q}

theorem evalIdentity_127 {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) {a : A}
    (ha : q a (some none) ≠ 0) :
    eval (q a) (aevalIdentity_19 D B) = q a (some none) ^ D * eval (commonInProof q a) B := by
  rw [evalIdentity_371 (aevalIdentityIsHomogeneous D B) _ ha, aevalIdentityEqP hB]
  rfl

theorem evalIdentity_359 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) {a : A} (ha : q a (some none) ≠ 0) :
    eval (q a) H = q a (some none) ^ D * eval (commonInProof q a) (mvPolynomialPolynomial_5 H) :=
  evalIdentity_371 hH _ ha

theorem evalCondition_3 (common : ModelTranscendentalCondition.MvPolynomialIsHomogeneousCondition_12 q) {B₁ B₂ : MvPolynomial (Option ν) ℂ}
    (h : EvalCondition q (B₁ * B₂)) : EvalCondition q B₁ ∨ EvalCondition q B₂ := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n₁, n₂⟩ := hn
  simp only [EvalCondition, not_forall, exists_prop] at n₁ n₂
  obtain ⟨a₁, h₁, e₁⟩ := n₁
  obtain ⟨a₂, h₂, e₂⟩ := n₂
  let H : Option Bool → MvPolynomial (Option (Option ν)) ℂ := fun t => t.elim (X (some none))
    fun b => cond b (aevalIdentity_19 B₁.totalDegree B₁) (aevalIdentity_19 B₂.totalDegree B₂)
  obtain ⟨a, ha⟩ := common (Option Bool) H <| by
    rintro (_ | _ | _)
    · exact ⟨⟨1, isHomogeneous_X _ _⟩, a₁, by simpa [H] using h₁⟩
    · refine ⟨⟨_, aevalIdentityIsHomogeneous _ _⟩, a₂, ?_⟩
      simp only [H, Option.elim, Bool.cond_false]
      rw [evalIdentity_127 le_rfl h₂]
      exact mul_ne_zero (pow_ne_zero _ h₂) e₂
    · refine ⟨⟨_, aevalIdentityIsHomogeneous _ _⟩, a₁, ?_⟩
      simp only [H, Option.elim, Bool.cond_true]
      rw [evalIdentity_127 le_rfl h₁]
      exact mul_ne_zero (pow_ne_zero _ h₁) e₁
  have h0 : q a (some none) ≠ 0 := by simpa [H] using ha none
  have n1 := ha (some true)
  have n2Impl := ha (some false)
  simp only [H, Option.elim, Bool.cond_true, Bool.cond_false] at n1 n2Impl
  rw [evalIdentity_127 le_rfl h0] at n1 n2Impl
  have := h a h0
  rw [map_mul] at this
  exact mul_ne_zero (right_ne_zero_of_mul n1) (right_ne_zero_of_mul n2Impl) this

variable (free : ∀ (Q : MvPolynomial (Option ν) ℂ) n, Q.IsHomogeneous n →
  (∀ a, eval (q a ∘ some) Q = 0) → Q = 0)
include free

theorem aevalIdentity_40 : ∃ a, q a (some none) ≠ 0 := by
  by_contra! h
  exact X_ne_zero (R := ℂ) (none : Option ν)
    (free _ 1 (isHomogeneous_X _ _) fun a => by simpa using h a)

theorem evalEqZero_175 (common : ModelTranscendentalCondition.MvPolynomialIsHomogeneousCondition_12 q) {D : ℕ}
    {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) (hvImpl : EvalCondition q B) (a : A) :
    eval (q a) (aevalIdentity_19 D B) = 0 := by
  by_contra h
  obtain ⟨a', ha'⟩ := common Bool (fun t => cond t (aevalIdentity_19 D B) (X (some none))) <| by
    rintro (_ | _)
    · obtain ⟨a₀, h₀⟩ := aevalIdentity_40 free
      exact ⟨⟨1, isHomogeneous_X _ _⟩, a₀, by simpa using h₀⟩
    · exact ⟨⟨D, aevalIdentityIsHomogeneous D B⟩, a, h⟩
  have h0 : q a' (some none) ≠ 0 := by simpa using ha' false
  have := ha' true
  simp only [Bool.cond_true] at this
  rw [evalIdentity_127 hB h0, hvImpl a' h0, mul_zero] at this
  exact this rfl

theorem notExistsRenameEqOfVarsSubsetRange (D : ℕ) : ¬MvPolynomialIsHomogeneousCondition_92 q D 0 := by
  rintro ⟨Q, LatticeSubmoduleCondition, hQ, d0, hvImpl⟩
  obtain ⟨R, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _)
    fun o ho => by
      rcases o with _ | o
      · exact absurd (Nat.le_zero.1 d0) (mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 ho))
      · exact ⟨o, rfl⟩
  refine LatticeSubmoduleCondition ?_
  rw [free R D ((IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective _)).1 hQ)
    fun a => by simpa only [eval_rename] using hvImpl a, map_zero]

theorem kLeDegreeOf (common : ModelTranscendentalCondition.MvPolynomialIsHomogeneousCondition_12 q) {D k : ℕ}
    (hk : ∀ j < k, ¬MvPolynomialIsHomogeneousCondition_92 q D j) {B : MvPolynomial (Option ν) ℂ} (constantZeroImpl : B ≠ 0)
    (hB : B.totalDegree ≤ D) (hvImpl : EvalCondition q B) : k ≤ B.degreeOf none := by
  by_contra! h
  exact hk _ h ⟨aevalIdentity_19 D B, fun e => constantZeroImpl (by rw [← aevalIdentityEqP hB, e, map_zero]),
    aevalIdentityIsHomogeneous D B, aevalIdentityLeDegreeOf D B,
    evalEqZero_175 free common hB hvImpl⟩

end FinalStage

theorem finsuppMemSupport {κ : Type} [Fintype κ] (d : ℕ) : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous d →
    ∃ ρ : (Fin d → κ) → ℂ, Q = ∑ m, C (ρ m) * ∏ j, X (m j) ∧
      ∀ m, ρ m ≠ 0 → (∑ j, Finsupp.single (m j) 1) ∈ Q.support := by
  classical
  induction d with
  | zero =>
    intro Q hQ
    obtain ⟨c, rfl⟩ : ∃ c, Q = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ)⟩
    refine ⟨fun _ => c, by simp, fun m hm => ?_⟩
    simpa [MvPolynomial.mem_support_iff] using hm
  | succ d ih =>
    intro Q hQ
    choose ρ hρ hs using fun i => ih (pderiv i Q) hQ.pderiv
    refine ⟨fun m => ((d + 1 : ℕ) : ℂ)⁻¹ * ρ (m 0) (Fin.tail m), ?_, fun m hm => ?_⟩
    · have e : Q = C ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ i, X i * pderiv i Q := by
        rw [hQ.sum_X_mul_pderiv, nsmul_eq_mul, ← mul_assoc,
          ← map_natCast (C : ℂ →+* MvPolynomial κ ℂ), ← C_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), C_1, one_mul]
      rw [e, ← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hρ i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, C_mul]
      change _ = C _ * C (ρ i m) * _
      ring
    · have h := hs (m 0) (Fin.tail m) (right_ne_zero_of_mul hm)
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at h
      rw [MvPolynomial.mem_support_iff]
      convert left_ne_zero_of_mul h using 2
      rw [Fin.sum_univ_succ, add_comm]
      rfl

open Polynomial in
theorem natDegreePos_6 {R K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K]
    [CharZero K] [Algebra R K] [IsFractionRing R K] (V : R[X] → Prop) (t : R[X] → ℕ) {D k : ℕ}
    (mvPolynomialInProof : 0 < k) (hV : ∀ A B, V (A * B) → V A ∨ V B)
    (ht : ∀ A B, A ≠ 0 → B ≠ 0 → t (A * B) = t A + t B)
    (least : ∀ A, A ≠ 0 → t A ≤ D → V A → k ≤ A.natDegree) {P : R[X]} (P0 : P ≠ 0)
    (evalIff_6 : t P ≤ D) (submoduleInProof_189 : V P) (hk : P.natDegree ≤ k) :
    0 < P.natDegree ∧ (P.map (algebraMap R K)).Separable := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid R)
  have e := P.eq_C_content_mul_primPart
  have c0 : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 P0
  have C0 : Polynomial.C P.content ≠ 0 := Polynomial.C_ne_zero.2 c0
  have p0 := P.primPart_ne_zero
  have algebraMapIdentity_3 := ht _ _ C0 p0
  rw [← e] at algebraMapIdentity_3
  have prim := P.isPrimitive_primPart
  have hd := P.natDegree_primPart
  have primeWittVector_2 := least P P0 evalIff_6 submoduleInProof_189
  have hPrimPartEqSubmodule : V P.primPart := (hV _ _ (e ▸ submoduleInProof_189)).resolve_left fun h => by
    have := least _ C0 (by omega) h
    rw [Polynomial.natDegree_C] at this
    omega
  have vanishingIdealEqIdeal : Irreducible P.primPart := by
    refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have A0Impl : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact p0 hAB
      have constantZeroImpl : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact p0 hAB
      have detFinThree_19 := ht _ _ A0Impl constantZeroImpl
      have hNatDegreeMulIdentity := natDegree_mul A0Impl constantZeroImpl
      rw [← hAB] at detFinThree_19 hNatDegreeMulIdentity
      have unit : ∀ E F : R[X], P.primPart = E * F → F.natDegree = 0 → IsUnit F :=
        fun E F h hF => by
          have iooCarrier := Polynomial.eq_C_of_natDegree_eq_zero hF
          rw [iooCarrier]
          refine Polynomial.isUnit_C.2 (prim _ ?_)
          rw [h]
          exact dvd_mul_of_dvd_right ⟨1, by rw [mul_one]; exact iooCarrier⟩ E
      rcases hV _ _ (hAB ▸ hPrimPartEqSubmodule) with h | h
      · have := least A A0Impl (by omega) h
        exact Or.inr (unit A B hAB (by omega))
      · have := least B constantZeroImpl (by omega) h
        exact Or.inl (unit B A (hAB.trans (mul_comm A B)) (by omega))
  refine ⟨mvPolynomialInProof.trans_le primeWittVector_2, ?_⟩
  have sep := ((prim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 vanishingIdealEqIdeal).separable
  rw [e, Polynomial.map_mul, Polynomial.map_C]
  refine sep.of_dvd ((Polynomial.isUnit_C.2 ?_).mul_left_dvd.2 dvd_rfl)
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 c0).isUnit

theorem optionEquivLeftEqAeval_4 {ν R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : ν → S)
    (t : S) (B : MvPolynomial (Option ν) R) :
    (optionEquivLeft R ν B).eval₂ (aeval x).toRingHom t = aeval (fun o => o.elim t x) B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p r hp hr => simp only [map_add, Polynomial.eval₂_add, hp, hr]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

end PrimPartNeZeroIsGCDMonoidTheory

open PrimPartNeZeroIsGCDMonoidTheory MvPolynomial in
theorem elimValuationIdentity : LogHeightFinrankCondition := by
  intro _ G M L _ z hz M₀ hM f i hf δ
  classical
  let e : Option (Option (Fin G)) → toLexInProof (Fin G) 4 := fun o => o.elim i f
  let q : V (Fin G) → Option (Option (Fin G)) → ℂ := fun a => valuationIdentity_4 4 z.Ω a ∘ e
  have even : Even 4 := by decide
  have common : ModelTranscendentalCondition.MvPolynomialIsHomogeneousCondition_12 q := ModelTranscendentalCondition.ofFiniteSecGt z.pNeEval even e
  have free : ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (q a ∘ some) Q = 0) → Q = 0 := hf
  have isHomogeneousIffClosure : ∃ k, MvPolynomialIsHomogeneousCondition_92 q δ k := by
    obtain ⟨Q, LatticeSubmoduleCondition, hQ, hvImpl⟩ := ModelTranscendentalCondition.isHomogeneousIffClosure z.pNeEval even four_ne_zero e
    exact ⟨δ, Q, LatticeSubmoduleCondition, hQ, (degreeOf_le_totalDegree _ _).trans hQ.totalDegree_le, hvImpl⟩
  set k := Nat.find isHomogeneousIffClosure
  obtain ⟨Q₀, hFindSpec_5, inrInProof_38, hFindSpec_4, hFindSpec_3⟩ := Nat.find_spec isHomogeneousIffClosure
  have mvPolynomialInProof : 0 < k := Nat.pos_of_ne_zero fun h =>
    notExistsRenameEqOfVarsSubsetRange free δ (h ▸ Nat.find_spec isHomogeneousIffClosure)
  have least : ∀ B : MvPolynomial (Option (Fin G)) ℂ, B ≠ 0 → B.totalDegree ≤ δ →
      EvalCondition q B → k ≤ B.degreeOf none := fun B constantZeroImpl hB hvImpl =>
    kLeDegreeOf free common (fun j hj => Nat.find_min isHomogeneousIffClosure hj) constantZeroImpl hB hvImpl
  obtain ⟨ρ, hElimIdentity_5, subalgebraInProof_270⟩ := finsuppMemSupport δ Q₀ inrInProof_38
  obtain ⟨y₀, hy₀⟩ : ∃ y, eval y Q₀ ≠ 0 := by
    by_contra! h
    exact hFindSpec_5 (MvPolynomial.funext fun y => by simp [h y])
  choose x hx hh using rootInfinitePlace G 4 M L z M₀ (dvd_trans (dvd_mul_right 4 _) hM)
  let logLeFinrank : (Fin δ → Option (Option (Fin G))) → ℕ := fun m => ∑ j, Finsupp.single (m j) 1 none
  let r : ((Fin G → ℤ) × (Fin G → ℤ)) ⊕ {m // k < logLeFinrank m} → (Fin δ → Option (Option (Fin G))) → L :=
    Sum.elim (fun l m => ∏ j, x l (e (m j))) fun m' m => if m = m'.1 then 1 else 0
  have scale : ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ m : Fin δ → Option (Option (Fin G)),
      ∏ j, q (nNeValuation M l) (m j) = c ^ δ * z.i (∏ j, x l (e (m j))) := fun l => by
    obtain ⟨c, c0, hc⟩ := hx l
    refine ⟨c, c0, fun m => ?_⟩
    simp only [q, Function.comp_apply, hc, Pi.smul_apply, smul_eq_mul, map_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, v1, v2, -, gLePow⟩ := ModelTranscendentalCondition.sumNeLogHeight z.i r (h := δ * logHeight z.y)
    (mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (by
      rintro (l | ⟨m', hm'⟩)
      · refine (ModelTranscendentalCondition.logHeightGt fun _ : Fin δ => x l ∘ e).trans ?_
        refine (Finset.sum_le_sum fun _ _ => (logHeight_comp_le e (x l)).trans (hh l)).trans ?_
        simp
      · have e3Impl : (r (Sum.inr ⟨m', hm'⟩)) ^ 3 = r (Sum.inr ⟨m', hm'⟩) := funext fun m => by
          simp only [r, Sum.elim_inr, Pi.pow_apply]
          split_ifs <;> norm_num
        have := logHeight_pow (r (Sum.inr ⟨m', hm'⟩)) 3
        rw [e3Impl, Nat.cast_ofNat] at this
        have : logHeight (r (Sum.inr ⟨m', hm'⟩)) = 0 := by linarith
        rw [this]
        exact mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (fun m => ∏ j, y₀ (m j)) ρ
    (by
      rintro (l | ⟨m', hm'⟩)
      · obtain ⟨c, c0, hc⟩ := scale l
        have h := hFindSpec_3 (nNeValuation M l)
        rw [hElimIdentity_5] at h
        simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at h
        simp_rw [hc] at h
        refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero δ c0)
        rw [Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [r, Sum.elim_inl]
        ring
      · simp only [r, Sum.elim_inr, apply_ite z.i, map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_contra hρ
        have := (monomial_le_degreeOf none (subalgebraInProof_270 m' hρ)).trans hFindSpec_4
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at this
        exact absurd this (not_le.2 hm'))
    (by
      rw [hElimIdentity_5] at hy₀
      simpa using hy₀)
  have hTopIdentity_19 : ∀ m, k < logLeFinrank m → v m = 0 := fun m hm => by
    simpa [r] using v1 (Sum.inr ⟨m, hm⟩)
  have hzi : ∀ c : L, z.i c = algebraMap AlgebraicNumbers ℂ (c : AlgebraicNumbers) := fun c => by rw [hz]; rfl
  let polynomialNode : MvPolynomial (Option (Option (Fin G))) ℂ := ∑ m, C (z.i (v m)) * ∏ j, X (m j)
  have comapAlgebraMap_11 : polynomialNode.IsHomogeneous δ := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul
    (by simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ (m j)) _
  have hPolynomialNodeDistinct : polynomialNode ≠ 0 := fun h => v2 (by simpa [polynomialNode] using congrArg (eval y₀) h)
  have hEvalIdentity_65 : ∀ a, eval (q a) polynomialNode = 0 := fun a => by
    have := ModelTranscendentalCondition.valuationIdentityEqZero_4 keyEval z.pNeEval even M₀ hM e
      (fun m => z.i (v m)) (fun l => by
        obtain ⟨c, c0, hc⟩ := scale l
        have h := congrArg z.i (v1 (Sum.inl l))
        simp only [r, Sum.elim_inl, map_sum, map_mul, map_zero] at h
        have hc' : ∀ m : Fin δ → Option (Option (Fin G)),
            ∏ j, valuationIdentity_4 4 z.Ω (nNeValuation M l) (e (m j)) = c ^ δ * z.i (∏ j, x l (e (m j))) := hc
        change ∑ m, z.i (v m) * ∏ j, valuationIdentity_4 4 z.Ω (nNeValuation M l) (e (m j)) = 0
        simp_rw [hc', mul_left_comm _ (c ^ δ), ← Finset.mul_sum, h, mul_zero]) a
    simpa [polynomialNode, q] using this
  let AlgebraicNumbersAddMonoidEndData : MvPolynomial (Option (Fin G)) AlgebraicNumbers :=
    ∑ m, C (v m : AlgebraicNumbers) * ∏ j, (m j).elim (X none) fun o => o.elim 1 fun k => X (some k)
  have hOptionEquivLeftIdentity_2 : optionEquivLeft AlgebraicNumbers (Fin G) AlgebraicNumbersAddMonoidEndData = hNeBoundedDegree v := by
    simp only [AlgebraicNumbersAddMonoidEndData, hNeBoundedDegree, map_sum, map_mul, map_prod, optionEquivLeft_C]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  have hAlgebraMapEqPolynomialNode : map (algebraMap AlgebraicNumbers ℂ) AlgebraicNumbersAddMonoidEndData = mvPolynomialPolynomial_5 polynomialNode := by
    simp only [AlgebraicNumbersAddMonoidEndData, polynomialNode, map_sum, map_mul, map_C, map_prod, hzi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mvPolynomialPolynomial_5, aeval_C]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp
  have hEvalConditionIdentity : EvalCondition q (map (algebraMap AlgebraicNumbers ℂ) AlgebraicNumbersAddMonoidEndData) := fun a ha => by
    have := hEvalIdentity_65 a
    rw [evalIdentity_359 comapAlgebraMap_11 ha, ← hAlgebraMapEqPolynomialNode] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha)
  have hCommon : AlgebraicNumbersAddMonoidEndData ≠ 0 := fun h =>
    hPolynomialNodeDistinct (hEqZero_3 comapAlgebraMap_11 (by rw [← hAlgebraMapEqPolynomialNode, h, map_zero]))
  have hTotalDegreeEqBy_13 : AlgebraicNumbersAddMonoidEndData.totalDegree ≤ δ := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j _ => (?_ : _ ≤ 1)).trans (by simp))
    rcases m j with _ | _ | k <;> simp [totalDegree_X]
  have derivationSubmodule : (hNeBoundedDegree v).natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    by_cases hm : v m = 0
    · simp [hm]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun j _ => (?_ : _ ≤ Finsupp.single (m j) 1 none)) ?_
    · rcases m j with _ | _ | k <;> simp
    · exact not_lt.1 (mt (hTopIdentity_19 m) hm)
  have inj := (algebraMap AlgebraicNumbers ℂ).injective
  let back := (optionEquivLeft AlgebraicNumbers (Fin G)).symm
  have hBackBound : ∀ A : (MvPolynomial (Fin G) AlgebraicNumbers)[X], A ≠ 0 → (back A).totalDegree ≤ δ →
      EvalCondition q (map (algebraMap AlgebraicNumbers ℂ) (back A)) → k ≤ A.natDegree := by
    intro A A0Impl tA hvImpl
    have constantZeroImpl : map (algebraMap AlgebraicNumbers ℂ) (back A) ≠ 0 := by
      rw [Ne, ← map_zero (map (algebraMap AlgebraicNumbers ℂ)), (map_injective _ inj).eq_iff]
      simpa [back] using A0Impl
    have t : (map (algebraMap AlgebraicNumbers ℂ) (back A)).totalDegree ≤ δ :=
      le_trans (Finset.sup_mono (support_map_subset _ _)) tA
    have d : (map (algebraMap AlgebraicNumbers ℂ) (back A)).degreeOf none ≤ (back A).degreeOf none :=
      degreeOf_le_iff.2 fun m hm => monomial_le_degreeOf _ (support_map_subset _ _ hm)
    have := (least _ constantZeroImpl t hvImpl).trans d
    rwa [← natDegree_optionEquivLeft, AlgEquiv.apply_symm_apply] at this
  have sep := natDegreePos_6 (K := FractionRing (MvPolynomial (Fin G) AlgebraicNumbers))
    (fun A => EvalCondition q (map (algebraMap AlgebraicNumbers ℂ) (back A))) (fun A => (back A).totalDegree) mvPolynomialInProof
    (fun A B h => evalCondition_3 common (by simpa only [map_mul] using h))
    (fun A B A0Impl constantZeroImpl => by
      simp only [map_mul]
      exact totalDegree_mul_of_isDomain (by simpa [back] using A0Impl) (by simpa [back] using constantZeroImpl))
    hBackBound (P := hNeBoundedDegree v) (by rw [← hOptionEquivLeftIdentity_2]; simpa using hCommon)
    (by rw [← hOptionEquivLeftIdentity_2, AlgEquiv.symm_apply_apply]; exact hTotalDegreeEqBy_13)
    (by rw [← hOptionEquivLeftIdentity_2, AlgEquiv.symm_apply_apply]; exact hEvalConditionIdentity) derivationSubmodule
  refine ⟨v, sep, ?_, fun b hb => ?_⟩
  · refine gLePow.trans (le_of_eq ?_)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  · rw [← hOptionEquivLeftIdentity_2, optionEquivLeftEqAeval_4, aeval_def, eval₂_eq_eval_map]
    convert hEvalConditionIdentity (((4 : ℕ) : ℝ) • b) hb using 2
    congr 1
    funext o
    rcases o with _ | k <;> rfl

end ExplicitAbelianVarieties.RelativeFormImpl
