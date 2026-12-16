import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

open MvPolynomial

namespace SiegelOptimalBounds.TorCondition
open SiegelModularVarieties.F

lemma coeffMemK_2 {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

lemma coeffMemK {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => coeffMemK_2 ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

lemma mvPolynomialMemK {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

lemma mvPolynomialIdentity_21 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

lemma evalIff_17 {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (totalDegreeEqAeval θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : totalDegreeEqAeval θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [totalDegreeEqAeval, div_eq_inv_mul]
  rw [h, mvPolynomialIdentity_21 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

lemma divDivDivCancelRightEq {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : totalDegreeEqAeval θ c₀ τ b / totalDegreeEqAeval θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

lemma torCondition {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : IntermediateFieldFiniteDimensional E d x) : IntermediateFieldFiniteDimensional E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

lemma isHomogeneousNeZero_3 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : ClosedImpl X (mvPolynomialIsHomogeneous_3 θ AlgebraicNumbersImpl) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ AlgebraicNumbersImpl) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, hAlgebraMapEqAeval_2, hfp⟩ := hf
  obtain ⟨m, F, isHomogeneousInProof_97, hFc, rfl⟩ := hT hAlgebraMapEqAeval_2
  exact ⟨F, ⟨m, isHomogeneousInProof_97⟩, hFc, fun τ hτ => hτ.2 _ hAlgebraMapEqAeval_2, hfp⟩

lemma isAlgClosedAlgebraicNumbers : IsAlgClosed AlgebraicNumbersImpl :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

theorem mulVecIdentity (hK2 : ModelClosedConditionCondition_2) (subgroupInProof_124 : subgroupInProof_7) (hP2 : BinaryPolynomialImpl) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ}
    (hM : ModelInProof X θ 𝒯) (hSp : Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ) {n B d : ℕ} (hTotalDegreeLePow : ∀ p ∈ X, IntermediateFieldFiniteDimensional ⊥ n (θ p) → ∃ N ≤ B, EncArrTopEncData (sp p) N)
    {E : Subfield ℂ} (he : ∀ (x : κ → ℂ) (c₀ : κ) (G : MvPolynomial κ ℂ), x c₀ = 1 → IntermediateFieldFiniteDimensional E d x → (∀ m, G.coeff m ∈ AlgebraicNumbersImpl) →
      eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (idealMvPolynomial_5 AlgebraicNumbersImpl x), eval x' G ≠ 0 ∧ IntermediateFieldFiniteDimensional ⊥ n x') {p : A} (hp : p ∈ X)
    (hdegImpl : IntermediateFieldFiniteDimensional E d (θ p)) : ∃ N ≤ B, EncArrTopEncData (sp p) N := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | subMembershipSubalgebra S ∧ (∃ N ≤ B, EncArrTopEncData S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (B)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, hCsubN⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, hCsubN⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ AlgebraicNumbersImpl) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, hdefImpl⟩ := hSp.sub S hS
    exact isHomogeneousNeZero_3 (((subgroupInProof_124 A κ X θ).1 S hsub.1).2.1 _ hdefImpl) hp hpS
  choose! F isHomogeneousInProof_97 hFc hFMemDep hFNotMemP using hF
  obtain ⟨T, hAevalIdentity_236, hPowEqPolynomial⟩ := hM.aevalIdentity_3 p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have hCoeffMemSubring : ∀ n, G.coeff n ∈ AlgebraicNumbersImpl :=
    coeffMemK_2
      (coeffMemK _ _ fun i _ => mvPolynomialMemK _ i)
      (coeffMemK _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have hLeast_2 : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := totalDegreeEqAeval θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have hSubfieldIdentity_10 : IntermediateFieldFiniteDimensional E d x :=
    torCondition (fun a b => divDivDivCancelRightEq hc₀ a b) hdegImpl
  have hEvalNeZero : eval x G ≠ 0 := by
    rw [hLeast_2]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp hPowEqPolynomial i hi
    · obtain ⟨m, hm⟩ := isHomogeneousInProof_97 S (hfin.mem_toFinset.mp hS)
      exact fun h => hFNotMemP S (hfin.mem_toFinset.mp hS) ((evalIff_17 hm hc₀).1 h)
  obtain ⟨x', hLeast_4, hAevalIdentity_72, coeffInProof_54⟩ := he x c₀ G hx₀ hSubfieldIdentity_10 hCoeffMemSubring hEvalNeZero
  rw [hLeast_2] at hAevalIdentity_72
  have := isAlgClosedAlgebraicNumbers
  have hAlgebraicNumbersEqTop : MvPolynomialIsHomogeneousCondition_9 θ AlgebraicNumbersImpl X := (hSp.sub X hSp.top).2
  have hle : existsDifferentiableOnMetric θ c₀ X ≤ idealMvPolynomial_5 AlgebraicNumbersImpl x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 hAlgebraicNumbersEqTop AlgebraicNumbersImpl inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', hLeast_8, hLeast_7, hLeast_3⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' hLeast_4 ⟨T, hAevalIdentity_236, left_ne_zero_of_mul hAevalIdentity_72⟩
  have hHconjIdentity : p' ∈ X := hLeast_8.1
  have hByIdentity_160 : p' ∈ sp p := by
    obtain ⟨⟨hSpecialisesIdentity, hLeast_6⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, hdefImpl⟩ := hSp.sub _ hSpecialisesIdentity
    obtain ⟨T', hT', hHTInProof_5⟩ := ((subgroupInProof_124 A κ X θ).1 _ hsub.1).2.1 _ hdefImpl
    rw [hHTInProof_5] at hLeast_6 ⊢
    refine ⟨hHconjIdentity, fun f hf => ?_⟩
    obtain ⟨m, P, houseInProof_7, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (evalIff_17 houseInProof_7 hc₀).2 (hLeast_6.2 _ hf)
    exact hLeast_8.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m houseInProof_7
  have hBotIdentity_3 : IntermediateFieldFiniteDimensional ⊥ n (θ p') :=
    torCondition (fun a b => by rw [← hLeast_3, divDivDivCancelRightEq hLeast_7]) coeffInProof_54
  obtain ⟨N, hN, hLeast_9⟩ := hTotalDegreeLePow p' hHconjIdentity hBotIdentity_3
  have hByIdentity_169 : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' hHconjIdentity).1.1, ⟨N, hN, hLeast_9⟩, hpn⟩
    obtain ⟨m, hm⟩ := isHomogeneousInProof_97 _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← hLeast_3]
      exact (evalIff_17 hm hLeast_7).2 (hFMemDep _ hmem p' (hSp.least p' hHconjIdentity).1.2)
    exact right_ne_zero_of_mul hAevalIdentity_72 (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have hspImpl : sp p' = sp p :=
    le_antisymm ((hSp.least p' hHconjIdentity).2 ⟨(hSp.least p hp).1.1, hByIdentity_160⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' hHconjIdentity).1.1, hByIdentity_169⟩)
  exact ⟨N, hN, hspImpl ▸ hLeast_9⟩

end SiegelOptimalBounds.TorCondition
