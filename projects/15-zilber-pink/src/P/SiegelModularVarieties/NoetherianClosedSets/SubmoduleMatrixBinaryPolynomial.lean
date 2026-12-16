import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

namespace SiegelModularVarieties.F
open MvPolynomial

section
variable {κ : Type}

private theorem mvPolynomialIdentity_5 {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem castRingHomCoeff (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem evalEqZero_136 {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ idealMvPolynomial_5 K x) : eval x Q = 0 := by
  have hle : idealMvPolynomial_5 K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem algebraicNumbersLeK (K : Subfield ℂ) (hK : IsAlgClosed K) :
    AlgebraicNumbersImpl ≤ K := by
  intro z hz
  have hzQ : z ∈ algebraicClosure ℚ ℂ := hz
  have hAdjoinMembership_2 : IsIntegral K z := (mem_algebraicClosure_iff'.mp hzQ).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hAdjoinMembership_2))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem mulDivCancelEq {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • totalDegreeEqAeval θ c₀ τ := by
  funext c
  simp [totalDegreeEqAeval, mul_div_cancel₀ _ h]

private theorem evalEqZero_173 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (totalDegreeEqAeval θ c₀ τ) F = 0 := by
  rw [mulDivCancelEq h, mvPolynomialIdentity_5 hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem evalEqZero_163 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (totalDegreeEqAeval θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [mulDivCancelEq h, mvPolynomialIdentity_5 hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem aevalNeZero_6 (hK2 : ModelClosedConditionCondition_2) (hG : IdealMvPolynomialCondition_11) (hM : ModelInProof X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : Subvariety X (isHomogeneousIdentity θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ detLog X θ K p := by
  have indepInProof_42 : W ⊆ X := by
    obtain ⟨⟨T₀, -, hWeq⟩, -⟩ := hW
    rw [hWeq]
    exact fun τ h => h.1
  obtain ⟨τ₀, isSymmInProof_32⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (indepInProof_42 isSymmInProof_32))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, botInProof_2, T, hT, hEqInProof_38⟩ := hB W hW ⟨τ₀, isSymmInProof_32, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (existsDifferentiableOnMetric θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have hxTImpl : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine hEqInProof_38 (hgen _ (fun m => Or.inr ?_) ?_)
    · have hmapImpl : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [hmapImpl]
      exact castRingHomCoeff _ m
    · simp only [map_prod, eval_X]
      exact h0
  have indepInProof_38 : existsDifferentiableOnMetric θ c₀ X ≤ existsDifferentiableOnMetric θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨indepInProof_42 h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ indepInProof_38).1 x hx ⟨T, hT, hxTImpl⟩
  rw [botInProof_2] at hp
  refine ⟨p, hp, fun σ hσ => ⟨indepInProof_42 hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, tagInProof_11, rfl⟩ hfp
  have hstalk : eval x F = 0 := hpx ▸ evalEqZero_173 hpc hF hfp
  rw [← botInProof_2] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (tagInProof_11 m)) hstalk) k hF

private theorem iffClosedConditionDetLog (hK1 : submoduleMatrix_9) (hK2 : ModelClosedConditionCondition_2) (hMulDistinct_2 : ModelClosedConditionCondition) (hP1 : colIdentityMemValuationSubring)
    (hM : ModelInProof X θ 𝒯) (hX : MvPolynomialIsHomogeneousCondition_9 θ AlgebraicNumbersImpl X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    Subvariety X (isHomogeneousIdentity θ) (detLog X θ K p) ∧ existsDifferentiableOnMetric θ c₀ (detLog X θ K p) = idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p) ∧
      ∀ r, r ≤ dim X (isHomogeneousIdentity θ) (detLog X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p ∘ j) := by
  have hprime : (idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p)).IsPrime := (hP1 κ K (totalDegreeEqAeval θ c₀ p)).1 hK
  have honeImpl : totalDegreeEqAeval θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [honeImpl]⟩
    have hmapImpl : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := hmapImpl ▸ castRingHomCoeff (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have hAevalIdentityEqDetLog : aevalIdentity_26 X θ (idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p)) = detLog X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, tagInProof_11, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨tagInProof_11, evalEqZero_173 hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k realInProof_53 => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (totalDegreeEqAeval θ c₀ p)).2.1 Q hQ k realInProof_53)
      · rintro F ⟨hF, tagInProof_11, hstalk⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, tagInProof_11, rfl⟩ (evalEqZero_163 hc₀ hF hstalk)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p) := by
    obtain ⟨T, hT, hTne⟩ := hM.aevalIdentity_3 p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := evalEqZero_136 hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have hxiImpl : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp hTne i hi ((div_eq_zero_iff.mp hxiImpl).resolve_right hc₀)
  have hXLeMax : existsDifferentiableOnMetric θ c₀ X ≤ idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p) := by
    intro Q hQ
    have comapAlgebraMap_11 : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (totalDegreeEqAeval θ c₀ τ) Q = 0 := fun τ hτ hCardLeG =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, hCardLeG⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have polynomialEval_20 : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have hHLeAdd : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases hCardLeG : θ τ c₀ = 0
      · simp [H, hCardLeG]
      · exact evalEqZero_163 hCardLeG hH
          ((polynomialEval_20 (totalDegreeEqAeval θ c₀ τ) (div_self hCardLeG)).trans (comapAlgebraMap_11 τ hτ hCardLeG))
    have hIdealIdentity_18 : H ∈ idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH hHLeAdd)
      · rintro F ⟨hF, hprimeInProof_3, hDerivIdentity⟩
        exact Ideal.subset_span ⟨fun m => algebraicNumbersLeK K hK (hprimeInProof_3 m),
          evalEqZero_173 hc₀ hF (hDerivIdentity p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have hmkImpl : Ideal.Quotient.mk (idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have hAevalIdentity_37 : Ideal.Quotient.mk (idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p)) H =
        Ideal.Quotient.mk (idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hmkImpl]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hIdealIdentity_18 ⊢
    rw [← hAevalIdentity_37]
    exact hIdealIdentity_18
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hsvImpl, haff⟩ := (hC _ hXLeMax).2 hprime hT
  rw [hAevalIdentityEqDetLog] at hsvImpl haff
  refine ⟨hsvImpl, haff, fun r => ?_⟩
  rw [(hMulDistinct_2 A κ X θ 𝒯 hM).2 _ c₀ hsvImpl ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, haff,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (totalDegreeEqAeval θ c₀ p)).2.2 r j

end
end SiegelModularVarieties.F

theorem SiegelModularVarieties.F.submoduleMatrixBinaryPolynomial_3 : SiegelModularVarieties.F.submoduleMatrix_9 → SiegelModularVarieties.F.ModelClosedConditionCondition_2 → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.colIdentityMemValuationSubring → SiegelModularVarieties.F.IdealMvPolynomialCondition_11 → SiegelModularVarieties.F.BinaryPolynomialImpl := by
  intro hK1 hK2 hMulDistinct_2 hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => aevalNeZero_6 hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(iffClosedConditionDetLog hK1 hK2 hMulDistinct_2 hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (iffClosedConditionDetLog hK1 hK2 hMulDistinct_2 hP1 hM hX K hK hp hc₁).2⟩
