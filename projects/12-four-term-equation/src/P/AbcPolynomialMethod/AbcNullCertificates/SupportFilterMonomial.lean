import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace FilterPosAddFilterNegSupportFilterTheory

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem finsuppWeightApplyEq {ω ω' : ι → ℝ} {a : ProjectiveVarietiesCondition dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    asIdealEqP p ω a = asIdealEqP p ω' a := by
  simp only [asIdealEqP, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v hvImpl => by rw [h v hvImpl]

omit [Fact p.Prime] in
theorem valueEqZero_753 (a : ProjectiveVarietiesCondition dep) : asIdealEqP p (0 : ι → ℝ) a = 0 := by
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]

theorem monomialMemSubmoduleDep_9 {K : Type} [Field K] (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) {γ : ℝ} (h : asIdealEqP p ω a ≤ γ) :
    (monomial a (1 : K) : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem qMemDep_5 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h
end deg

def mvPolynomialInProof_143 {r m : ℕ} (w : elimInr (arithmeticInProof_2 r m)) : elimInr (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = LtImpl.b0Impl then 1 else 0, w.1.2), w.2⟩

theorem finsuppMapDomain_6 (p : ℕ) {r m : ℕ} (A : ProjectiveVarietiesCondition (arithmeticInProof_2 r m)) :
    asIdealEqP p (1 : Fin 7 → ℝ) (Finsupp.mapDomain mvPolynomialInProof_143 A) = asIdealEqP p (1 : LtImpl r → ℝ) A := by
  simp only [asIdealEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 prodEqMul; exact add_smul _ _ _

def E1Impl (p r m : ℕ) : ProjectiveVarietiesCondition (arithmeticInProof_2 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (elimInr_44 (LtImpl.u v j)) ((ex r j - 1) * p ^ m)

theorem elimInr_72 {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (elimInr_44 (m := m) (LtImpl.u v' j') : elimInr (arithmeticInProof_2 r m)) = elimInr_44 (LtImpl.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : elimInr (arithmeticInProof_2 r m) => w.1.1) h
    simpa [elimInr_44] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem powIdentity_844 (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    E1Impl p r m (elimInr_44 (LtImpl.u v j)) = (ex r j - 1) * p ^ m := by
  simp [E1Impl, Finsupp.finsetSum_apply, Finsupp.single_apply, elimInr_72, ite_and]

theorem valueEqZero_1418 (p : ℕ) {r m : ℕ} (w : elimInr (arithmeticInProof_2 r m)) (hw : ∀ v j, elimInr_44 (LtImpl.u v j) ≠ w) :
    E1Impl p r m w = 0 := by
  simp [E1Impl, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem grpOverEqMonomial_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    grpOver p (arithmeticInProof_2 r m) K (map (Int.castRingHom K) (mvPolynomialInProof_4 r)) = monomial (E1Impl p r m) 1 := by
  simp only [E1Impl, monomial_sum_one, ← X_pow_eq_monomial, mvPolynomialInProof_4, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk, arithmeticInProof_2, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end FilterPosAddFilterNegSupportFilterTheory

open FilterPosAddFilterNegSupportFilterTheory in
theorem submoduleInProof_440 : PrimeSubfieldCondition_34 := by
  intro hR depInProof_133 p _ r s l m k Q hr hl hk hQ1Impl hEvalEvalIdentity hZImpl
  obtain ⟨h1, h2, h3, h4, h5⟩ := depInProof_133 p r m hr
  set D1 : ℝ := ((2 * submoduleInProof_26 m * (l + s) : ℕ) : ℝ) with hD1
  set EvalEvalCondition : ℕ := submoduleInProof_26 m * (l - (2 * s + 1)) with linearCombinationInProof_4
  have hr2Impl : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h3Impl : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4Impl : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have hG0Impl : (EvalEvalCondition : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show EvalEvalCondition ≤ 2 * submoduleInProof_26 m * (l + s) by
      calc EvalEvalCondition ≤ submoduleInProof_26 m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * submoduleInProof_26 m * (l + s) := by ring)
  have hKBound : ((submoduleUniv_3 r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [submoduleUniv_3]; push_cast; ring
  have hkkImpl : ((submoduleUniv_3 r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * submoduleInProof_26 m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have hk1Impl : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold submoduleUniv_3
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold submoduleInProof_26; positivity)) (by omega))
  have colIdentityMemValuationSubring : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have hRangeIdentity_4 : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have honeImpl : ∀ l' : LtImpl r, (0 : ℝ) ≤ (1 : LtImpl r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : ProjectiveVarietiesCondition (arithmeticInProof_2 r m), (∀ w ∈ b.support, w.1.1 ∉ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r))) →
      mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (LtImpl.aevalEqCoeff : LtImpl r) ≠ LtImpl.b0Impl := by simp [LtImpl.aevalEqCoeff, LtImpl.b0Impl]
  have key : ∀ a ∈ (isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q).support,
      mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial a 1) ∈
        (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {grpOver_2 p _ r m LtImpl.maxLeRange ^ EvalEvalCondition} ⊔
          submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k) * submoduleDep p (arithmeticInProof_2 r m) _ 1 (submoduleUniv_3 r s l m) := by
    intro a ha
    obtain ⟨hs1, hs2Impl⟩ := h5 _ _ Q hD0 hQ1Impl hEvalEvalIdentity
    have hSupportFilter_2 := depIffSupport.1 hs1 a ha
    have hDistIdentity_8 := depIffSupport.1 hs2Impl a ha
    rw [hx] at hSupportFilter_2
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r))) := ⟨_, rfl⟩
    obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r))) := ⟨_, rfl⟩
    have hAddEqFinsupp : A + R = a := by rw [hA, hSubmoduleConditionEqMaxSubmodule]; exact Finsupp.filter_pos_add_filter_neg a _
    have hByIdentity_575 : ∀ w ∈ A.support, w.1.1 ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hSupportEqBy_10 : ∀ w ∈ R.support, w.1.1 ∉ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) := by
      intro w hw; rw [hSubmoduleConditionEqMaxSubmodule, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have hSupportFilter : asIdealEqP p 1 A = asIdealEqP p (valuationLtOne_2 {LtImpl.aevalEqCoeff, LtImpl.b0Impl}) a := by
      rw [← hAddEqFinsupp, mLeAdd, finsuppWeightApplyEq (ω' := 0) (a := R) (fun w hw => by simp [valuationLtOne_2, hSupportEqBy_10 w hw]),
        valueEqZero_753, add_zero]
      exact finsuppWeightApplyEq fun w hw => by simp [valuationLtOne_2, hByIdentity_575 w hw]
    have sumMemSubmodule : asIdealEqP p 1 a = asIdealEqP p 1 A + asIdealEqP p 1 R := by rw [← hAddEqFinsupp, mLeAdd]
    have hToNNRealEqCoeToNNReal_4 : 0 ≤ asIdealEqP p 1 A := degreeNonneg honeImpl A
    have hDegreeNonnegIdentity_3 : 0 ≤ asIdealEqP p 1 R := degreeNonneg honeImpl R
    have hdA : asIdealEqP p 1 A ≤ D1 := hSupportFilter ▸ hDistIdentity_8
    have hsplit : mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial a 1) =
        mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, hAddEqFinsupp]
      rw [this, map_mul, hfix R hSupportEqBy_10]
    have hFinrankEqNatDegree_2 : mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) ∈
        submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (6 * r ^ 4 * asIdealEqP p 1 A) :=
      h4 _ _ hToNNRealEqCoeToNNReal_4 (monomialMemSubmoduleDep_9 _ _ le_rfl)
    have hCoeffBound_2 : ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 7 => m + 1) (aevalAevalIdentity p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m)
        (monomial (Finsupp.mapDomain mvPolynomialInProof_143 A) 1) = mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := hByIdentity_575 _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((aevalAevalIdentity p _ r m (mvPolynomialInProof_143 w).1.1).coeff w.1.2) ^ A w = mvPolynomialInProof_72 p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have hw2Impl : w = (⟨(LtImpl.aevalEqCoeff, w.1.2), w.2⟩ : elimInr (arithmeticInProof_2 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← hw2Impl] at e
          rw [e]
          simp only [mvPolynomialInProof_143, hy, if_neg hab]
        · have hw2Impl : w = (⟨(LtImpl.b0Impl, w.1.2), w.2⟩ : elimInr (arithmeticInProof_2 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← hw2Impl] at e
          rw [e]
          simp only [mvPolynomialInProof_143, hy, if_true]
      · intro b; simp
      · intro b m1 prodEqMul; exact pow_add _ _ _

    rcases hZImpl a ha with hz | hz
    ·
      have hmem : mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) ∈ submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k := by
        rw [← hCoeffBound_2]
        unfold submoduleInProof_76 submoduleInProof_15
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain mvPolynomialInProof_143 A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact depIffSupport_3.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppMapDomain_6, hSupportFilter]; exact hz
        · refine monomialMemSubmoduleDep_9 _ _ ?_
          rw [finsuppMapDomain_6]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (monomialMemSubmoduleDep_9 _ _ ?_)
      linarith
    ·
      obtain ⟨g, hgdef⟩ : ∃ g, g = grpOver p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (mvPolynomialInProof_4 r)) :=
        ⟨_, rfl⟩
      have hle : EvalEvalCondition • E1Impl p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, elimInr_44 (LtImpl.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [powIdentity_844, hSubmoduleConditionEqMaxSubmodule, Finsupp.filter_apply, if_pos (by simp [elimInr_44])]
          by_cases he : 2 ≤ ex r j
          · calc EvalEvalCondition * ((ex r j - 1) * p ^ m) = (ex r j - 1) * EvalEvalCondition * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [valueEqZero_1418 p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - EvalEvalCondition • E1Impl p r m := ⟨_, rfl⟩
      have hAddEqHR : EvalEvalCondition • E1Impl p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have hMonomialIdentity_3 : (monomial R (1 : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)) =
          g ^ EvalEvalCondition * monomial R' 1 := by
        rw [hgdef, grpOverEqMonomial_2, monomial_pow, one_pow, monomial_mul, one_mul, hAddEqHR]
      have inrGt : asIdealEqP p 1 R = EvalEvalCondition * asIdealEqP p 1 (E1Impl p r m) + asIdealEqP p 1 R' := by
        rw [← hAddEqHR, mLeAdd]
        simp only [asIdealEqP, map_nsmul, nsmul_eq_mul]
      have hAlgebraMapIdentity_83 : 0 ≤ asIdealEqP p 1 (E1Impl p r m) := degreeNonneg honeImpl _
      have hDegreeNonnegIdentity : 0 ≤ asIdealEqP p 1 R' := degreeNonneg honeImpl _
      have hContinuousEqBy : grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.maxLeRange ∈ submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 1 := by
        have := grpOverMemSubmoduleDep (p := p) (dep := arithmeticInProof_2 r m) (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (LtImpl.maxLeRange : LtImpl r))
        exact depIffSupport.2 fun b hb => by rw [depIffSupport_2.1 this b hb]; simp
      have hg : g ∈ submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (asIdealEqP p 1 (E1Impl p r m)) := by
        rw [hgdef, grpOverEqMonomial_2]; exact monomialMemSubmoduleDep_9 _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range EvalEvalCondition, grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.maxLeRange ^ i * g ^ (EvalEvalCondition - 1 - i) :=
        ⟨_, rfl⟩
      have hgeom : S * (grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.maxLeRange - g) = grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.maxLeRange ^ EvalEvalCondition - g ^ EvalEvalCondition := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have hNatDegreeIdentity_15 : S ∈ submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (EvalEvalCondition + EvalEvalCondition * asIdealEqP p 1 (E1Impl p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i mvPolynomialInProof_63 => ?_
        have hi' : i < EvalEvalCondition := Finset.mem_range.1 mvPolynomialInProof_63
        refine qMemDep_5 ?_ (mulMemDep (powMemDep hContinuousEqBy i) (powMemDep hg (EvalEvalCondition - 1 - i)))
        have e1 : (i : ℝ) ≤ EvalEvalCondition := by exact_mod_cast hi'.le
        have e2 : ((EvalEvalCondition - 1 - i : ℕ) : ℝ) ≤ EvalEvalCondition := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have e3Impl := mul_le_mul_of_nonneg_right e2 hAlgebraMapIdentity_83
        linarith
      have hrel : grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.maxLeRange - g ∈ submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k := by
        have := hR p r m k 6 hk1Impl
        have e6 : rel r 6 = X LtImpl.maxLeRange - mvPolynomialInProof_4 r := rfl
        rw [e6] at this
        simp only [map_sub, map_X] at this
        rw [hgdef]
        exact this
      have hc : mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1 ∈
          submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (6 * r ^ 4 * asIdealEqP p 1 A + asIdealEqP p 1 R') :=
        mulMemDep hFinrankEqNatDegree_2 (monomialMemSubmoduleDep_9 _ _ le_rfl)
      have heq : mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial a 1) =
          grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.maxLeRange ^ EvalEvalCondition * (mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1) -
          (grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.maxLeRange - g) *
            (S * (mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, hMonomialIdentity_3]
        linear_combination (mvPolynomialInProof_72 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1) * hgeom
      have IsNoetherianRingIsAlgebraicCondition : 6 * (r : ℝ) ^ 4 * asIdealEqP p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left hdA (by positivity)
      have valuationSubringInProof_4 : (6 * (r : ℝ) ^ 4 - 1) * asIdealEqP p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left hdA (by linarith)
      have MatrixIntermediateFieldCondition_4 : 0 ≤ (EvalEvalCondition : ℝ) * asIdealEqP p 1 (E1Impl p r m) := mul_nonneg (Nat.cast_nonneg _) hAlgebraMapIdentity_83
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (qMemDep_5 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (qMemDep_5 ?_ (mulMemDep hNatDegreeIdentity_15 hc)))
      · rw [hKBound]; nlinarith
      · rw [hKBound]; nlinarith
  rw [← h1 Q, (isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hmonImpl : (monomial a ((isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q).coeff a) : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)) =
      (isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonImpl, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end Arithmetic.A
