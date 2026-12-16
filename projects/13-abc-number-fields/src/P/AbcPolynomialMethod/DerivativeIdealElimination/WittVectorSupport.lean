import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import P.AbcPolynomialMethod.DerivativeIdealElimination.Comp
import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticBoundedDegree

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem injectiveInProof_43 {d n : ℕ} (l : Fin d) :
    Function.Injective (elimInr_7 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have hjj : j = j' := congrArg (fun v : elimInr (depInProof d n) => v.1.2) h
  subst hjj
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem finsuppIdentity_31 {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : ProjectiveVarietiesCondition (depInProof 1 n)) :
    mapDomainEqDegree p (mapDomain (elimInr_7 l) J) l' = if l' = l then mapDomainEqDegree p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add J J' hJImpl hJ' =>
    rw [mapDomain_add]
    simp only [mapDomainEqDegree, map_add] at hJImpl hJ' ⊢
    rw [hJImpl, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, mapDomainEqDegree, mapDomainEqDegree, Finsupp.weight_single, Finsupp.weight_single]
    have hvImpl : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [elimInr_7, h, hvImpl]
    · simp [elimInr_7, h, Ne.symm h]

private theorem valueEqZero_268 {d n : ℕ} (p : ℕ) (l : Fin d) (b : ProjectiveVarietiesCondition (depInProof d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : mapDomainEqDegree p b l = 0 := by
  rw [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hvImpl => by simp [hb v hvImpl]

private theorem sumIdentity_399 {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : ProjectiveVarietiesCondition (depInProof d n)) :
    asIdealEqP p 1 a = ∑ l, (mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [depIdentity]
  simp

theorem wittVectorSupport : FactorialConditionMonicCondition_4 := by
  intro algebraMapIdentity_3 g₁ d n M p _ hB K _ _ _ θ Q hθ hQ hspecInProof
  by_contra hAevalGtElim
  have hdegImpl : ∀ (z : Fin d → ℤ) a, a ∈ (algebraicIndependentEqZero _ K (wittVector_2 p K z) Q).support → asIdealEqP p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := existsSupport ha
    refine le_trans ?_ (depIffSupport.1 hQ q hq)
    rw [sumIdentity_399, sumIdentity_399]
    gcongr with l
    exact_mod_cast hle l
  have hAddEqMapAdd : ∀ (x y : ProjectiveVarietiesCondition (depInProof d n)) l, mapDomainEqDegree p (x + y) l = mapDomainEqDegree p x l + mapDomainEqDegree p y l :=
      fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ arithmeticExplicitInequalities d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (algebraicIndependentEqZero _ K (wittVector_2 p K z) Q).support,
        ∀ l ∈ S, (mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : wittVector_2 p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [wittVector_2]
      rw [h0, depEqAlgHom, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 hAevalGtElim
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, hBBound_8, hz0Impl, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := algebraicIndependentEqZero _ K (wittVector_2 p K z) Q with hP
      set b : ProjectiveVarietiesCondition (depInProof d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : ProjectiveVarietiesCondition (depInProof 1 n) := a.comapDomain (elimInr_7 l) (injectiveInProof_43 l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v hvImpl => by
        rw [hb, Finsupp.support_filter] at hvImpl
        exact (Finset.mem_filter.1 hvImpl).2
      have hab : a = b + mapDomain (elimInr_7 l) I := by
        ext v
        by_cases hvImpl : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (elimInr_7 l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext hvImpl.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg
              (fun v : elimInr (depInProof d n) => v.1.1 ≠ l) a (not_not.2 hvImpl),
            zero_add, mapDomain_apply_of_injective (injectiveInProof_43 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos
              (fun v : elimInr (depInProof d n) => v.1.1 ≠ l) a hvImpl,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact hvImpl (congrArg (fun v : elimInr (depInProof d n) => v.1.1) hw).symm
      obtain ⟨c, hc, htrImpl⟩ := algebraMapIdentity_3 p K d n l b hbl
      have hJlImpl : ∀ J : ProjectiveVarietiesCondition (depInProof 1 n), mapDomainEqDegree p (mapDomain (elimInr_7 l) J) l = mapDomainEqDegree p J 0 := fun J => by
        rw [finsuppIdentity_31]
        simp
      have hAnalyticOrderAtIdentity : ∀ (J : ProjectiveVarietiesCondition (depInProof 1 n)) (l' : Fin d), l' ≠ l →
          mapDomainEqDegree p (mapDomain (elimInr_7 l) J) l' = 0 :=
        fun J l' h => by
          rw [finsuppIdentity_31]
          simp [h]
      have hcP : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ submoduleDep p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine depIffSupport.2 fun J hJImpl => ?_
        have hJ' : b + mapDomain (elimInr_7 l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 hJImpl
        have h1 := hdegImpl z _ hJ'
        rw [sumIdentity_399] at h1
        rw [sumIdentity_399, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (mapDomainEqDegree p (b + mapDomain (elimInr_7 l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [hAddEqMapAdd, valueEqZero_268 p l b hbl, hJlImpl, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : arithmeticExplicitInequalities 1 n (d * M) = arithmeticExplicitInequalities d n M := by
        simp only [arithmeticExplicitInequalities]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities 1 n (d * M)) ∧
          c P ∉ submoduleDep_4 _ K (wittVector_2 p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact hcP (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have hValueNeZero_18 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hValueNeZero_18, submoduleDep_4, Submodule.mem_comap, AlgHom.toLinearMap_apply, depIffSupport_5, ← htrImpl] at hnot
      push Not at hnot
      obtain ⟨J, hJImpl, hMapDomain⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (elimInr_7 l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases hilImpl : i = l
        · rw [hilImpl, Pi.add_apply, Pi.single_eq_same, hz0Impl l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne hilImpl, add_zero]
          exact hBBound_8 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, hz0Impl i hi.2]
      · have e : wittVector_2 p K (z + Pi.single l (ω 0)) = wittVector_2 p K (Pi.single l (ω 0)) + wittVector_2 p K z := by
          funext i
          simp [wittVector_2, add_comm]
        rw [e, trdegIdentity_2, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 hJImpl
      · rw [hAddEqMapAdd]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, valueEqZero_268 p l b hbl, zero_add, hJlImpl]
          rw [sumIdentity_399, Fin.sum_univ_one] at hMapDomain
          exact hMapDomain
        · have hNeInProof : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => mapDomainEqDegree p x l') hab
          simp only [hAddEqMapAdd, hAnalyticOrderAtIdentity _ l' hNeInProof, add_zero] at e
          rw [hAnalyticOrderAtIdentity _ l' hNeInProof, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, hBBound_8, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < asIdealEqP p 1 a := depIffSupport_5.1 (hspecInProof z hBBound_8) a ha
  rw [sumIdentity_399] at h2
  have h3 : ∑ l, (mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

theorem hGGHspan : FactorialConditionMonicCondition := by
  intro hspecInProof d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero_2.2 fun I hI => ?_
  have hdegImpl : D p K I Q ∈ submoduleDep p dep K 1 N := depIffSupport.2 fun a ha =>
    (depIffSupport.1 (depMembership I hQ) a ha).trans (sub_le_self _ (degreeNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities d n M) →
      D p K I Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) 1 θ :=
          fun ω h => depIffSupport_5.2 fun a ha => by
    have h1 := depIffSupport_5.1 (depMembership_14 I (hω ω h)) a ha
    have h2 : asIdealEqP p (valuationLtOne_2 T) a ≤ asIdealEqP p 1 a :=
        supportIdentitySumLeSumLe (fun l => by unfold valuationLtOne_2; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (ArithmeticAllDegreesFormCondition.xiImpl p n K dep Ξ) (D p K I Q) ∈ submoduleDep p (depInProof d n) K 1 (M * θ) :=
    depIffSupport.2 fun a ha => (depIffSupport.1 (ArithmeticAllDegreesFormCondition.depMemMul hn powerSeriesCoeff_13 hdegImpl) a ha).trans hN
  have h0 := hspecInProof d n M p hp K θ _ hθ hsub fun ω h => ArithmeticAllDegreesFormCondition.depMembership_17 hn ω (hind ω h)
  rw [← ArithmeticAllDegreesFormCondition.evalIdentity_45 hn z, h0, map_zero]

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem cardEqDep (r n : ℕ) : Fintype.card (elimInr (depInProof r n)) = r * n := by
  let e : elimInr (depInProof r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weightEqPow (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : ProjectiveVarietiesCondition (depInProof r (m + 1))) :
    (weight (fun v : elimInr (depInProof r (m + 1)) => p ^ v.1.2) a : ℝ) = asIdealEqP p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, natDegreeBound, Pi.one_apply, one_mul, depInProof]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem evalGtLow : FactorialConditionMonicCondition_5 := by
  intro evalGt traceEqSum low p _ K _ _ _ r m N Q γ hN hp hQ hγ hExpLeN
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hkeyImpl : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold factorialInProof_5
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hleInProof : Q ∈ submoduleDep p _ K 1 (N : ℕ) := depIffSupport.2 fun a ha => (depIffSupport_2.1 hγ a ha).le.trans hExpLeN
  obtain ⟨ρ, R, hρ, hR0Impl, hRs, hIdealEqSubmonoid, factorialInProof_189⟩ :=
    evalGt p K r m Q N 1 (N + 1) hQ hleInProof Nat.one_pos hN (by rw [mul_one]) hkeyImpl
  set w : elimInr (depInProof r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have hIsWeightedHomogeneousGtOne : ExpCardCondition w R (c * ρ) := by
    intro a ha
    have h1 := depIffSupport.1 factorialInProof_189 a ha
    have h2 := weightEqPow p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hG0Impl, hMvPolynomialEqZero, hGLeJ, submoduleInProof_679⟩ := traceEqSum p (elimInr (depInProof r (m + 1))) K w _ _ R ρ c hρ hR0Impl hRs hIdealEqSubmonoid hIsWeightedHomogeneousGtOne
  have hRenameIdentity : ∀ a ∈ G.support, asIdealEqP p 1 a ≤ factorialInProof_5 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (elimInr (depInProof r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (submoduleInProof_679 a ha)
    rw [weightEqPow p a, cardEqDep, hc] at h1
    unfold factorialInProof_5
    push_cast at h1 ⊢
    have h2 : asIdealEqP p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hG0Impl
  set G' := FinsuppWeightTheory.comp p _ K (asIdealEqP p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if asIdealEqP p 1 a = asIdealEqP p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', FinsuppWeightTheory.comp, coeff_weightedHomogeneousComponent]
    rfl
  have hMulZeroDistinct : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hSubmoduleDepEqBy_5 : G' ∈ submoduleDep_2 p _ K 1 (asIdealEqP p 1 a₀) := by
    refine depIffSupport_2.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hSupportedEqBy_2 : G' ∈ supported K {v : elimInr (depInProof r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hMvPolynomialEqZero ⊢
    intro v hvImpl
    obtain ⟨d, hd, hValuationPolynomial⟩ := (mem_vars_iff_mem_support v).1 hvImpl
    exact hMvPolynomialEqZero ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hValuationPolynomial⟩)
  have hIdealDepEqBy : G' ∈ idealDep p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := FinsuppWeightTheory.depMemSubmodule (δ := asIdealEqP p 1 a₀) hγ hGLeJ 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (idealDep p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (FinsuppWeightTheory.supportedMembership_3 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hEqInProof_34⟩ := low p K r m G' (asIdealEqP p 1 a₀) hMulZeroDistinct hSupportedEqBy_2 hSubmoduleDepEqBy_5
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hRenameIdentity a₀ ha₀)
  · rw [hEqInProof_34]
    refine FinsuppWeightTheory.idealDepBound ?_ Q (FinsuppWeightTheory.idealDepMembership hIdealDepEqBy I)
    push_cast
    linarith

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section mvPolynomialInProof_91
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def mvPolynomialInProof_91 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem mvPolynomialEqCoeff_4 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (mvPolynomialInProof_91 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [mvPolynomialInProof_91, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem mvPolynomialIdentity_126 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    mvPolynomialInProof_91 ℓ (F + G) = mvPolynomialInProof_91 ℓ F + mvPolynomialInProof_91 ℓ G := by
  ext b
  simp [mvPolynomialEqCoeff_4]

private theorem mvPolynomialEqMonomial_14 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    mvPolynomialInProof_91 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [mvPolynomialEqCoeff_4, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem mvPolynomialIdentity_243 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    mvPolynomialInProof_91 ℓ (map (algebraMap K L) F * G) = F * mvPolynomialInProof_91 ℓ G := by
  classical
  ext b
  rw [mvPolynomialEqCoeff_4, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, mvPolynomialEqCoeff_4, ← Algebra.smul_def, map_smul, smul_eq_mul]

end mvPolynomialInProof_91

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]

omit [Fact p.Prime] in
private theorem grpOverIdentity_5 (R : Type) [Field R] (c : R) : grpOver p dep R (C c) = C c := by
  rw [grpOver, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem algebraMapEqAevalIdentity (l : ι) :
    map (algebraMap K L) ((aevalIdentity p dep K l).coeff 0) = (aevalIdentity p dep L l).coeff 0 := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem algebraMapEqGrpOver (g : MvPolynomial ι K) :
    map (algebraMap K L) (grpOver p dep K g) = grpOver p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [grpOver, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [grpOver, aeval_X, map_pow, algebraMapEqAevalIdentity]

omit [Fact p.Prime] in
private theorem mvPolynomialEqGrpOver_2 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    mvPolynomialInProof_91 ℓ (grpOver p dep L h) = grpOver p dep K (mvPolynomialInProof_91 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [mvPolynomialEqMonomial_14, e L c, e K (ℓ c), map_mul, map_mul, grpOverIdentity_5, grpOverIdentity_5]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← algebraMapEqGrpOver, mul_comm, mvPolynomialIdentity_243, ← monomial_zero', mvPolynomialEqMonomial_14,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, mvPolynomialIdentity_126, hf, hg, mvPolynomialIdentity_126, map_add]

private theorem mvPolynomialMemIdealDep (ℓ : L →ₗ[K] K) {c : ℝ} {Q : idealMvPowerSeries K dep} {x : idealMvPowerSeries L dep}
    (hx : x ∈ idealDep p c (map (algebraMap K L) Q)) : mvPolynomialInProof_91 ℓ x ∈ idealDep p c Q := by
  suffices h : ∀ G : idealMvPowerSeries L dep, mvPolynomialInProof_91 ℓ (G * x) ∈ idealDep p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [mvPolynomialIdentity_45, mul_comm, mvPolynomialIdentity_243]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show mvPolynomialInProof_91 ℓ (0 : idealMvPowerSeries L dep) = 0 by ext b; simp [mvPolynomialEqCoeff_4]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, mvPolynomialIdentity_126]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem algebraicClosureCharP : FactorialConditionMonicCondition_2 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hExpLeN
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ submoduleDep_2 p _ L 1 γ := by
    rw [submoduleDep_2, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hExpLeN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨mvPolynomialInProof_91 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← mvPolynomialEqCoeff_4, e]
    rfl
  · rw [mvPolynomialEqCoeff_4, e, map_zero]
  · rw [← mvPolynomialEqGrpOver_2]
    exact mvPolynomialMemIdealDep ℓ hmem

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

theorem submoduleDistinctSupportNonempty : FactorialConditionMonicCondition_6 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submoduleDistinct hP hP0
  have hExpLeN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupport.1 (submoduleLeAdd h1) a ha
    rw [depIffSupport_2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSubmodule hγ (grpOverMemSubmoduleDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submoduleMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Arithmetic.WittCoordinateVanishing

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

theorem monicConditionInl : FactorialConditionMonicCondition_3 := by
  intro hc l
  have hpc : E.MonicCondition.PrimeInfiniteCondition_3 (E.MonicCondition.isAdicCompleteIdeal_2 + 2) (E.MonicCondition.inlInProof_6 l) l :=
    E.MonicCondition.filterInProof.mulLeMulRightMatrix _ _ _ (E.MonicCondition.filterInProof.outPrime_3 2 3 _ _ _ (E.MonicCondition.filterInProof.arithmeticBoundedDegree 2 4 E.MonicCondition.boundedDegreeMvPolynomial_6 E.MonicCondition.mvPolynomialBound
      (by norm_num [E.MonicCondition.boundedDegreeMvPolynomial_6]) (by norm_num [E.MonicCondition.boundedDegreeMvPolynomial_6, E.MonicCondition.mvPolynomialBound]) l))
  refine hc (E.MonicCondition.isAdicCompleteIdeal_2 + 2) (E.MonicCondition.inlInProof_6 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end Arithmetic.WittCoordinateVanishing

end

end
