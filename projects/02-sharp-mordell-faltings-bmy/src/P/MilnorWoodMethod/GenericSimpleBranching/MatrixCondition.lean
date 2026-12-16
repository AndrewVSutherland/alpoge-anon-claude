import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (MvPolynomialPolynomialConstBallData CoeffCondition_2)
open PointedCurveAlgebra (CoeffConditionCondition shift)

private theorem valueIdentity_3 (p : ℕ → ℂ) (c : ℂ) (y : ℂ⸨X⸩) : valueImpl p (c • y) = c * valueImpl p y := by
  simp only [valueImpl, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_finsum]

private theorem natDegreeEqK {k d : ℕ} (hk : 0 < k) (v : ComputableIrreducibleCondition k d) (T : ℂ) : (v.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : CardZModCondition k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.2)
  have hF : v.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : CardZModCondition k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    simp only [ComputableIrreducibleCondition.F]
    ring
  rw [hF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem evalIffEqScaleRoots {k d : ℕ} (κ : ℂ) (v : ComputableIrreducibleCondition k d) (T : ℂ) (hk : 0 < k) :
    (v.evalIff κ).F (κ ^ k * T) = (v.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, natDegreeEqK hk]
  simp only [ComputableIrreducibleCondition.F, ComputableIrreducibleCondition.evalIff, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', heImpl⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have hexpImpl : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, hexpImpl]
    ring
  · simp

private theorem scaleRootsIffSeparable {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem evalIffIffUniv {k d : ℕ} {κ : ℂ} (hκ : κ ≠ 0) (hk : 0 < k) (v : ComputableIrreducibleCondition k d) (z : ℂ × ℂ) :
    (κ ^ k * z.1, κ ^ (k + 1) * z.2) ∈ (v.evalIff κ).aevalEqAlgebraMap univ ↔ z ∈ v.aevalEqAlgebraMap univ := by
  have hk₂ := pow_ne_zero (k + 1) hκ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [mem_univ, true_and]
  rw [evalIffEqScaleRoots κ v _ hk, scaleRootsIffSeparable hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]

private theorem smulDefSubalgebraEq {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have h : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, HahnSeries.C_mul_eq_smul]

private def subalgebraMapSubalgebra {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.subsemiringDep C' μ Φ) :
    C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

private theorem arithmeticGeneratorsConditionEq_3 {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.subsemiringDep C' μ Φ)
    (y : C.ring) : (subalgebraMapSubalgebra h y : ℂ⸨X⸩) = Φ y := rfl

theorem matrixCondition_19 : LamCondition_3 := by
  intro e k d n κ u hk
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have hscImpl := e.toAlgebraSubtype k d κ u.1 hκ hk
  have hInjectiveEqMapInjective : Function.Injective fun x : ℂ => (κ : ℂ) ^ k * x := mul_right_injective₀ (pow_ne_zero k hκ)
  have hInjectiveIdentity_18 : Function.Injective fun x : ℂ => (κ : ℂ) ^ (k + 1) * x :=
    mul_right_injective₀ (pow_ne_zero (k + 1) hκ)
  have evalEqNatDegree : (u.evalIff κ).2 = Prod.map (fun x : ℂ => (κ : ℂ) ^ k * x) (fun x : ℂ => (κ : ℂ) ^ (k + 1) * x) ∘ u.2 :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.1.evalIff κ).SubMatrixLowRelEqCases ∧ _ ↔ u.1.SubMatrixLowRelEqCases ∧ _
    rw [hscImpl.2.1, evalEqNatDegree, (Function.Injective.prodMap hInjectiveEqMapInjective hInjectiveIdentity_18).of_comp_iff]
  · change (u.1.evalIff κ).ValuationCondition ∧ _ ↔ u.1.ValuationCondition ∧ _
    exact and_congr (and_congr hscImpl.2.1 hscImpl.1)
      (and_congr (forall_congr' fun i => evalIffIffUniv hκ hk u.1 (u.2 i)) (hInjectiveEqMapInjective.of_comp_iff fun i => (u.2 i).1))
  · intro g M M' Φ a a' b b' hg hM hM' hiso
    have hg' : 2 * g ≤ k + 1 := hg.trans k.le_succ
    have hLeadingIdentity := e.leadingInProof g ℂ M.toMvPolynomialPolynomialConstBallData hM.1
    have hHMIdentity := e.leadingInProof g ℂ M'.toMvPolynomialPolynomialConstBallData hM'.1
    have hpts := fun i => ((e.points ℂ g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 M'.toMvPolynomialPolynomialConstBallData _ Φ hM'.1 hiso.1
    have huniq : ∀ i p', IsPointInProof M'.toMvPolynomialPolynomialConstBallData p' → (∀ j, M.val i j = valueImpl p' (Φ (M.f j))) → p' = M'.val i :=
      fun i p' hp' h => (hpts i).1.unique ⟨hp', h⟩ ⟨hM'.2 i, hiso.2 i⟩
    have hvalImpl : ∀ i, ∀ y ∈ M.ring, valueImpl (M.val i) y = valueImpl (M'.val i) (Φ y) :=
      fun i => (hpts i).2 _ (hM'.2 i) (hiso.2 i)
    have E := (subalgebraMapSubalgebra hiso.1).toRingEquiv
    refine ⟨⟨fun h => ⟨?_, fun i j hij => h.2 (funext fun l => by rw [hiso.2 i l, hiso.2 j l, hij])⟩,
      fun h => ⟨?_, fun i j hij => h.2 (huniq i (M'.val j) (hM'.2 j) fun l => by rw [hij]; exact hiso.2 j l).symm⟩⟩,
      fun hAlgebraMapIdentity_23 ofCompIff hu => ⟨fun φ f hφ hf => ?_, fun i => ?_⟩⟩
    · have := h.1
      exact .of_equiv E
    · have := h.1
      exact .of_equiv E.symm
    · have measurableInProof_43 : CoeffCondition_2 k φ.1 := ((hLeadingIdentity.2.2.2.1 k hg φ.1).2 ⟨a, hφ⟩).2
      have hfm : CoeffCondition_2 (k + 1) f.1 := ((hLeadingIdentity.2.2.2.1 (k + 1) hg' f.1).2 ⟨a', hf⟩).2
      have hb := ((hHMIdentity.2.2.2.1 k hg _).2 ⟨b, rfl⟩).1
      have hb' := ((hHMIdentity.2.2.2.1 (k + 1) hg' _).2 ⟨b', rfl⟩).1
      refine hscImpl.2.2 _ _ (subalgebraMapSubalgebra hiso.1) φ f ⟨_, hb⟩ ⟨_, hb'⟩ measurableInProof_43 hfm (Subtype.ext ?_) (Subtype.ext ?_)
        (hu.1 _ _ rfl rfl)
      · rw [arithmeticGeneratorsConditionEq_3, hφ, hAlgebraMapIdentity_23, smulDefSubalgebraEq]
      · rw [arithmeticGeneratorsConditionEq_3, hf, ofCompIff, smulDefSubalgebraEq]
    · have ha := ((hLeadingIdentity.2.2.2.1 k hg _).2 ⟨a, rfl⟩).1
      have ha' := ((hLeadingIdentity.2.2.2.1 (k + 1) hg' _).2 ⟨a', rfl⟩).1
      change ((κ : ℂ) ^ k * (u.2 i).1, (κ : ℂ) ^ (k + 1) * (u.2 i).2) = _
      rw [hvalImpl i _ ha, hvalImpl i _ ha', hAlgebraMapIdentity_23, ofCompIff, valueIdentity_3, valueIdentity_3, hu.2 i]

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
