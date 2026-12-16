import P.CurvesOverFunctionFields.AdelicNormedSpaces.PowIdentity

namespace Arithmetic.FunctionFieldCurves.Pair

open Module NormExpIMulOfRealSubOneLeMonoFunTheory

theorem subInProof_40 : LiftCondition := by
  intro hL hS k F F' _ _ _ _ _ _ _ X X' g U hJImpl hdim E E' hE hEImpl
  classical
  have hM := hL.unfoldVAdd
  have hA := hL.addValuationWithTop
  have hC := hL.ratFunc
  have hV := hL.ratFunc_2
  obtain ⟨n, p, hp, hp1, hp2⟩ := hS k F F' X X' g U hJImpl hdim
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  have := hL.ratFunc_8 k F
  have := hL.ratFunc_8 k F'
  have hfin : ((E.support : Set (PlaceImpl k F)) ∪ {P | P.valuationIdentity p.1 ≠ 0}).Finite :=
    (Finset.finite_toSet _).union (hL.ratFunc_4 k F p.1 hp1)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, not_or, not_not] at hx
  obtain ⟨hEx, hpx⟩ := hx
  have hDimIdentity_3 : ∀ u ∈ U, x.oneLeFinrank 0 u.1 := fun u hu => by
    simpa [hEx] using (hL.placeCondition k F E u.1).mp (hE (Submodule.mem_map_of_mem hu)) x
  let μ : U →ₗ[k] k :=
    { toFun := fun u => x.val (u : F × F').1
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Prod.fst_add]
        exact x.addNePadicValRat hM hA hC hV (hDimIdentity_3 u u.2) (hDimIdentity_3 v v.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
        exact algebraMapIdentity_12 hL x (hDimIdentity_3 u u.2) c }
  have hpvImpl : x.val p.1 ≠ 0 := valueNeZero_324 hL x hp1 hpx
  have key : ∀ (y : PlaceImpl k F') (w : F') (a b : k), (∀ u ∈ U, y.oneLeFinrank 0 (u.2 * w)) →
      (∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) → b = 0 := by
    intro y w a b hw hab
    have h := (powIdentity_393 hL U x y w a b (fun u hu => ⟨hDimIdentity_3 u hu, hw u hu⟩) hab n p hp).2.2
    rw [hp2, zero_mul, valueEqZero_2 hL, mul_zero] at h
    exact pow_eq_zero_iff'.mp ((mul_eq_zero.mp h.symm).resolve_right hpvImpl) |>.1
  have hAevalDistinct_8 : ∃ u0 : U, μ u0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have y0Impl : PlaceImpl k F' := Classical.arbitrary _
    have h := key y0Impl 0 0 1 (fun u _ => by rw [mul_zero]; exact y0Impl.inlInProof_5 0)
      (fun u hu => by rw [zero_mul, one_mul]; exact (hno ⟨u, hu⟩).symm)
    exact one_ne_zero h
  obtain ⟨u0, hu0⟩ := hAevalDistinct_8
  have hsurj : Function.Surjective μ := fun c =>
    ⟨(c / μ u0) • u0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu0]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  have hFinrankIdentity_59 : finrank k ((LinearMap.ker μ).map U.subtype) = finrank k (LinearMap.ker μ) :=
    ((LinearMap.ker μ).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm
  have hmem : ∀ v ∈ (LinearMap.ker μ).map U.subtype, v ∈ U ∧ x.val v.1 = 0 := by
    intro v hvImpl
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hvImpl
    exact ⟨u.2, LinearMap.mem_ker.mp hu⟩
  have hmemImpl : ∀ v (hvImpl : v ∈ U), μ ⟨v, hvImpl⟩ = 0 → v ∈ (LinearMap.ker μ).map U.subtype :=
    fun v hvImpl h0 => Submodule.mem_map.mpr ⟨⟨v, hvImpl⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  have hd : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single x (1 : ℤ) : EqnLocallyOpensToBaseData k F) = 1 := by
    unfold EqnLocallyOpensToBaseData.asIdealEqP
    exact Finsupp.sum_single_index rfl
  refine ⟨(LinearMap.ker μ).map U.subtype, Submodule.map_subtype_le _ _, E - Finsupp.single x 1,
    by omega, by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hd]; ring, ?_, ?_⟩
  · intro f hf
    obtain ⟨v, hvImpl, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨hvU, hv0Impl⟩ := hmem v hvImpl
    rw [hL.placeCondition k F]
    intro P
    by_cases hP : P = x
    · rw [hP]
      simpa [hEx] using algebraMapInProof_63 hL x (hDimIdentity_3 v hvU) hv0Impl
    · have h1 := (hL.placeCondition k F E v.1).mp (hE (Submodule.mem_map_of_mem hvU)) P
      simpa [Finsupp.single_apply, hP, Ne.symm hP] using h1
  · refine ⟨le_trans (Submodule.map_mono (Submodule.map_subtype_le _ _)) hEImpl.1, fun y => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨v0, hv0Impl, hPowerBasis, hHE_2⟩ := hEImpl.2 y
    obtain ⟨finsuppStrictBound, hSubmoduleMemMap, rfl⟩ := Submodule.mem_map.mp hv0Impl
    simp only [LinearMap.snd_apply] at hPowerBasis hHE_2
    have hparImpl := y.aevalIffNeZero hL.ratFunc_3
    set z : F' := y.aevalIff_4 ^ (E' y) with hz
    have hzneImpl : z ≠ 0 := zpow_ne_zero _ hparImpl
    have hVAddEqCard : y.valuationIdentity z = E' y := by
      rw [hz, y.valuationIdentityIdentity hM hparImpl, y.evalIdentity_6 hL.ratFunc_3, mul_one]
    have hDimIdentity_5 : ∀ u ∈ U, y.oneLeFinrank 0 (u.2 * z) := fun u hu => by
      have h1 := (hL.placeCondition k F' E' u.2).mp (hEImpl.1 (Submodule.mem_map_of_mem hu)) y
      simpa using y.algebraMapInProof_3 hM h1 (Or.inr hVAddEqCard.ge)
    let lam : U →ₗ[k] k :=
      { toFun := fun u => y.val ((u : F × F').2 * z)
        map_add' := fun u v => by
          simp only [Submodule.coe_add, Prod.snd_add, add_mul]
          exact y.addNePadicValRat hM hA hC hV (hDimIdentity_5 u u.2) (hDimIdentity_5 v v.2)
        map_smul' := fun c u => by
          simp only [Submodule.coe_smul, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply,
            smul_eq_mul]
          exact algebraMapIdentity_12 hL y (hDimIdentity_5 u u.2) c }
    have hLamLeOne : ∀ u : U, (u : F × F') ∈ (LinearMap.ker μ).map U.subtype → lam u = 0 := by
      intro u hu
      change y.val ((u : F × F').2 * z) = 0
      by_cases h0 : (u : F × F').2 = 0
      · rw [h0, zero_mul, valueEqZero_2 hL]
      · apply valueEqZero_684 hL
        have hNeInProof := hno _ (Submodule.mem_map_of_mem hu) h0
        have hgeImpl := (hL.placeCondition k F' E' (u : F × F').2).mp
          (hEImpl.1 (Submodule.mem_map_of_mem u.2)) y
        rw [y.valuationIdentityIff h0] at hgeImpl
        simp only [LinearMap.snd_apply] at hNeInProof
        refine Or.inr ?_
        rw [hM k F' y _ _ h0 hzneImpl, hVAddEqCard]
        omega
    have hLamNonneg_2 : y.val (finsuppStrictBound.2 * z) ≠ 0 := by
      apply valueNeZero_324 hL y (mul_ne_zero hPowerBasis hzneImpl)
      rw [hM k F' y _ _ hPowerBasis hzneImpl, hVAddEqCard, hHE_2]
      ring
    have hab : ∀ u ∈ U, μ u0 * y.val (u.2 * z) = lam u0 * x.val u.1 := by
      intro u hu
      have h1 : μ (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      have h2 := hLamLeOne _ (hmemImpl _ (Submodule.coe_mem (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0)) h1)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h2
      have e1 : lam ⟨u, hu⟩ = y.val (u.2 * z) := rfl
      have e2 : μ ⟨u, hu⟩ = x.val u.1 := rfl
      rw [e1, e2] at h2
      rw [h2, mul_comm]
    have hb := key y z (μ u0) (lam u0) hDimIdentity_5 hab
    have h3 := hab finsuppStrictBound hSubmoduleMemMap
    rw [hb, zero_mul] at h3
    exact hLamNonneg_2 ((mul_eq_zero.mp h3).resolve_left hu0)

end Arithmetic.FunctionFieldCurves.Pair
