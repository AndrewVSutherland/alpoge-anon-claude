import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.AdelicNormedSpaces.MonicEqZero
import P.CurvesOverFunctionFields.AdelicNormedSpaces.Subalgebra

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module Polynomial

namespace FstMulPairTheory

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem valueEqZero_1389
    (hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F')
    {U : Submodule k (F × F')} (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    {s : F × F'} (hs : s ∈ U) (hs1 : s.1 ≠ 0) {x : F × F'} (hx : x ∈ subalgebraInProof_132 U hs)
    (hx1 : Transcendental k x.1) {t : F × F'} (ht : t ∈ subalgebraInProof_132 U hs) (h1 : t.1 = 0) :
    t.2 = 0 := by
  have aevalEqEvalEval : ∀ r : k[X], aeval x r ∈ subalgebraInProof_132 U hs := fun r =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton k x)
  have hfst : ∀ w : F × F', w.1 = AlgHom.fst k F F' w := fun _ => rfl
  have hsnd : ∀ w : F × F', w.2 = AlgHom.snd k F F' w := fun _ => rfl
  have hx2 : Transcendental k x.2 := by
    rintro ⟨r, hr0, hr⟩
    refine hx1 ⟨r, hr0, ?_⟩
    have h := valueEqZero_592 hsep hs hs1 (aevalEqEvalEval r)
      (by rw [hsnd, ← aeval_algHom_apply]; exact hr)
    rwa [hfst, ← aeval_algHom_apply] at h
  by_contra ht2Impl
  have hnc : ∀ c : k, x.2 ≠ algebraMap k F' c := fun c h => hx2 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨d, c, hd, hc0, hsum⟩ := monicEqZero (hfin x.2 hnc) ht2Impl
  let z : F × F' := ∑ i ∈ Finset.range d, aeval x (c i) * t ^ i
  have hz : z ∈ subalgebraInProof_132 U hs :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (aevalEqEvalEval _) (Subalgebra.pow_mem _ ht _)
  have hz2 : z.2 = 0 := by
    rw [← hsum, hsnd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← aeval_algHom_apply]
    rfl
  have hz1Impl : z.1 = aeval x.1 (c 0) := by
    rw [hfst, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · rw [map_mul, map_pow, pow_zero, mul_one, ← aeval_algHom_apply]
      rfl
    · intro i _ hi
      rw [map_mul, map_pow]
      change _ * t.1 ^ i = 0
      rw [h1, zero_pow hi, mul_zero]
  have h := valueEqZero_592 hsep hs hs1 hz hz2
  rw [hz1Impl] at h
  exact hx1 ⟨c 0, hc0, h⟩

end FstMulPairTheory

open FstMulPairTheory in
theorem charZeroAlgebraRat : BirationalLiftConditionCondition := by
  intro hC hB k F F' _ _ _ _ _ _ _ X X' g U hJImpl hdim
  by_contra hNeInProof
  have hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0 := fun n p hp h2 =>
    by_contra fun h1 => hNeInProof ⟨n, p, hp, h1, h2⟩
  have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := k) (F := F)
  have hpos : 0 < finrank k U := by omega
  have hInjectiveIdentity_14 : ∀ u ∈ U, u.1 = 0 → u = 0 := fun u hu h => hJImpl.inj u hu (Or.inl h)
  have hinj2 : ∀ u ∈ U, u.2 = 0 → u = 0 := fun u hu h => hJImpl.inj u hu (Or.inr h)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    rintro rfl
    rw [finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hs1 : s.1 ≠ 0 := fun h => hs0 (hInjectiveIdentity_14 s hs h)
  have hs2Impl : s.2 ≠ 0 := fun h => hs0 (hinj2 s hs h)
  have hx : ∃ x ∈ U, Transcendental k (x * s⁻¹).1 := by
    by_contra hallImpl
    have hle : U ≤ Submodule.span k {s} := by
      intro u hu
      have halg : IsAlgebraic k (u * s⁻¹).1 := not_not.mp fun h => hallImpl ⟨u, hu, h⟩
      obtain ⟨c, hc⟩ := zEqAlgebraMap_2 halg
      have h0 : u - c • s = 0 := hInjectiveIdentity_14 _ (U.sub_mem hu (U.smul_mem c hs)) (by
        rw [Prod.fst_sub, Prod.smul_fst, Algebra.smul_def, ← hc, Prod.fst_mul, Prod.fst_inv,
          inv_mul_cancel_right₀ hs1, sub_self])
      rw [sub_eq_zero.mp h0]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self s)
    have h := Submodule.finrank_mono hle
    rw [finrank_span_singleton hs0] at h
    omega
  obtain ⟨x, hxU, hxt⟩ := hx
  have hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F' := fun y hy =>
    (hC.sumMax k F' y hy).1
  have hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0 := by
    intro n a ha
    refine ⟨fun h1 => ?_, hsep n a ha⟩
    have hx' : x * s⁻¹ ^ 1 ∈ subalgebraInProof_132 U hs :=
      powMemSubalgebra hs hs1 hs2Impl (by rwa [pow_one])
    rw [pow_one] at hx'
    have h := valueEqZero_1389 hfin hsep hs hs1 hx' hxt
      (powMemSubalgebra hs hs1 hs2Impl ha) (by rw [Prod.fst_mul, h1, zero_mul])
    rw [Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero hs2Impl))
  have hFinrankIdentity_11 : finrank k (U.map (LinearMap.fst k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.fst k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (hInjectiveIdentity_14 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.fst_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have hFinrankEqIntermediateField : finrank k (U.map (LinearMap.snd k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.snd k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (hinj2 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have hMinpolyIdentity_2 : ((2 : ℤ) • X.K + 0).asIdealEqP = 4 * (g : ℤ) - 4 := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7 k F X, hJImpl.genusImpl.1]
    ring
  have hNatDegreeEqComputeDegree : ((2 : ℤ) • X'.K + 0).asIdealEqP = 4 * (g : ℤ) - 4 := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7 k F' X', hJImpl.genusImpl.2]
    ring
  have hle1 : U.map (LinearMap.fst k F F') ≤ pImpl k ((2 : ℤ) • X.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (hJImpl.le hu)).1
  have hle2 : U.map (LinearMap.snd k F F') ≤ pImpl k ((2 : ℤ) • X'.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (hJImpl.le hu)).2
  have hgen1 := hB k F _ _ hle1 (by rw [hMinpolyIdentity_2, hFinrankIdentity_11]; omega) (by rw [hFinrankIdentity_11]; omega)
  have hgen2 := hB k F' _ _ hle2 (by rw [hNatDegreeEqComputeDegree, hFinrankEqIntermediateField]; omega) (by rw [hFinrankEqIntermediateField]; omega)
  have hG : ∀ {p : F × F'}, p ∈ subalgebraInProof_160 U → (p.1 = 0 ↔ p.2 = 0) := fun hp =>
    iffFstMulSndMul hiff hp
  have hSurjectiveEqBy_5 : Function.Surjective ((AlgHom.fst k F F').comp (subalgebraInProof_160 U).val) := by
    refine surjectiveInProof_26 _ _ ?_ hgen1 ?_
    · intro p hp hp1
      have hp2 : p.2 ≠ 0 := fun h => hp1 ((hG hp).mpr h)
      exact ⟨p⁻¹, subalgebraMembership_11 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.1 = 0
      · exact ⟨0, (subalgebraInProof_160 U).zero_mem, by simp [h]⟩
      · have h2 : u'.2 ≠ 0 := fun h2 => h (by rw [hinj2 u' hu' h2]; rfl)
        exact ⟨_, subalgebraMembership_12 hu hu' h h2, rfl⟩
  have hSurjectiveEqBy_6 : Function.Surjective ((AlgHom.snd k F F').comp (subalgebraInProof_160 U).val) := by
    refine surjectiveInProof_26 _ _ ?_ hgen2 ?_
    · intro p hp hp2
      have hp1 : p.1 ≠ 0 := fun h => hp2 ((hG hp).mp h)
      exact ⟨p⁻¹, subalgebraMembership_11 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.2 = 0
      · exact ⟨0, (subalgebraInProof_160 U).zero_mem, by simp [h]⟩
      · have h1 : u'.1 ≠ 0 := fun h1 => h (by rw [hInjectiveIdentity_14 u' hu' h1]; rfl)
        exact ⟨_, subalgebraMembership_12 hu hu' h1 h, rfl⟩
  have hInjectiveEqBy_10 : Function.Injective ((AlgHom.fst k F F').comp (subalgebraInProof_160 U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').1 = 0 at hp
    exact Subtype.ext (Prod.ext hp ((hG p.2).mp hp))
  have elimPairIdentity : Function.Injective ((AlgHom.snd k F F').comp (subalgebraInProof_160 U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').2 = 0 at hp
    exact Subtype.ext (Prod.ext ((hG p.2).mpr hp) hp)
  exact hJImpl.matrixInProof_15.false
    ((AlgEquiv.ofBijective _ ⟨hInjectiveEqBy_10, hSurjectiveEqBy_5⟩).symm.trans (AlgEquiv.ofBijective _ ⟨elimPairIdentity, hSurjectiveEqBy_6⟩))

end Arithmetic.FunctionFieldCurves.Pair
