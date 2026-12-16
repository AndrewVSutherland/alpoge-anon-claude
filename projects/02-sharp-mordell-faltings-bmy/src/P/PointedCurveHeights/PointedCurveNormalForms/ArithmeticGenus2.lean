import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.GoingUp

open IsLocalRing Polynomial

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

section Criterion

variable {A : Type} [CommRing A] [IsLocalRing A] {t : A}

private lemma isUnitEqX
    (ht : maximalIdeal A = Ideal.span {t}) [IsHausdorff (maximalIdeal A) A]
    {x : A} (hx : x ≠ 0) : ∃ (n : ℕ) (u : A), IsUnit u ∧ u * t ^ n = x := by
  have hpowImpl : ∀ k, maximalIdeal A ^ k = Ideal.span {t ^ k} := fun k => by
    rw [ht, Ideal.span_singleton_pow]
  have hex : ∃ k, x ∉ maximalIdeal A ^ k := by
    by_contra h
    apply hx
    refine IsHausdorff.haus ‹_› x fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact not_not.mp fun hk => h ⟨k, hk⟩
  classical
  have hk0Impl : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0Impl
  have hxn : x ∈ maximalIdeal A ^ n := not_not.mp (Nat.find_min hex (show n < Nat.find hex by omega))
  rw [hpowImpl, Ideal.mem_span_singleton'] at hxn
  obtain ⟨u, hu⟩ := hxn
  refine ⟨n, u, ?_, hu⟩
  rw [← notMem_maximalIdeal]
  intro hum
  rw [ht, Ideal.mem_span_singleton'] at hum
  obtain ⟨c, rfl⟩ := hum
  apply Nat.find_spec hex
  rw [hn, hpowImpl, Ideal.mem_span_singleton']
  exact ⟨c, by rw [← hu, pow_succ]; ring⟩

private lemma isDomainInProof_7
    (ht : maximalIdeal A = Ideal.span {t}) (mulIdentity_19 : ∀ k : ℕ, t ^ k ≠ 0)
    [IsHausdorff (maximalIdeal A) A] : IsDomain A := by
  have : NoZeroDivisors A := ⟨fun {a b} hab => by
    by_contra h
    rw [not_or] at h
    obtain ⟨m, u, hu, rfl⟩ := isUnitEqX ht h.1
    obtain ⟨n, w, hw, rfl⟩ := isUnitEqX ht h.2
    have : (u * w) * t ^ (m + n) = 0 := by rw [← hab, pow_add]; ring
    exact mulIdentity_19 _ (((hu.mul hw).mul_right_eq_zero).mp this)⟩
  exact NoZeroDivisors.to_isDomain A

private lemma isDiscreteValuationRingInProof_6 [IsDomain A]
    (ht : maximalIdeal A = Ideal.span {t}) (mulIdentity_19 : ∀ k : ℕ, t ^ k ≠ 0)
    [IsHausdorff (maximalIdeal A) A] : IsDiscreteValuationRing A := by
  have htm : t ∈ maximalIdeal A := by rw [ht]; exact Ideal.mem_span_singleton_self t
  have hirr : Irreducible t := by
    rw [irreducible_iff]
    refine ⟨(mem_maximalIdeal t).mp htm, fun a b hab => ?_⟩
    by_contra h
    rw [not_or] at h
    have ha : a ∈ maximalIdeal A := (mem_maximalIdeal a).mpr h.1
    have hb : b ∈ maximalIdeal A := (mem_maximalIdeal b).mpr h.2
    rw [ht, Ideal.mem_span_singleton'] at ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    have hu : IsUnit (1 - t * (a' * b')) := isUnit_one_sub_self_of_mem_nonunits _
      ((mem_maximalIdeal _).mp (Ideal.mul_mem_right _ _ htm))
    have h0 : t * (1 - t * (a' * b')) = 0 := by
      calc t * (1 - t * (a' * b')) = t - a' * t * (b' * t) := by ring
        _ = 0 := by rw [← hab, sub_self]
    exact mulIdentity_19 1 (by rw [pow_one]; exact (hu.mul_left_eq_zero).mp h0)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨t, hirr, fun {x} hx => ?_⟩
  obtain ⟨n, u, hu, rfl⟩ := isUnitEqX ht hx
  exact ⟨n, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

end Criterion

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma injectiveEqMaximalIdeal :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
        (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ) := by
  let C := AdicCompletion (maximalIdeal O) O
  let ρ : O →+* C := algebraMap O C
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hIsLocalRingEqMaximalIdealEq : maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hinj : Function.Injective ρ := AdicCompletion.of_injective (maximalIdeal O) O
  have hmapImpl : (maximalIdeal O).map ρ = maximalIdeal C := AdicCompletion.maximalIdeal_eq_map.symm
  have ht : maximalIdeal C = Ideal.span {ρ ϖ} :=
    hmapImpl.symm.trans ((congrArg (Ideal.map ρ) hIsLocalRingEqMaximalIdealEq).trans (by rw [Ideal.map_span, Set.image_singleton]))
  have mulIdentity_19 : ∀ k : ℕ, ρ ϖ ^ k ≠ 0 := fun k h => by
    rw [← map_pow, map_eq_zero_iff ρ hinj] at h
    exact pow_ne_zero k hϖ.ne_zero h
  have : IsHausdorff (maximalIdeal C) C := inferInstance
  have hdom : IsDomain C := isDomainInProof_7 ht mulIdentity_19
  refine ⟨C, inferInstance, hdom, isDiscreteValuationRingInProof_6 ht mulIdentity_19,
    inferInstance, ρ, hinj, hmapImpl, ?_⟩
  rw [← ResidueField.map_comp_residue]
  exact (AdicCompletion.residueField_map_bijective O).2.comp residue_surjective

private lemma injectiveLeMaximalIdeal (M : ℕ) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (ρ : O →+* O'), Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hIsLocalRingEqMaximalIdealEq : maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set f : O[X] := X ^ (M + 1) - C ϖ with hf
  have hmonic : f.Monic := monic_X_pow_sub_C ϖ (Nat.succ_ne_zero M)
  have hdegImpl : 0 < f.degree := by
    rw [hf, degree_X_pow_sub_C (Nat.succ_pos M)]
    exact_mod_cast Nat.succ_pos M
  let A := AdjoinRoot f
  let ρ : O →+* A := AdjoinRoot.of f
  let r : A := AdjoinRoot.root f
  have hinj : Function.Injective ρ := AdjoinRoot.of.injective_of_monic_of_degree_pos hmonic hdegImpl
  have hr : r ^ (M + 1) = ρ ϖ := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [hf, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    exact h
  have : Nontrivial A := hinj.nontrivial
  have : Algebra.IsIntegral O A := AdjoinRoot.isIntegral_of_monic hmonic
  have hsplit : ∀ a : A, ∃ (c : O) (b : A), a = ρ c + r * b := fun a => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
    refine ⟨p.coeff 0, AdjoinRoot.mk f q, ?_⟩
    show AdjoinRoot.mk f p = AdjoinRoot.of f (p.coeff 0) + AdjoinRoot.root f * AdjoinRoot.mk f q
    rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_mul, ← map_add, ← hq, add_sub_cancel]
  have hmax : ∀ I : Ideal A, I.IsMaximal → I = Ideal.span {r} := fun I hI => by
    have hc : (I.comap ρ).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal ρ (fun x => Algebra.IsIntegral.isIntegral x) I
    have hcmImpl : I.comap ρ = maximalIdeal O := eq_maximalIdeal hc
    have hByIdentity_150 : ρ ϖ ∈ I := by
      rw [← Ideal.mem_comap, hcmImpl, hIsLocalRingEqMaximalIdealEq]
      exact Ideal.mem_span_singleton_self ϖ
    have hCircleMapIdentity_2 : r ∈ I := hI.isPrime.mem_of_pow_mem (M + 1) (hr ▸ hByIdentity_150)
    ext a
    constructor
    · intro ha
      obtain ⟨c, b, rfl⟩ := hsplit a
      have hCIdentity_3 : ρ c ∈ I := by
        have := I.sub_mem ha (I.mul_mem_left b hCircleMapIdentity_2)
        rwa [mul_comm, add_sub_cancel_right] at this
      rw [← Ideal.mem_comap, hcmImpl, hIsLocalRingEqMaximalIdealEq, Ideal.mem_span_singleton'] at hCIdentity_3
      obtain ⟨d, rfl⟩ := hCIdentity_3
      rw [Ideal.mem_span_singleton']
      exact ⟨ρ d * r ^ M + b, by rw [map_mul, ← hr, pow_succ]; ring⟩
    · intro ha
      rw [Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      exact I.mul_mem_left b hCircleMapIdentity_2
  obtain ⟨I₀, hI₀⟩ := Ideal.exists_maximal A
  have : IsLocalRing A :=
    IsLocalRing.of_unique_max_ideal ⟨I₀, hI₀, fun I hI => (hmax I hI).trans (hmax I₀ hI₀).symm⟩
  have ht : maximalIdeal A = Ideal.span {r} := hmax _ (maximalIdeal.isMaximal A)
  have mulIdentity_19 : ∀ k : ℕ, r ^ k ≠ 0 := fun k h => by
    have h' : ρ (ϖ ^ k) = 0 := by
      rw [map_pow, ← hr, ← pow_mul, mul_comm, pow_mul, h, zero_pow (Nat.succ_ne_zero M)]
    rw [map_eq_zero_iff ρ hinj] at h'
    exact pow_ne_zero k hϖ.ne_zero h'
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (O[X] ⧸ Ideal.span {f}))
  have : IsHausdorff (maximalIdeal A) A := inferInstance
  have hdom : IsDomain A := isDomainInProof_7 ht mulIdentity_19
  refine ⟨A, inferInstance, hdom, isDiscreteValuationRingInProof_6 ht mulIdentity_19, ρ, hinj, ?_⟩
  rw [hIsLocalRingEqMaximalIdealEq, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff, ← hr]
  exact Ideal.pow_mem_pow (by rw [ht]; exact Ideal.mem_span_singleton_self r) (M + 1)

theorem arithmeticGenus_6 : IsDomainIsDiscreteValuationRing_5 := by
  intro O _ _ _
  exact ⟨injectiveEqMaximalIdeal O, injectiveLeMaximalIdeal O⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
