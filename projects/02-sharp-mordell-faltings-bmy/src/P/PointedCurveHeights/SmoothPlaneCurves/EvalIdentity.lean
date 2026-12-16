import Mathlib

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves.HeightLeCardOfMemMinimalPrimesSpanTheory

variable {L : Type} [Field L]

theorem mvPolynomialIdentity_5 {G : MvPolynomial (Fin 3) L} {a : ℕ} (hG : G.IsHomogeneous a)
    (t : L) (x : Fin 3 → L) : eval (t • x) G = t ^ a * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hd]
  ring

theorem ringKrullDimIdentity_2 : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private noncomputable def mvPolynomialInProof_700 : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 0 then 0 else X i

private noncomputable def mvPolynomialInProof_952 : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then X i else 0

theorem vanishingIdealIdeal :
    3 ≤ (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)).height := by
  have hcomp : (mvPolynomialInProof_952 (L := L)).comp mvPolynomialInProof_700 = mvPolynomialInProof_952 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [mvPolynomialInProof_700, mvPolynomialInProof_952]
  have logHeightLeFinrank : (aeval (0 : Fin 3 → L)).comp (mvPolynomialInProof_952 (L := L)) = aeval 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [mvPolynomialInProof_952]
  set colIdentityMemValuationSubring : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (mvPolynomialInProof_700 (L := L))
  set BinaryPolynomialImpl : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (mvPolynomialInProof_952 (L := L))
  have h01Impl : (⊥ : Ideal (MvPolynomial (Fin 3) L)) < colIdentityMemValuationSubring := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨bot_le, X 0, ?_, ?_⟩
    · simp [colIdentityMemValuationSubring, mvPolynomialInProof_700]
    · simp [X_ne_zero]
  have h12 : colIdentityMemValuationSubring < BinaryPolynomialImpl := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 1, ?_, ?_⟩
    · have hp' : mvPolynomialInProof_700 p = 0 := hp
      show mvPolynomialInProof_952 p = 0
      rw [← AlgHom.congr_fun hcomp p, AlgHom.comp_apply, hp', map_zero]
    · simp [BinaryPolynomialImpl, mvPolynomialInProof_952]
    · simp [colIdentityMemValuationSubring, mvPolynomialInProof_700, X_ne_zero]
  have h23 : BinaryPolynomialImpl < vanishingIdeal L ({0} : Set (Fin 3 → L)) := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 2, ?_, ?_⟩
    · have hp' : mvPolynomialInProof_952 p = 0 := hp
      rw [mem_vanishingIdeal_singleton_iff, ← AlgHom.congr_fun logHeightLeFinrank p, AlgHom.comp_apply, hp',
        map_zero]
    · simp
    · simp [BinaryPolynomialImpl, mvPolynomialInProof_952, X_ne_zero]
  have : colIdentityMemValuationSubring.IsPrime := RingHom.ker_isPrime _
  have : BinaryPolynomialImpl.IsPrime := RingHom.ker_isPrime _
  have a1 := Ideal.height_add_one_le_of_lt_of_isPrime h01Impl
  have a2 := Ideal.height_add_one_le_of_lt_of_isPrime h12
  have a3 := Ideal.height_add_one_le_of_lt_of_isPrime h23
  rw [Ideal.height_bot, zero_add] at a1
  calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ colIdentityMemValuationSubring.height + 1 + 1 := by gcongr
    _ ≤ BinaryPolynomialImpl.height + 1 := by gcongr
    _ ≤ _ := a3

theorem evalIdentity_209 [IsAlgClosed L] {a b : ℕ} {G H : MvPolynomial (Fin 3) L} (ha : 0 < a)
    (hb : 0 < b) (hG : G.IsHomogeneous a) (hH : H.IsHomogeneous b) :
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0 := by
  classical
  by_contra hcon
  simp only [ne_eq, not_exists, not_and] at hcon
  set m0 : Ideal (MvPolynomial (Fin 3) L) := vanishingIdeal L ({0} : Set (Fin 3 → L)) with hm0
  set I : Ideal (MvPolynomial (Fin 3) L) :=
    Ideal.span ((({G, H} : Finset (MvPolynomial (Fin 3) L))) : Set (MvPolynomial (Fin 3) L))
    with hI
  have hG0Impl : eval 0 G = 0 := by
    simpa [zero_pow ha.ne'] using mvPolynomialIdentity_5 hG 0 0
  have hH0 : eval 0 H = 0 := by
    simpa [zero_pow hb.ne'] using mvPolynomialIdentity_5 hH 0 0
  have hIm : I ≤ m0 := by
    rw [hI, Ideal.span_le]
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> rw [hm0, SetLike.mem_coe, mem_vanishingIdeal_singleton_iff] <;>
      assumption
  have hradImpl : m0 ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    apply vanishingIdeal_anti_mono
    intro x hx
    rw [hI, zeroLocus_span] at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq_or_imp, forall_eq] at hx
    by_contra hx0
    exact hcon x hx0 hx.1 hx.2
  have hminImpl : m0 ∈ I.minimalPrimes :=
    ⟨⟨inferInstance, hIm⟩, fun q hq _ => le_trans hradImpl (hq.1.radical_le_iff.mpr hq.2)⟩
  have h2 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hminImpl
  have h3 := vanishingIdealIdeal (L := L)
  have hc : (({G, H} : Finset (MvPolynomial (Fin 3) L)).card : ℕ∞) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have := h3.trans (h2.trans hc)
  norm_num at this

end Arithmetic.MilnorWood.PlaneCurves.HeightLeCardOfMemMinimalPrimesSpanTheory
