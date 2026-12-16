import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.IccSelfExistsForallNotMemOfForallTheory

open Module
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

def submoduleInProof_662 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (n : ℤ) : Submodule k F where
  carrier := {f | P.oneLeFinrank n f}
  add_mem' ha hb := hL.addValuationWithTop k F P n _ _ ha hb
  zero_mem' := P.inlInProof_5 n
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    simpa using P.algebraMapInProof_3 hL.unfoldVAdd (P.algebraMapInProof_4 hL.ratFunc c) hf

theorem submoduleIff_69 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (n : ℤ) (f : F) :
    f ∈ submoduleInProof_662 hL P n ↔ P.oneLeFinrank n f := Iff.rfl

theorem addNeValuationIdentity (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {n : ℤ} {a b : F} (ha0 : a ≠ 0)
    (ha : P.valuationIdentity a = n) (hb : P.oneLeFinrank (n + 1) b) : a + b ≠ 0 ∧ P.valuationIdentity (a + b) = n := by
  have hsum : P.oneLeFinrank n (a + b) :=
    hL.addValuationWithTop k F P n _ _ (Or.inr ha.ge) (P.leTransInProof (by omega) hb)
  have hNeInProof : a + b ≠ 0 := by
    intro h
    have hab : a = -b := eq_neg_of_add_eq_zero_left h
    rcases P.unfoldMapNeg hL.unfoldVAdd hb with h1 | h1
    · exact ha0 (hab.trans h1)
    · rw [← hab] at h1
      omega
  refine ⟨hNeInProof, ?_⟩
  rcases hsum with h | h
  · exact absurd h hNeInProof
  by_contra hlt
  have h2 : P.oneLeFinrank (n + 1) (a + b) := Or.inr (by omega)
  have h3 : P.oneLeFinrank (n + 1) a := by simpa using P.subEqAddNeg hL.unfoldVAdd hL.addValuationWithTop h2 hb
  rcases h3 with h3 | h3
  · exact ha0 h3
  · omega

theorem algebraMapIdentity_602 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (a : k) (i : ℤ) :
    P.aevalEqZero_4 z i (algebraMap k F a) = if i = 0 then a else 0 := by
  have hmem : i ∈ Finset.Ico (min i 0) (max i 0 + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine (hL.ratFunc_21 k F P z (algebraMap k F a) 0 (min i 0) (max i 0 + 1)
    (fun j => if j = 0 then a else 0) hz (P.inlInProof_5 0) (by omega) ?_).2 i hmem
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0

theorem valuationIdentityEqOne_6 (hL : CardInjectiveSupportMonomialPrimes) (Φ : Frame k F) (P : PlaceImpl k F) {g : F} (hg : g ≠ 0)
    (hD : Φ.D g = 1) (h1 : 1 ≤ P.valuationIdentity g) (hK : Φ.K P = 0) : P.valuationIdentity g = 1 := by
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (k := k) (F := F)
  have hz := P.evalIdentity_6 hL.ratFunc_3
  obtain ⟨hDz, hValuationIdentity_8⟩ := Φ.valuationIdentityDistinct hL.ratFunc hL.frameCondition hL.derivationCondition hL.ratFunc_9 P hz
  have hAevalMembershipLeOne : P.valuationIdentity (Φ.D P.aevalIff_4) = 0 := by omega
  have hE := (hL.ratFunc_11 k F P P.aevalIff_4 (Φ.D.restrictScalars ℤ) 0 hz
    (by intro c; simp)).2 g (P.valuationIdentity g - 1)
  simp only [Derivation.coe_restrictScalars, hD, hAevalMembershipLeOne, Derivation.zero_apply, zero_add] at hE
  have hIccEqIco : P.valuationIdentity g - 1 + 1 - P.valuationIdentity g = 0 := by ring
  rw [hIccEqIco, Finset.Icc_self, Finset.sum_singleton, ← map_one (algebraMap k F),
    algebraMapIdentity_602 hL P hz] at hE
  have hm : P.valuationIdentity g - 1 - 0 + 1 = P.valuationIdentity g := by ring
  rw [hm] at hE
  by_contra hNeInProof
  have hne' : P.valuationIdentity g - 1 ≠ 0 := by omega
  simp only [hne', ↓reduceIte] at hE
  have hc1 := (hL.ratFunc_17 k F P P.aevalIff_4 (Φ.D P.aevalIff_4) hz hDz).2
  rw [hAevalMembershipLeOne] at hc1
  have hc2Impl := (hL.ratFunc_17 k F P P.aevalIff_4 g hz hg).2
  have hc3 : ((P.valuationIdentity g : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc1 hc3) hc2Impl hE.symm

theorem ncardEqAlgebraMap (hL : CardInjectiveSupportMonomialPrimes) {U : Submodule k F} {E : EqnLocallyOpensToBaseData k F} (hU : LeadInlCarrier U E)
    (S : Finset (PlaceImpl k F)) (V : Submodule k F) (hV : ¬ U ≤ V) :
    ∃ u ∈ U, u ∉ V ∧ ∀ P ∈ S, P.valuationIdentity u = -E P := by
  have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := k) (F := F)
  let p : Option S → Submodule k U := fun o => match o with
    | none => V.comap U.subtype
    | some P => (submoduleInProof_662 hL P.1 (-E P.1 + 1)).comap U.subtype
  have hp : ∀ o, p o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro h
      apply hV
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ p none := h ▸ Submodule.mem_top
      simpa [p] using hmem
    | some P =>
      intro h
      obtain ⟨u, hu, hu0, hordImpl⟩ := hU.2 P.1
      have hmem : (⟨u, hu⟩ : U) ∈ p (some P) := h ▸ Submodule.mem_top
      simp only [p, Submodule.mem_comap, Submodule.subtype_apply, submoduleIff_69] at hmem
      rcases hmem with h0 | h0
      · exact hu0 h0
      · omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, x.2, fun h => hx none (by simpa [p] using h), fun P hP => ?_⟩
  have h1 := hx (some ⟨P, hP⟩)
  have h2 : P.oneLeFinrank (-E P) x.1 := (hL.placeCondition k F E x.1).1 (hU.1 x.2) P
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, submoduleIff_69, PlaceImpl.oneLeFinrank,
    not_or, not_le] at h1
  rcases h2 with h2 | h2
  · exact absurd h2 h1.1
  · omega

end Arithmetic.FunctionFieldCurves.Pair.IccSelfExistsForallNotMemOfForallTheory
