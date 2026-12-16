import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem SubfieldWittVectorCondition.maxIdentity_99 (hC : CardInjectiveSupportMonomialPrimes) (hL : ProjectiveVarietiesCondition_8) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {u : F}
    (hu : u ≠ 0) (P : PlaceImpl Ω F) : natDegreeBound Ω {1, u} P = max 0 (-P.valuationIdentity u) := by
  obtain ⟨h1, -, h2⟩ := (hL Ω F).1 {1, u} (oneNeZeroInProof_2 u)
  have a1 := (P.valuationIdentityIff one_ne_zero).1 ((hC.placeCondition Ω F _ _).1 (h1 1 (by simp)) P)
  have a2 := (P.valuationIdentityIff hu).1 ((hC.placeCondition Ω F _ _).1 (h1 u (by simp)) P)
  have a3 := P.valuationIdentityIffExp hC.unfoldVAdd
  obtain ⟨-, s, hs, -, e⟩ := h2 P
  rcases Finset.mem_insert.1 hs with rfl | hs
  · omega
  · rw [Finset.mem_singleton.1 hs] at e
    omega

theorem submoduleSubfieldZMod_3 : ArithmeticAllDegreesFormCondition_29 := by
  intro ⟨hC, _⟩ hV hL L Ω K _ _ _ _ _ t x ht hx B hB
  have := hx.closed
  have evalEqFderiv : ∀ S : Finset K, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
      (_ : IrreducibleSubmoduleCondition Ω F) (y : F), algebraMap F K y = x ∧ ∀ s : S, ∃ a, algebraMap F K a = s := fun S =>
    let ⟨F, hF, h, hS⟩ := hV L Ω K t x ht hx S
    ⟨F, _, _, _, inferInstance, hF, ⟨x, h⟩, rfl, fun s => ⟨⟨s, hS s s.2⟩, rfl⟩⟩
  obtain ⟨F, _, _, _, _, _, y, h, -⟩ := evalEqFderiv ∅
  have key : ∀ S : Finset F, rootsInProof S → finrank Ω⟮y⟯ F * B (ringHomBound K t) (isAlgClosedIsLocalRing K S) = (natDegreeBound Ω S).asIdealEqP := fun S hS =>
    (hB.aevalEqAlgebraMap F y h S _ hS.evalIffFilter).fibre
  have d0 := (zero_lt_one.trans_le (finrankBound_5 hC hx h)).ne'
  have s1 : ReadCondition L Ω (ringHomBound K t) (isAlgClosedIsLocalRing K ({1, algebraMap Ω F t} : Finset F)) := fun V _ => by
    rw [maxDistinct_2, maxIdentity_8, ← IsScalarTower.algebraMap_apply]
  have t0 : t ≠ 0 := fun e => ht.trans (e ▸ isAlgebraic_zero)
  refine ⟨mul_left_cancel₀ d0 ?_, fun D => ?_, mul_left_cancel₀ d0 ?_, s1.natDegreeNeEval.effectiveForm_2 (effectiveForm_6 (oneNeZeroInProof_2 _)), fun D hD => ?_⟩
  · have : natDegreeBound Ω ({1, algebraMap Ω F t} : Finset F) = 0 := Finsupp.ext fun P => by
      rw [SubfieldWittVectorCondition.maxIdentity_99 hC hL (by simpa using t0), hC.ratFunc Ω F P t t0]
      simp
    rw [s1.natDegreeNeEval.right hB, key _ (oneNeZeroInProof_2 _), this]
    simp [EqnLocallyOpensToBaseData.asIdealEqP]
  · induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add D D' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', by simp [h, h']⟩
    | single S q =>
      obtain ⟨F, _, _, _, _, _, y, h, hS⟩ := evalEqFderiv S.1
      choose a ha using hS
      have d0 := (zero_lt_one.trans_le (finrankBound_5 hC hx h)).ne'
      obtain ⟨s, hs, s0⟩ := S.2
      have a0 : algebraMap F K ∘ a ≠ 0 := Function.ne_iff.2 ⟨⟨s, hs⟩, by simpa [ha] using s0⟩
      have s2 : ReadCondition L Ω (Finsupp.single S 1) (idealInclusion (algebraMap F K ∘ a)) := fun V _ => by
        simp only [finsuppEqSup, idealInclusionEqUniv a0, Function.comp, ha]
        exact (Finset.sup_attach _ _).symm
      refine ⟨q * ((aMemB Ω a).asIdealEqP / finrank Ω⟮y⟯ F), ?_⟩
      rw [← Finsupp.smul_single_one, map_smul, s2.natDegreeNeEval.right hB, Rat.smul_def]
      push_cast
      rw [← (hB.aevalEqAlgebraMap F y h _ a fun e => a0 (by simp [e])).fibre, mul_div_cancel_left₀ _ d0]
  · have s2 : ReadCondition L Ω (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (isAlgClosedIsLocalRing K ({1, y} : Finset F)) := fun V _ => by
      rw [maxIdentity_8, maxIdentity_8, h]
      rfl
    have mv := memSingletonAlgebraMapApply hx h _ (List.mem_singleton_self _)
    have y0Impl : y ≠ 0 := by simpa only [map_zero] using mv 0
    have : natDegreeBound Ω ({1, y} : Finset F) = (evalLePow Ω y).mapRange (fun n => max 0 (-n)) (by simp) :=
      Finsupp.ext fun P => by rw [SubfieldWittVectorCondition.maxIdentity_99 hC hL y0Impl, Finsupp.mapRange_apply, valuationIdentityIdentity_4 hC.ratFunc_4 y0Impl]
    rw [s2.natDegreeNeEval.right hB, key _ (oneNeZeroInProof_2 _), this, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_mapRange_index fun _ => rfl, mul_one]
    exact_mod_cast (hC.sumMax Ω F _ mv).2
  · rw [s1.natDegreeNeEval.both hB ProjectiveVarietiesCondition_3.rfl]
    exact valueNonneg_82 hB (oneNeZeroInProof_2 _) hD

end Arithmetic.Parshin.LatticeChernInequality
