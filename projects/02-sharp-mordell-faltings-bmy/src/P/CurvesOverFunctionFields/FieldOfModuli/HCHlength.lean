import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.RegularMapDomainApplyOfInjectiveTheory

open Arithmetic.FunctionFieldCurves

section Regular

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IrreducibleSubmoduleCondition K L]

theorem valueNonneg_128 (hL : CardInjectiveSupportMonomialPrimes) (Y : Frame K L) (P : PlaceImpl K L) (hx : P.oneLeFinrank 0 Y.x) :
    0 ≤ Y.K P := by
  have hM := hL.unfoldVAdd
  have hz := P.evalIdentity_6 hL.ratFunc_3
  have hz0Impl := P.aevalIffNeZero hL.ratFunc_3
  have hValuationIdentity_8 := hL.ratFunc_9 K L Y P P.aevalIff_4 hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hDz : P.oneLeFinrank 0 (Y.D P.aevalIff_4) := Or.inr (by omega)
  have edgeInProof_6 : ∀ f ∈ P.R, Y.D f ∈ P.R := by
    have h := (hL.ratFunc_11 K L P P.aevalIff_4 (Y.D.restrictScalars ℤ) 0 hz (fun c => by simp)).1
    exact fun f hf => h.mpr ((hL.placeCondition_2 K L P _).mpr hDz) f hf
  have hRegular : ∀ f, P.oneLeFinrank 0 f → P.oneLeFinrank 0 (Y.D f) := fun f hf =>
    (hL.placeCondition_2 K L P _).mp (edgeInProof_6 f ((hL.placeCondition_2 K L P f).mpr hf))
  set t := Y.x - algebraMap K L (P.val Y.x) with ht
  have ht1Impl : P.oneLeFinrank 1 t := P.algebraMapInProof_8 hL.ratFunc_2 hx
  have hDt : Y.D t = 1 := by rw [ht, map_sub, Y.hD, Y.D.map_algebraMap, sub_zero]
  have ht0Impl : t ≠ 0 := fun h => by rw [h, map_zero] at hDt; exact zero_ne_one hDt
  have hordImpl : 1 ≤ P.valuationIdentity t := ht1Impl.resolve_left ht0Impl
  rcases hordImpl.lt_or_eq with h2 | h1
  ·
    set w := t / P.aevalIff_4 with hw
    have hw0 : w ≠ 0 := div_ne_zero ht0Impl hz0Impl
    have hw1 : P.oneLeFinrank 1 w := Or.inr (by rw [hw, P.valuationIdentityIdentity_2 hM ht0Impl hz0Impl, hz]; omega)
    have htwImpl : t = P.aevalIff_4 * w := by rw [hw]; field_simp
    have hsum : P.oneLeFinrank 1 (P.aevalIff_4 • Y.D w + w • Y.D P.aevalIff_4) := by
      refine hL.addValuationWithTop K L P 1 _ _ ?_ ?_
      · simpa using P.algebraMapInProof_3 hM (Or.inr hz.ge : P.oneLeFinrank 1 P.aevalIff_4) (hRegular w (P.leTransInProof (by norm_num) hw1))
      · simpa using P.algebraMapInProof_3 hM hw1 hDz
    rw [← Derivation.leibniz, ← htwImpl, hDt] at hsum
    rcases hsum with h | h
    · exact one_ne_zero h
    · rw [P.valuationIdentityIffExp hM] at h
      omega
  ·
    have h := hL.ratFunc_9 K L Y P t h1.symm
    rw [hDt, P.valuationIdentityIffExp hM] at h
    omega

end Regular

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] {i : k →+* k'} {j : F →+* F'}

theorem algebraMapEqOne_6 (hA : IsAlgClosedGenusCondition) (hE : AlgebraMapSubmoduleCondition i j) (X : Frame k F) :
    ∃ D' : Derivation k' F' F', ∀ f, D' (j f) = j (X.D f) := by
  obtain ⟨-, -, -, -, -, -, -, ofSymmApply⟩ := hA k F k' F' i j hE
  obtain ⟨a, ha, hj⟩ := ofSymmApply 0 (X.D.restrictScalars ℤ) 0 (fun c => by simp) (fun c => by simp)
  have h0 : ∀ c, a (algebraMap k' F' c) = 0 := fun c => by rw [ha c]; simp
  refine ⟨{ toFun := a
            map_add' := map_add a
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h0,
                Algebra.algebraMap_self, mul_zero, add_zero]
            map_one_eq_zero' := a.map_one_eq_zero
            leibniz' := a.leibniz }, fun f => ?_⟩
  exact (hj f).trans (by simp)

omit [IsAlgClosed k'] in
theorem hzValuationIdentityEq (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k' F'] (X : Frame k F) (X' : Frame k' F')
    (hD : ∀ f, X'.D (j f) = j (X.D f)) (P : PlaceImpl k F) (P' : PlaceImpl k' F')
    (h : ∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f) : X'.K P' = X.K P := by
  have hz := P.evalIdentity_6 hL.ratFunc_3
  have hz' : P'.valuationIdentity (j P.aevalIff_4) = 1 := by rw [h, hz]
  rw [hL.ratFunc_9 k' F' X' P' _ hz', hL.ratFunc_9 k F X P _ hz, hD, h]

theorem valueEqZero_1164 (hL : CardInjectiveSupportMonomialPrimes) (hA : IsAlgClosedGenusCondition) (hE : AlgebraMapSubmoduleCondition i j) (X : Frame k F)
    (X' : Frame k' F') (hx : X'.x = j X.x) (hD : ∀ f, X'.D (j f) = j (X.D f)) (P' : PlaceImpl k' F')
    (h : ∀ f, P'.oneLeFinrank 0 (j f)) : X'.K P' = 0 := by
  obtain ⟨hC', hg, -, -, hPl, hAsIdealIff, -, -⟩ := hA k F k' F' i j hE
  have := hC'
  have hM := hL.unfoldVAdd
  have hAddEqLtFloorAddOne_3 : ∀ P : PlaceImpl k F, ∃ Q : PlaceImpl k' F', (∀ f, Q.valuationIdentity (j f) = P.valuationIdentity f) ∧
      ∀ Q' : PlaceImpl k' F', (∀ f, Q'.valuationIdentity (j f) = P.valuationIdentity f) → Q' = Q := hAsIdealIff
  choose φ hφ hu using hAddEqLtFloorAddOne_3
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    apply PlaceImpl.pEqQ
    ext f
    have hf : P.valuationIdentity f = Q.valuationIdentity f := by rw [← hφ P f, ← hφ Q f, hPQ]
    rw [hL.placeCondition_2 k F P f, hL.placeCondition_2 k F Q f]
    simp only [PlaceImpl.oneLeFinrank, hf]
  have hnon : ∀ Q : PlaceImpl k' F', Q ∉ Set.range φ → 0 ≤ X'.K Q := by
    intro Q hQ
    rcases hPl Q with ⟨P, hP⟩ | hQc
    · exact absurd ⟨P, (hu P Q hP).symm⟩ hQ
    · exact valueNonneg_128 hL X' Q (by rw [hx]; exact hQc X.x)
  have hoverImpl : ∀ P, X'.K (φ P) = X.K P := fun P => hzValuationIdentityEq hL X X' hD P (φ P) (hφ P)
  set N : EqnLocallyOpensToBaseData k' F' := X'.K - Finsupp.mapDomain φ X.K with hN
  have inlInr : ∀ Q, 0 ≤ N Q := by
    intro Q
    by_cases hQ : Q ∈ Set.range φ
    · obtain ⟨P, rfl⟩ := hQ
      simp [hN, Finsupp.mapDomain_apply_of_injective hinj, hoverImpl]
    · simp [hN, Finsupp.mapDomain_of_notMem_range _ _ hQ, hnon Q hQ]
  have hdegImpl : N.asIdealEqP = 0 := by
    rw [hN, EqnLocallyOpensToBaseData.aevalLeTotalDegree, hL.ratFunc_7 k' F' X', hg, ← hL.ratFunc_7 k F X]
    unfold EqnLocallyOpensToBaseData.asIdealEqP
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact sub_self _
  have hs : ∑ Q ∈ N.support, N Q = 0 := hdegImpl
  have reflInProof_9 : ∀ Q, N Q = 0 := by
    intro Q
    by_contra hQ
    exact hQ ((Finset.sum_eq_zero_iff_of_nonneg fun Q _ => inlInr Q).mp hs Q
      (Finsupp.mem_support_iff.mpr hQ))
  have hP' : P' ∉ Set.range φ := by
    rintro ⟨P, rfl⟩
    have hp0 := P.aevalIffNeZero hL.ratFunc_3
    rcases h P.aevalIff_4⁻¹ with h0 | h0
    · exact inv_ne_zero hp0 ((map_eq_zero j).mp h0)
    · rw [hφ, P.orderIdentity hM hp0, P.evalIdentity_6 hL.ratFunc_3] at h0
      omega
  simpa [hN, Finsupp.mapDomain_of_notMem_range _ _ hP'] using reflInProof_9 P'

end Ext

end Arithmetic.FunctionFieldCurves.FieldOfModuli.RegularMapDomainApplyOfInjectiveTheory

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Arithmetic.FunctionFieldCurves RegularMapDomainApplyOfInjectiveTheory

theorem hCHlength : ArithmeticSubringConditionCondition_12 := by
  intro hL hA k F k' F' _ _ _ _ _ _ _ _ i j hE X
  obtain ⟨hC', -, -, -, -, -, hlength, -⟩ := hA k F k' F' i j hE
  have := hC'
  obtain ⟨D', hD'⟩ := algebraMapEqOne_6 hA hE X
  let X' : Frame k' F' := ⟨j X.x, D', by rw [hD', X.hD, map_one]⟩
  refine ⟨X', rfl, hD', fun n => ?_⟩
  refine hlength (n • X.K + 0) (n • X'.K + 0) (fun P P' h => ?_) (fun P' h => ?_)
  · simp [hzValuationIdentityEq hL X X' hD' P P' h]
  · simp [valueEqZero_1164 hL hA hE X X' rfl hD' P' h]

end Arithmetic.FunctionFieldCurves.FieldOfModuli
