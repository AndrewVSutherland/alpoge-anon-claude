import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module LieDerivativeTraces
open scoped NNReal Classical

namespace LtAddOneIffSmulDivAssocTheory_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem finsuppAddApply (hI : PlaceCondition_2) (X : Frame Ω F) (x : PlaceImpl Ω F) (n j : ℤ) {f : F}
    (hf : f ∈ X.R n (-Finsupp.single x j)) : x.oneLeFinrank (j - n * X.K x) f := by
  rw [Frame.R, hI Ω F] at hf
  have := hf x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at this
  exact x.leTransInProof (by omega) this

theorem finsuppIff_6 (hI : PlaceCondition_2) (hK : PlaceValuationIdentityCondition_4) (X : Frame Ω F) (x : PlaceImpl Ω F)
    (hz : x.valuationIdentity x.aevalIff_4 = 1) (n j : ℤ) (f : F) :
    f ∈ X.R n (-Finsupp.single x (j + 1)) ↔
      f ∈ X.R n (-Finsupp.single x j) ∧ prodGt X n x.aevalIff_4 x j f = 0 := by
  obtain ⟨-, -, -, -, hgeImpl, -, -, -, hPowEqLeSelfPow_26, -⟩ := hK Ω F X x x.aevalIff_4 hz
  have hx : ∀ m : ℤ, f ∈ X.R n (-Finsupp.single x m) ↔
      x.oneLeFinrank (m - n * X.K x) f ∧ ∀ P, P ≠ x → P.oneLeFinrank (-(n * X.K P)) f := by
    intro m
    rw [Frame.R, hI Ω F]
    constructor
    · intro h
      refine ⟨?_, fun P hP => ?_⟩
      · have := h x
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same] at this
        exact x.leTransInProof (by omega) this
      · have := h P
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte] at this
        exact P.leTransInProof (by omega) this
    · rintro ⟨h1, h2⟩ P
      by_cases hP : P = x
      · subst hP
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        exact P.leTransInProof (by omega) h1
      · simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte]
        exact P.leTransInProof (by omega) (h2 P hP)
  rw [hx, hx, hPowEqLeSelfPow_26, hPowEqLeSelfPow_26, hgeImpl, hgeImpl]
  unfold prodGt
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun l hl => h1 l (by omega), h2⟩, h1 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
    · exact h1 l hl
    · exact h3

end LtAddOneIffSmulDivAssocTheory_2

theorem valuationIdentityAevalIff : MatrixCondition_44 := by
  intro hC hA hB hK hL L Ω F _ _ _ _ _ _ t ht hg C x h hh n hn j hNeInProof
  obtain ⟨μ, hμ, hs, rfl⟩ := hh
  have hz : x.valuationIdentity x.aevalIff_4 = 1 := x.evalIdentity_6 hC.ratFunc_3
  have hM := hA.mean L Ω t ht
  have hD := hA.degree L Ω t ht F F F
  obtain ⟨haddImpl, hsmulImpl, -⟩ := hK Ω F C.X x x.aevalIff_4 hz
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => prodGt C.X n x.aevalIff_4 x j q
      map_add' := fun f g => by simp only [prodGt, add_div]; exact haddImpl _ _ _
      map_smul' := fun c f => by simp only [prodGt, smul_div_assoc, RingHom.id_apply]; exact hsmulImpl _ _ _ }
  set W := C.X.R n (-Finsupp.single x (j : ℤ)) with hWdef
  have hPolynomialGtAlgebraMap : W ≤ C.X.R n 0 := withZeroExpLeExpLe hC.placeCondition (Finsupp.le_def.mpr fun P => by
    simp only [Finsupp.add_apply, Finsupp.neg_apply, add_zero,
      Finsupp.single_apply]
    split_ifs <;> omega)
  have hkerImpl : W ⊓ LinearMap.ker l = C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) := by
    ext f
    rw [LtAddOneIffSmulDivAssocTheory_2.finsuppIff_6 hC.placeCondition hK C.X x hz]
    rfl
  have submoduleSpanInProof_55 : SubmoduleSpanCondition_2 (C.ν n) W := hD.sub _ _ _ (hB L Ω F t ht hg C n hn).1 hPolynomialGtAlgebraMap
  have hex : ∃ v ∈ W, l v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply hNeInProof
    rw [← hkerImpl]
    exact inf_eq_left.mpr fun v hvImpl => hcon v hvImpl
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, h1⟩ := (hμ b).unit
    rw [hb] at h1
    simp at h1
  set m : ℤ := n + j with hm
  have hφ : ∀ b, μ b ^ m ≠ 0 := fun b => zpow_ne_zero _ (hμ0 b)
  have hAevalGtElim_2 : SubmoduleColIdentityCondition fun b => logLeNatAbs (μ b ^ m) := by
    have := hM.map₂ (fun a _ => (m : ℝ) * a) _ _ (by simp) hs hs
    simpa [powEqMul_6] using this
  have key := ((hL L Ω t ht F (C.ν n) W l (fun b => μ b ^ m) submoduleSpanInProof_55 hex hφ).2 hAevalGtElim_2).1
    fun b v hvImpl => (hμ b).upper n (by omega) j v (hPolynomialGtAlgebraMap hvImpl) (LtAddOneIffSmulDivAssocTheory_2.finsuppAddApply hC.placeCondition C.X x n j hvImpl)
  have spanUniv_33 : (eNNRealLeBall fun b => logLeNatAbs (μ b ^ m)) = m * eNNRealLeBall fun b => logLeNatAbs (μ b) := by
    rw [← hM.vInProof.smul (m : ℝ) _ hs]
    congr 1
    funext b
    simp [powEqMul_6]
  rw [hkerImpl, spanUniv_33] at key
  unfold ringHomEqSupport
  rw [hm] at key
  push_cast at key
  linarith

end Arithmetic.FunctionFieldCurves.Height
