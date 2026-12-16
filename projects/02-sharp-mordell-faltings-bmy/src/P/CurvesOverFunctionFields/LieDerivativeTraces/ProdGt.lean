import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module LieDerivativeTraces
open scoped NNReal Classical

theorem prodGt_27 : MatrixConditionCondition_16 := by
  intro cl al smImpl bu co supportMemIdeal isUnitMemMaximalIdeal instNoIndexOfNat L Ω F _ _ _ _ _ _ t ht hg C x
  choose S M hM hB _ using smImpl L Ω F t ht hg C
  set μ : FieldPointAbsoluteValueStrictData L t → ℝ≥0 := fun b => ringHomBound_2 (M b) C.X b.1 x
  have hupImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ C.X.R n 0, x.oneLeFinrank (j - n * C.X.K x) q →
      b.1 (prodGt C.X n x.aevalIff_4 x j q) * μ b ^ (n + j) ≤ sSupInProof C.X n b.1 q := fun b =>
    supportMemIdeal L Ω F t ht hg C.X b (S b) (M b) (hM b) x
  have hunit : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ s ∈ C.X.R 3 0, sSupInProof C.X 3 b.1 s ≤ 1 ∧
      b.1 (prodGt C.X 3 x.aevalIff_4 x 0 s) * μ b ^ 3 = 1 := fun b =>
    isUnitMemMaximalIdeal L Ω F t ht hg C.X b (S b) (M b) (hM b) (hB b) x
  refine ⟨eNNRealLeBall fun b => logLeNatAbs (μ b), μ, fun b => ⟨hupImpl b, hunit b⟩, ?_, rfl⟩
  by_cases hNeInProof : Nonempty (FieldPointAbsoluteValueStrictData L t)
  swap
  · exact ⟨⟨⟨⊥, inferInstance⟩, fun b => (hNeInProof ⟨b⟩).elim⟩,
      ⟨1, one_ne_zero, fun b => (hNeInProof ⟨b⟩).elim⟩⟩
  obtain ⟨b₀⟩ := hNeInProof
  have hparImpl : x.valuationIdentity x.aevalIff_4 = 1 := x.evalIdentity_6 cl.ratFunc_3
  obtain ⟨haddImpl, hsmulImpl, -⟩ := co Ω F C.X x x.aevalIff_4 hparImpl
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => prodGt C.X 3 x.aevalIff_4 x 0 q
      map_add' := fun q q' => by simp only [prodGt, add_div]; exact haddImpl 0 _ _
      map_smul' := fun c q => by simp only [prodGt, smul_div_assoc, RingHom.id_apply, smul_eq_mul]; exact hsmulImpl 0 c _ }
  have hne0 : ∀ b : FieldPointAbsoluteValueStrictData L t, ∀ s, b.1 (prodGt C.X 3 x.aevalIff_4 x 0 s) * μ b ^ 3 = 1 →
      prodGt C.X 3 x.aevalIff_4 x 0 s ≠ 0 ∧ μ b ^ 3 ≠ 0 := fun b s he =>
    ⟨fun h0 => by rw [h0, map_zero, zero_mul] at he; exact zero_ne_one he,
      fun h0 => by rw [h0, mul_zero] at he; exact zero_ne_one he⟩
  have hPowEqBy_737 : SubmoduleColIdentityCondition fun b => logLeNatAbs (μ b ^ 3) := by
    refine (instNoIndexOfNat L Ω t ht F (C.ν 3) (C.X.R 3 0) l (fun b => μ b ^ 3) (bu L Ω F t ht hg C 3 (by norm_num)).1
      ?_ ?_).1 fun b => ⟨fun v hvImpl => ?_, ?_⟩
    · obtain ⟨s, hs, -, he⟩ := hunit b₀
      exact ⟨s, hs, (hne0 b₀ s he).1⟩
    · intro b
      obtain ⟨s, -, -, he⟩ := hunit b
      exact (hne0 b s he).2
    · have hgeImpl : x.oneLeFinrank (((0 : ℕ) : ℤ) - 3 * C.X.K x) v := by
        have := (cl.placeCondition Ω F (3 • C.X.K + 0) v).1 hvImpl x
        simpa using this
      have h := hupImpl b 3 (by norm_num) 0 v hvImpl hgeImpl
      simp only [Nat.cast_zero, add_zero, zpow_ofNat] at h
      exact h
    · obtain ⟨s, hs, hn, he⟩ := hunit b
      refine ⟨s, hs, (hne0 b s he).1, ?_⟩
      show sSupInProof C.X 3 b.1 s ≤ b.1 (prodGt C.X 3 x.aevalIff_4 x 0 s) * μ b ^ 3
      rw [he]
      exact hn
  have h := (al.mean L Ω t ht).map₂ (fun u _ => u / 3) _ _ (zero_div 3) hPowEqBy_737 hPowEqBy_737
  convert h using 2 with b
  rw [subEqCard_2]
  push_cast
  ring

end Arithmetic.FunctionFieldCurves.Height
