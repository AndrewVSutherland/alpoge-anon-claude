import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem groundCondition_17 : GroundCondition_8 := by
  intro G K hT L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hNeInProof
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  obtain ⟨f1, f2, -, f4⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)
  unfold EtaleCoordinates.differentialEqAevalAeval
  generalize S.signIdentity β = φ at *
  obtain ⟨c₁, valuePosOneNeZero, -, e1⟩ := (hM.par β).2.2 hβ
  obtain ⟨c₂, hValuationBoundEqCardImageLe, -, e2⟩ := (hM.par φ).2.2 f1
  have Vleft : ∀ γ, M.v γ.1 (M.par γ) = 1 := fun γ => (K.coord L Ω F t hB X b S M hM γ).2.2.1
  have nz : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using Vleft γ
  have Vright : ∀ γ c, M.par γ * M.par (S.topInProof γ) = algebraMap Ω F c →
      M.v (S.topInProof γ).1 (M.par γ) = b.1 c ∧ M.v γ.1 (M.par (S.topInProof γ)) = b.1 c := fun γ c h =>
    ⟨by rw [← hV.ext (S.topInProof γ).1, ← h, map_mul, Vleft, mul_one], by rw [← hV.ext γ.1, ← h, map_mul, Vleft, one_mul]⟩
  have oneMemPow := S.other β (S.rangeBoundIffOnePoint.mp hβ)
  have powBoundInProof := S.other φ (S.rangeBoundIffOnePoint.mp f1)
  let s : S.ι → Ω := fun i => if i = β.1 then 1 else if i = (S.topInProof β).1 then c₁⁻¹ else (c₁ * c₂)⁻¹
  have s0 : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]
    split_ifs
    exacts [one_ne_zero, inv_ne_zero valuePosOneNeZero, inv_ne_zero (mul_ne_zero valuePosOneNeZero hValuationBoundEqCardImageLe)]
  have s1 : s β.1 = 1 := if_pos rfl
  have s2 : s (S.topInProof β).1 = c₁⁻¹ := (if_neg oneMemPow).trans (if_pos rfl)
  have s3Impl : s (S.topInProof φ).1 = c₁⁻¹ := tt ▸ s2
  have s4Impl : s φ.1 = (c₁ * c₂)⁻¹ := (if_neg hNeInProof).trans (if_neg (tt ▸ powBoundInProof.symm))
  have a1 : M.v β.1 (M.par β)⁻¹ = b.1 (s β.1) := by rw [s1, map_inv₀, Vleft, inv_one, map_one]
  have a2 : M.v (S.topInProof β).1 (M.par β)⁻¹ = b.1 (s (S.topInProof β).1) := by rw [s2, map_inv₀, map_inv₀, (Vright β _ e1).1]
  have a3 : M.v (S.topInProof φ).1 (c₁ • M.par (S.topInProof φ))⁻¹ = b.1 (s (S.topInProof φ).1) := by
    rw [s3Impl, map_inv₀, map_inv₀, hV.mulIdentity_27, Vleft, mul_one]
  have a4Impl : M.v φ.1 (c₁ • M.par (S.topInProof φ))⁻¹ = b.1 (s φ.1) := by
    rw [s4Impl, map_inv₀, map_inv₀, hV.mulIdentity_27, (Vright φ _ e2).2, map_mul]
  have ex : ∀ γ ∈ S.rangeBound, ∃ g : F, (M.v γ.1 g = b.1 (s γ.1) ∧ M.v (S.topInProof γ).1 g = b.1 (s (S.topInProof γ).1)) ∧
      (γ = β ∨ γ = S.topInProof β → g = (M.par β)⁻¹) ∧ (γ = φ ∨ γ = S.topInProof φ → g = (c₁ • M.par (S.topInProof φ))⁻¹) := by
    intro γ hγ
    by_cases p1 : γ = β ∨ γ = S.topInProof β
    · refine ⟨_, ?_, fun _ => rfl, fun p2 => False.elim ?_⟩
      · rcases p1 with rfl | rfl
        exacts [⟨a1, a2⟩, ⟨a2, by rwa [S.hTopIdentity]⟩]
      · rcases p1 with rfl | rfl <;> rcases p2 with h | h
        exacts [f2 h.symm, oneMemPow (tt.symm.trans (congrArg _ h.symm)), powBoundInProof (tt.trans (congrArg _ h)),
          f2 (S.injectiveTop h).symm]
    by_cases p2 : γ = φ ∨ γ = S.topInProof φ
    · refine ⟨_, ?_, fun h => (p1 h).elim, fun _ => rfl⟩
      rcases p2 with rfl | rfl
      exacts [⟨a4Impl, a3⟩, ⟨a3, by rwa [S.hTopIdentity]⟩]
    · obtain ⟨g, hg⟩ := (hT L Ω F t hB X b S M hM γ hγ).2 _ _ (s0 γ.1) (s0 (S.topInProof γ).1)
      exact ⟨g, hg, fun h => (p1 h).elim, fun h => (p2 h).elim⟩
  choose! g g1 g2 continuousLinearMapInProof using ex
  obtain ⟨r, -, r1, -⟩ := cardIdentity_7 S.topInProof S.rangeBound (fun _ => S.topMemRangeBound.mpr) (fun γ _ => S.hTopIdentity γ)
    (fun _ => S.rangeBoundIffOnePoint.mp) (fun _ => True) fun _ _ => .inl trivial
  let H : S.endInProof → F := fun γ => if γ ∈ r then g γ else g (S.topInProof γ)
  have H0 : ∀ γ ∈ S.rangeBound, H (S.topInProof γ) = H γ ∧ M.v γ.1 (H γ) = b.1 (s γ.1) := fun γ hγ => by
    by_cases h : γ ∈ r
    · simp only [H, if_pos h, if_neg ((r1 γ hγ).mp h), S.hTopIdentity]
      exact ⟨trivial, (g1 γ hγ).1⟩
    · simp only [H, if_neg h, if_pos (not_not.mp ((r1 γ hγ).not.mp h))]
      exact ⟨trivial, by simpa only [S.hTopIdentity] using (g1 _ (S.topMemRangeBound.mpr hγ)).2⟩
  have H1 : H β = (M.par β)⁻¹ := by
    simp only [H, g2 β hβ (.inl rfl), g2 _ (S.topMemRangeBound.mpr hβ) (.inr rfl), ite_self]
  have H2 : H φ = (c₁ • M.par (S.topInProof φ))⁻¹ := by
    simp only [H, continuousLinearMapInProof φ f1 (.inl rfl), continuousLinearMapInProof _ (S.topMemRangeBound.mpr f1) (.inr rfl), ite_self]
  have inv : ∀ γ : S.endInProof, γ.2.valuationIdentity (M.red γ.1 (M.par γ)⁻¹) = -1 := fun γ => by
    rw [hV.redIdentity_2 (Vleft γ), γ.2.orderIdentity hC.unfoldVAdd ((hV.redIff (Vleft γ).le).mp (Vleft γ)), (hM.par γ).2.1]
  have cF : algebraMap Ω F c₁ ≠ 0 := (map_ne_zero _).mpr valuePosOneNeZero
  refine ⟨s, H, s0, s1, ?_, H0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [s4Impl, map_inv₀, logInvEq, map_mul, mulBoundInProof_5 ((map_ne_zero _).mpr valuePosOneNeZero) ((map_ne_zero _).mpr hValuationBoundEqCardImageLe), EtaleCoordinates.lengthInProof,
      EtaleCoordinates.lengthInProof, (Vright β _ e1).1, (Vright φ _ e2).1]
  · rw [H1, x.orderIdentity hC.unfoldVAdd (nz β), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx, neg_zero]
  · rw [H2, x.orderIdentity hC.unfoldVAdd (smul_ne_zero valuePosOneNeZero (nz _)), Algebra.smul_def,
      x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc valuePosOneNeZero,
      (K.clear L Ω F t hB X b S M hM _).2.1 (S.topMemRangeBound.mpr f1) x (M.overIff.mpr hx), neg_zero]
  · rw [EtaleCoordinates.grpOver, s1, H1, inv_one, one_smul, inv]
  · rw [EtaleCoordinates.grpOver, s2, (H0 β hβ).1, H1, inv_inv, Algebra.smul_def, ← e1, mul_comm, inv_mul_cancel_left₀ (nz β),
      (hM.par _).2.1]
  · rw [EtaleCoordinates.grpOver, s3Impl, (H0 φ f1).1, H2, inv_inv, smul_inv₀, smul_inv_smul₀ valuePosOneNeZero, inv]
  · rw [EtaleCoordinates.grpOver, s4Impl, H2, inv_inv, smul_inv₀, mul_comm, mul_smul, smul_inv_smul₀ valuePosOneNeZero, Algebra.smul_def, ← e2,
      mul_inv_cancel_right₀ (nz _), (hM.par _).2.1]

end Arithmetic.FunctionFieldCurves.SkelParTheory
