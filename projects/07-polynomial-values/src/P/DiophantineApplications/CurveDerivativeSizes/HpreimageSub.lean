module
public import P.DiophantineApplications.PlaneModelHeights.HspanFinrankMatrixCondition

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

private theorem valueNonneg_18 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem heightNonneg_4 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_18 _

private theorem degreeLe {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (hg : g ≤ g') (h : DegreeLe P g) :
    DegreeLe P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private theorem inlCondition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g g' : ℕ}
    {H H' : ℝ} {f : K} (hg : g ≤ g') (hH : H ≤ H') (h : InlCondition F t y g H f) : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, degreeLe hg hA, hBd.trans hg, fun i j => (coeffInProof_56 i j).trans hH,
    fun j => (coeffInProof_57 j).trans hH, he⟩

private theorem heightNonnegAddBound {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : SubmonoidConditionRepCondition G) : SubmonoidConditionRepCondition G' := by
  intro F K _ _ _ _ P t y D g H hM hD hP0 hH
  have H0 : 0 ≤ H := (heightNonneg_4 P).trans hH
  have hFInProof : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨h1, h2⟩ := hP F K P t y D g H hM hD hP0 hH
  refine ⟨h1.trans (by exact_mod_cast h g), fun a b ha hb => ?_⟩
  obtain ⟨r1, r2, addBound⟩ := h2 a b ha hb
  refine ⟨fun f hf => inlCondition (h g) ?_ (r1 f hf), fun ha0 => ?_, fun hDa => ?_⟩
  · exact mul_le_mul_of_nonneg_right hFInProof (by linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((r2 ha0).trans (by exact_mod_cast h g))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      exact mul_le_mul_of_nonneg_right hFInProof
        (by have := valueNonneg_18 (valueImpl O t); have := valueNonneg_18 (valueImpl O y); linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((addBound hDa).trans (by exact_mod_cast h g))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    exact mul_le_mul_of_nonneg_right hFInProof (by have := valueNonneg_18 (valueImpl O a); linarith)

private theorem gcongrInProof_7 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : CharZeroDegreeLeCondition_3 G) :
    CharZeroDegreeLeCondition_3 G' := by
  intro k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h1, h2⟩ := hP k K P t y n hC hM hD
  refine ⟨fun hp => (h1 hp).trans ?_, h2.trans (h n)⟩
  gcongr
  exact_mod_cast h n

private theorem mulLeMulCastNonneg {F : Type} [Field F] {w : AbsoluteValue F ℝ} {N N' : ℕ} {x : F} {B B' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hB0 : 0 ≤ B) (h : IsNonarchimedeanCondition w N x B) : IsNonarchimedeanCondition w N' x B' := by
  refine ⟨h.1.trans ?_, fun hw => (h.2 hw).trans hB⟩
  exact mul_le_mul (by exact_mod_cast hN) hB hB0 (Nat.cast_nonneg _)

private theorem heightNonnegHeightLe {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldSizedCondition G) : NumberFieldSizedCondition G' := by
  intro F K _ _ _ _ 𝓑 P y g H hS
  have H0 : 0 ≤ H := (heightNonneg_4 P).trans hS.height_le
  have hFInProof : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨Ξ, S, hcard, powerSeriesCoeff_13, hSc, hmainImpl⟩ := hP F K 𝓑 P y g H hS
  refine ⟨Ξ, S, hcard.trans (h g), fun u hu => ⟨(powerSeriesCoeff_13 u hu).1, inlCondition (h g)
    (mul_le_mul_of_nonneg_right hFInProof (by linarith)) (powerSeriesCoeff_13 u hu).2⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans (mul_le_mul_of_nonneg_right hFInProof (by linarith))⟩, ?_⟩
  intro O H' hPl hvImpl w
  obtain ⟨ha, hb⟩ := hmainImpl O H' hPl hvImpl w
  refine ⟨fun ν hν hc => ?_, hb⟩
  obtain ⟨u, hu, hu'⟩ := ha ν hν hc
  refine ⟨u, hu, fun a => mulLeMulCastNonneg (h g) ?_ ?_ (hu' a)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν (h g)) (AbsoluteValue.nonneg _ _)
  · exact mul_nonneg (pow_nonneg (by linarith) _) (AbsoluteValue.nonneg _ _)

private theorem valueNonneg_386 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem heightNonneg_6 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_386 _

private theorem inlCondition_20 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (hr : InlCondition F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, hasCompactSupportInProof_5, hBc, he⟩ := hr
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (hasCompactSupportInProof_5 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem corollariesCurves_17 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldCardCarrierCondition_2 G) : NumberFieldCardCarrierCondition_2 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v hvImpl
  exact hP F K 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v fun e he D h1 h2 => hvImpl e he D h1 (h2.trans (h _))

private theorem heightLeHeightNonneg_2 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldCardCarrierCondition G) :
    NumberFieldCardCarrierCondition G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE e he D β
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, heightNonneg_6 P₀]
  exact (hP F K 𝓑 P₀ y g H q P z hS hPl hN hE e he D β).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hH)

private theorem heightLeHeightNonneg {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldCardCarrierCondition_3 G) :
    NumberFieldCardCarrierCondition_3 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, heightNonneg_6 P₀]
  obtain ⟨Γ, hc, hR, hV⟩ := hP F K 𝓑 P₀ y g H q P z hS hPl hN hE
  refine ⟨Γ, hc.trans (h g), fun f hf => inlCondition_20 (hR f hf) (h g)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) hH), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  exact S.mono _ _ _ _ _ le_rfl (h _) (hV M x k D L S hM hx ((h _).trans hD) hL hT e he β)

private theorem valueNonneg_302 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem heightNonneg_8 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_302 _

private theorem errHcard_2 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : ErrNumberFieldCondition_4 G) : ErrNumberFieldCondition_4 G' := by
  intro N Q err distCone F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hM hD hdegImpl hH hq hcard hunitInProof_4 h𝒰 hS hg'
    hQ hT
  obtain ⟨x, z, hx, hz, hu, powerSeriesCoeff_13⟩ := hP N Q err distCone F K P₀ t y D g g' H A M φ P q Φ 𝒰 S T hM hD hdegImpl hH hq hcard
    hunitInProof_4 h𝒰 hS ((h g).trans hg') hQ (lt_of_le_of_lt (by exact_mod_cast h (g + N g')) hT)
  refine ⟨x, z, hx, hz, hu, fun Ξ hTypeInProof_8 errInProof_19 => ?_⟩
  have hS' := powerSeriesCoeff_13 Ξ hTypeInProof_8 errInProof_19
  have hX : 0 ≤ 1 + H + ∑ i, (ht (valueImpl (x i) t) + ht (valueImpl (x i) y)) := by
    have h0 : 0 ≤ H := (heightNonneg_8 P₀).trans hH
    have : 0 ≤ ∑ i, (ht (valueImpl (x i) t) + ht (valueImpl (x i) y)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (valueNonneg_302 _) (valueNonneg_302 _)
    linarith
  have hle : (G g : ℝ) * (1 + H + ∑ i, (ht (valueImpl (x i) t) + ht (valueImpl (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) ≤
      (G' g : ℝ) * (1 + H + ∑ i, (ht (valueImpl (x i) t) + ht (valueImpl (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) := by
    gcongr
    exact_mod_cast h g
  exact fun a b ha hb hw => (hS' a b ha hb hw).trans hle

private theorem mulLeMulOfNonnegRight_7 {G G' : ℕ → ℕ} (hpos : ∀ b, 0 < G b) (h : ∀ b, G b ≤ G' b)
    (hP : NumberFieldCardCarrierCondition_4 G) : NumberFieldCardCarrierCondition_4 G' := by
  intro F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hC hS ho hM hPl hE hdetImpl hSpanGtWithLp logHeightLeNum
  obtain ⟨P', t', y', hm, hd, hh⟩ := hP F K 𝓑 y H B q M P j o a₀ a₁ x z hC hS ho hM hPl hE hdetImpl hSpanGtWithLp logHeightLeNum
  refine ⟨P', t', y', hm, hd, ?_⟩
  by_cases hB : 0 ≤ 1 + B
  · exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hB)
  · exfalso
    have h0 := heightNonneg_8 P'
    have hg : (0 : ℝ) < G (functionFieldGenus F K) := by exact_mod_cast hpos _
    have : (G (functionFieldGenus F K) : ℝ) * (1 + B) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
    linarith

private theorem corollariesCurves_26 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldDegreeLeCondition_3 G) :
    NumberFieldDegreeLeCondition_3 G' := by
  intro F₀ F K _ _ _ _ _ _ _ P t y g hC hD hM
  obtain ⟨K₀, i1Impl, i2Impl, t₀, y₀, B, h1, h2, h3, hB, h5, h6Impl⟩ := hP F₀ F K P t y g hC hD hM
  exact ⟨K₀, i1Impl, i2Impl, t₀, y₀, B, h1, h2, h3, hB.trans (by exact_mod_cast h g), h5, h6Impl⟩

private theorem logNonneg_71 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

private theorem errInProof_9 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (hN : ∀ g, N g ≤ N' g) (hErrBound : ∀ g d L, 0 ≤ L → err g d L ≤ err' g d L) (hP : MvPolynomialTotalDegreeCondition_19 N Q err) :
    MvPolynomialTotalDegreeCondition_19 N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hcard hB F _ _ hQ z T hV hD
  have hD' : OverValuationCondition_2 (N g) T := fun H hH hdegImpl => hD H hH (hdegImpl.trans (hN g))
  obtain ⟨p, hp, hs⟩ := hP g Z σ ν ρ hcard hB F hQ z T hV hD'
  refine ⟨p, hp, fun a b ha hb => (hs a b ha hb).trans ?_⟩
  have := hErrBound g (finrank ℚ F) _ (logNonneg_71 F)
  linarith

private theorem errMulLeMulOfNonnegRight {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : CorollariesCondition_4 G) : CorollariesCondition_4 G' := by
  refine errInProof_9 h (fun g d L hL => ?_) hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)

private theorem errInProof_7 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : CorollariesCondition_5 G) :
    CorollariesCondition_5 G' := by
  refine errInProof_9 h (fun g d L _ => ?_) hP
  have : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  linarith

private theorem mulLeMulOfNonnegRight_8 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldIntermediateField G) :
    NumberFieldIntermediateField G' := by
  intro F _ _
  obtain ⟨h1, h2⟩ := hP F
  refine ⟨fun T H hT hH hx => (h1 T H hT hH hx).trans ?_, fun H => (h2 H).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)
  · exact_mod_cast h _

private theorem logNonneg_6 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this
  linarith [Real.log_nonneg h]

private theorem ltOfLeOfLtMulLeMulOfNonnegRight {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldGenusCondition_4 G) :
    NumberFieldGenusCondition_4 G' := by
  intro F _ _ K _ _ hC hg hpts
  obtain ⟨P, t, y, hM, hD, hH⟩ := hP F K hC hg (lt_of_le_of_lt (by exact_mod_cast h _) hpts)
  refine ⟨P, t, y, hM, ⟨hD.1.trans (h _), fun i => (hD.2 i).trans (h _)⟩, hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (logNonneg_6 F)

private theorem corollariesCurves_20 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldGenusCondition_2 G) :
    NumberFieldGenusCondition_2 G' := by
  intro F _ _ K _ _ hC hg
  exact (hP F K hC hg).trans (by exact_mod_cast h _)

private theorem corollariesCurves_28 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldGenusCondition G) :
    NumberFieldGenusCondition G' := by
  intro n F _ _ K _ _ P t y h1 h2 h3 h4 h5
  exact (hP n F K P t y h1 h2 h3 h4 h5).trans (by exact_mod_cast h _)

public theorem hpreimageSub_3 : HspanFinrankMatrixCondition := by
  intro hAlgebraMapIdentity_8 conjHpreimageSub_2 hVMemL hBallMembership_3 hKr coeApply logHeightInProof_9 conjInProof conjHpreimageSub hSEqRange conjInProof_3 hRE flatAlgebraMap hSE hpreimageSub conjHpreimageSub_3 hECImpl conjHpreimageSub_4 hFE hBEImpl hBN hAddOrderOfEqN mDifferentiableAt hGNotMemIdeal
    hAB subringMembership_120 hHW hFW hIndepGt_3 hEE hPW injectiveAlgebraMap_25 hDW smoothCurve_4 subringMembership_118 subringMembership_117 subringMembership_119 extInProof_4 hNF cardInProof_125 subringMembership_116 scaleInProof_6 hBMemW hSV hNM subringMembership_2 hKW hUS hUD hUBound_4 G G' hJImpl
  obtain ⟨hG, hJumpIdentity⟩ := hJImpl
  have hErr_8 : MvPolynomialCoeffCondition_2 := subringMembership_120 hBallMembership_3
  have hErr_2 : PowerSeriesConstantCoeffCondition := hHW hBallMembership_3
  have hEval : NumberFieldDerivationCondition := hEE hVMemL
  have hHspanFinrankIdentity : EtaleCoordinatesFrameCurParData hspanFinrank := hPW hSE flatAlgebraMap
  obtain ⟨-, -, hCell_4, hErr_11, -, -, -, hErr_13, hDistIdentity_15, hErr_9, -⟩ := hAlgebraMapIdentity_8 G hG
  obtain ⟨-, -, hJump, -, -, -, -, -, hJump_3, hJump_4, -⟩ := hAlgebraMapIdentity_8 (jump G) hCell_4
  obtain ⟨-, -, -, hJump_5, -, -, -, hJump_2, hJump_6, -, -⟩ := hAlgebraMapIdentity_8 (jump (jump G)) hJump
  have hLiftEqBy_3 : Lift G G^[99 ^ 1] := by
    have h := hErr_13 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have SymplecticGroupSubDepCondition : Lift G^[99 ^ 1] G^[99 ^ 2] := hErr_13 1 2 (by norm_num)
  have hLiftIdentity_6 : Lift G^[99 ^ 2] G^[99 ^ 3] := hErr_13 2 3 (by norm_num)
  have le1Impl : ∀ b, G^[99 ^ 1] b ≤ G^[99 ^ 2] b := fun b => hErr_11 _ _ b b (by norm_num) le_rfl
  have hJumpIdentity_3 : ∀ b, G^[99 ^ 1] b ≤ jump G b := fun b => hDistIdentity_15 1 (by norm_num) b
  have hJumpIdentity_27 : ∀ b, G^[99 ^ 2] b ≤ jump G b := fun b => hDistIdentity_15 2 (by norm_num) b
  have hJumpIdentity_20 : ∀ b, G^[99 ^ 3] b ≤ jump G b := fun b => hDistIdentity_15 3 (by norm_num) b
  have hJumpIdentity_5 : ∀ b, G b ≤ jump G b := fun b => by
    have h := hDistIdentity_15 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have hJumpEqBy_3 : ClosedConditionDimCondition 1 G (jump G) := by
    have h := hErr_9 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have hJumpEqBy_4 : ClosedConditionDimCondition 1 (jump G) (jump (jump G)) := by
    have h := hJump_4 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have hJumpIdentity_34 : ∀ b, jump G b ≤ jump (jump G) b := fun b => by
    have h := hJump_3 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have hLiftEqBy_4 : Lift (jump (jump G)) (jump (jump G))^[99 ^ 1] := by
    have h := hJump_2 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have hLiftIdentity_4 : Lift (jump (jump G))^[99 ^ 1] (jump (jump G))^[99 ^ 2] := hJump_2 1 2 (by norm_num)
  have hLiftIdentity_13 : Lift (jump (jump G))^[99 ^ 2] (jump (jump G))^[99 ^ 3] := hJump_2 2 3 (by norm_num)
  have hJumpIdentity_29 : ∀ b, jump (jump G) b ≤ (jump (jump G))^[99 ^ 1] b := fun b => by
    have h := hJump_5 1 (99 ^ 1) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have hJumpIdentity_10 : ∀ b, jump (jump G) b ≤ (jump (jump G))^[99 ^ 2] b := fun b => by
    have h := hJump_5 1 (99 ^ 2) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have e3Impl : jump^[3] G = jump (jump (jump G)) := rfl
  have hJumpIdentity_36 : ∀ b, jump (jump (jump G)) b ≤ G' b := fun b => by
    have h := (hErr_9 3 2).2 b
    rw [e3Impl] at h
    exact h.trans (hJumpIdentity b)
  have hJumpIdentity_30 : ∀ b, (jump (jump G))^[99 ^ 2] b ≤ G' b := fun b => (hJump_6 2 (by norm_num) b).trans (hJumpIdentity_36 b)
  have hJumpIdentity_33 : ∀ b, (jump (jump G))^[99 ^ 3] b ≤ G' b := fun b => (hJump_6 3 (by norm_num) b).trans (hJumpIdentity_36 b)
  have hPowIdentity_596 : SubmonoidConditionRepCondition G^[99 ^ 1] := injectiveAlgebraMap_25 hVMemL G _ hLiftEqBy_3
  have hPowIdentity_437 : PowerSeriesCardCondition G^[99 ^ 1] := hFW hBallMembership_3 G _ hLiftEqBy_3
  have hPowIdentity_505 : CharZeroPowerSeriesCondition G^[99 ^ 1] := extInProof_4 G _ hLiftEqBy_3
  have hPowIdentity_766 : NumberFieldIntermediateField G^[99 ^ 1] := subringMembership_118 G _ hLiftEqBy_3
  have hPowEqConj : CharZeroDegreeLeCondition_3 G^[99 ^ 1] := subringMembership_117 conjInProof_3 G _ hLiftEqBy_3
  have hPowEqConj_2 : NumberFieldDegreeLeCondition_3 G^[99 ^ 1] := subringMembership_119 hVMemL conjInProof conjHpreimageSub hSEqRange G _ hLiftEqBy_3
  have hPowIdentity_835 : NumberFieldCardCarrierCondition_4 G^[99 ^ 1] := hNM hVMemL flatAlgebraMap hHspanFinrankIdentity G _ hLiftEqBy_3
  have hPowIdentity_700 : NumberFieldSizedCondition G^[99 ^ 2] := smoothCurve_4 hVMemL flatAlgebraMap _ _ SymplecticGroupSubDepCondition hPowIdentity_596
  have hPowIdentity_7 : NumberFieldPointsCondition G^[99 ^ 2] := cardInProof_125 hVMemL _ _ SymplecticGroupSubDepCondition hPowIdentity_596
  have hPowIdentity_509 : NumberFieldCardCarrierCondition_2 G^[99 ^ 2] := hNF hKr hAB flatAlgebraMap hAddOrderOfEqN hVMemL _ _ SymplecticGroupSubDepCondition hPowIdentity_596 hPowIdentity_505
  have hPowIdentity_761 : NumberFieldCardCarrierCondition_3 G^[99 ^ 2] :=
    scaleInProof_6 hpreimageSub conjHpreimageSub_3 hEval hECImpl conjHpreimageSub_4 hFE hBEImpl hBN hAddOrderOfEqN hBallMembership_3 hErr_8 hErr_2 _ _ SymplecticGroupSubDepCondition hPowIdentity_596 hPowIdentity_437
  have hPowEqHEval : ErrNumberFieldCondition_4 G^[99 ^ 2] := hBMemW hVMemL hEval conjHpreimageSub_2 _ _ SymplecticGroupSubDepCondition hPowIdentity_596
  have MatrixEncardCondition_2 : SubmonoidConditionRepCondition G^[99 ^ 2] := heightNonnegAddBound le1Impl hPowIdentity_596
  have hPowIdentity_478 : NumberFieldCardCarrierCondition G^[99 ^ 3] := subringMembership_116 hVMemL _ _ hLiftIdentity_6 MatrixEncardCondition_2 hPowIdentity_7
  have hJumpIdentity_32 : CharZeroMvPolynomialCondition_11 (jump G) := hIndepGt_3 hAlgebraMapIdentity_8 hBallMembership_3 hErr_8 G _ hJumpEqBy_3
  have hJumpIdentity_12 : SubmonoidConditionRepCondition (jump G) := heightNonnegAddBound hJumpIdentity_3 hPowIdentity_596
  have hJumpIdentity_16 : NumberFieldSizedCondition (jump G) := heightNonnegHeightLe hJumpIdentity_27 hPowIdentity_700
  have hJumpIdentity_15 : NumberFieldCardCarrierCondition_2 (jump G) := corollariesCurves_17 hJumpIdentity_27 hPowIdentity_509
  have hJumpIdentity_18 : NumberFieldCardCarrierCondition (jump G) := heightLeHeightNonneg_2 hJumpIdentity_20 hPowIdentity_478
  have hJumpIdentity_9 : NumberFieldCardCarrierCondition_3 (jump G) := heightLeHeightNonneg hJumpIdentity_27 hPowIdentity_761
  have hJumpIdentity_23 : NumberFieldCardCarrierCondition_5 (jump (jump G)) :=
    hSV hAlgebraMapIdentity_8 hVMemL hpreimageSub hEval hAddOrderOfEqN flatAlgebraMap mDifferentiableAt hGNotMemIdeal hBallMembership_3 hErr_8 conjHpreimageSub_2 _ _ hJumpEqBy_4 hJumpIdentity_12 hJumpIdentity_16 hJumpIdentity_15 hJumpIdentity_18 hJumpIdentity_9 hJumpIdentity_32
  have hJumpIdentity_13 : NumberFieldDegreeLeCondition (jump (jump G)) := hDW hAlgebraMapIdentity_8 hRE conjInProof_3 flatAlgebraMap _ _ hJumpEqBy_4 hJumpIdentity_12
  have hJumpIdentity_35 : SubmonoidConditionRepCondition (jump (jump G)) := heightNonnegAddBound hJumpIdentity_34 hJumpIdentity_12
  have hJumpIdentity_31 : NumberFieldSizedCondition (jump (jump G)) := heightNonnegHeightLe hJumpIdentity_34 hJumpIdentity_16
  have hJumpEqErrHcard : ErrNumberFieldCondition_4 (jump (jump G)) := errHcard_2 (fun b => (hJumpIdentity_27 b).trans (hJumpIdentity_34 b)) hPowEqHEval
  have hNormEqLtOfLeOfLt_3 : ∀ b, 0 < G^[99 ^ 1] b := fun b => by
    have h1 : G b ≤ G^[99 ^ 1] b := by
      have h := hErr_11 1 (99 ^ 1) b b (by norm_num) le_rfl
      rwa [Function.iterate_one] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hG.2 b)) h1
  have hJumpIdentity_11 : NumberFieldCardCarrierCondition_4 (jump (jump G)) :=
    mulLeMulOfNonnegRight_7 hNormEqLtOfLeOfLt_3 (fun b => (hJumpIdentity_3 b).trans (hJumpIdentity_34 b)) hPowIdentity_835
  have maxSubmodule : ErrNumberFieldCondition (jump (jump G))^[99 ^ 1] := hKW hVMemL flatAlgebraMap hpreimageSub _ _ hLiftEqBy_4 hJumpIdentity_35 hJumpIdentity_13 hJumpEqErrHcard hJumpIdentity_23 hJumpIdentity_11
  have TightValInvCornerData : ErrNumberFieldCondition_2 (jump (jump G))^[99 ^ 1] := subringMembership_2 hVMemL flatAlgebraMap _ _ hLiftEqBy_4 hJumpIdentity_35 hJumpIdentity_13 hJumpIdentity_31 hJumpEqErrHcard
  have hJumpIdentity_26 : ∀ b, G b ≤ (jump (jump G))^[99 ^ 1] b := fun b =>
    ((hJumpIdentity_5 b).trans (hJumpIdentity_34 b)).trans (hJumpIdentity_29 b)
  have hJumpIdentity_24 : ∀ b, G^[99 ^ 1] b ≤ (jump (jump G))^[99 ^ 1] b := fun b =>
    ((hJumpIdentity_3 b).trans (hJumpIdentity_34 b)).trans (hJumpIdentity_29 b)
  constructor
  · intro hCompInProof_9
    have US := hUS coeApply _ _ hLiftIdentity_4 TightValInvCornerData maxSubmodule (errMulLeMulOfNonnegRight hJumpIdentity_26 hCompInProof_9)
    exact ltOfLeOfLtMulLeMulOfNonnegRight hJumpIdentity_30 US
  · intro errInProof_17
    have hMaxSubmoduleIdentity := hUD hVMemL coeApply logHeightInProof_9 _ _ hLiftIdentity_4 (mulLeMulOfNonnegRight_8 hJumpIdentity_24 hPowIdentity_766) (corollariesCurves_26 hJumpIdentity_24 hPowEqConj_2) TightValInvCornerData maxSubmodule
      (errInProof_7 hJumpIdentity_26 errInProof_17)
    have hJumpIdentity_28 : ∀ b, G^[99 ^ 1] b ≤ (jump (jump G))^[99 ^ 2] b := fun b =>
      ((hJumpIdentity_3 b).trans (hJumpIdentity_34 b)).trans (hJumpIdentity_10 b)
    have LieFinrankCondition := hUBound_4 _ _ hLiftIdentity_13 (gcongrInProof_7 hJumpIdentity_28 hPowEqConj) hMaxSubmoduleIdentity
    exact ⟨corollariesCurves_20 hJumpIdentity_30 hMaxSubmoduleIdentity, corollariesCurves_28 hJumpIdentity_33 LieFinrankCondition⟩

end Corollaries.Curves
