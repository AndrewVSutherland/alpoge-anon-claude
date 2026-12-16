module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.ThetaNullHeights.SiegelMatrices.IsSymm
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition
public import P.ThetaIntegralModels.ThetaConstants.MatrixOpensCondition
public import P.ThetaIntegralModels.GenericSmoothness.ExpIdealCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial TrivSqZeroExt Complex Arithmetic.MatrixConditionSubmonoidSingleData

namespace DerivationMvPolynomialCondition_3

variable {g M : ℕ}

def subalgebraOpensDualNumber (p : opensInProof g) (t : arithmeticAbelianHeights_4 g → ℂ) : subalgebraOpens g →+* DualNumber ℂ where
  toFun F := inl (subalgebraInProof_12.valueImpl p F) + inr (subalgebraInProof_12.valueImpl p (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) t F))
  map_one' := by ext <;> simp
  map_mul' F G := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' F G := by ext <;> simp

theorem subalgebraIdentity_38 (p : opensInProof g) (t : arithmeticAbelianHeights_4 g → ℂ) (F : subalgebraOpens g) :
    (subalgebraOpensDualNumber p t F).fst = subalgebraInProof_12.valueImpl p F := by
  simp [subalgebraOpensDualNumber]

theorem subalgebraIdentity_27 (p : opensInProof g) (t : arithmeticAbelianHeights_4 g → ℂ) (F : subalgebraOpens g) :
    (subalgebraOpensDualNumber p t F).snd = subalgebraInProof_12.valueImpl p (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) t F) := by
  simp [subalgebraOpensDualNumber]

theorem subalgebraEqElim (p : opensInProof g) (c : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) :
    subalgebraInProof_12.valueImpl p (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M c)) =
      t.elim (expInProof M (matrixInProof_68 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * prodCexp {q.1.1, q.1.2} M (matrixInProof_68 p.1) 0 c := by
  rw [expInProof_5, Derivation.leibniz, subalgebraIdentity_5]
  cases t with
  | none =>
    rw [subalgebraEqZero, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show prodCexp 0 M (matrixInProof_68 p.1) 0 c = expInProof M (matrixInProof_68 p.1) c
    rw [expInProof, tsumCongrMultisetEq]
  | some q =>
    rw [subalgebraEqSubalgebraOpens, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * prodCexp (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixInProof_68 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * prodCexp (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixInProof_68 p.1) 0 c
    ring

end DerivationMvPolynomialCondition_3

open DerivationMvPolynomialCondition_3 in
public theorem arithmeticSubmoduleMatrix_10 : DerivationMvPolynomialCondition_3 := by
  classical
  rintro g M T τ κ hτ hκ ⟨E₀, distInProof_12⟩
  obtain ⟨p₀, hMatrixIdentity_251, hMatrixIdentity_253⟩ := matrixIdentity_48 hτ κ
  have hθ : ∀ c, subalgebraInProof_12.valueImpl p₀ (expInProof_5 M c) = κ * expInProof M τ c := fun c => by
    rw [← hMatrixIdentity_251, ← hMatrixIdentity_253]
    exact expEqMatrix M c p₀
  obtain ⟨hCone_29, ⟨α₀, hα₀⟩, ⟨f₀, hf₀⟩, hHWdefIdentity⟩ := T.cardBoundBGt τ hτ
  obtain ⟨k, _, _, -, -, hdvd⟩ := T.hConeNotMem_2 α₀
  have hAevalDistinct_4 : aeval (T.cone.elimValueValue T.hConeEquiv T.value τ) (T.ch k) ≠ 0 := by
    intro h0
    apply hα₀
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [h0]
  obtain ⟨n, -, hn⟩ := T.integerInProof_7 k
  have htrImpl : ∀ σ, ((expInProof_16 M σ).1 : subalgebraOpens g) = ∏ s, expInProof_5 M (σ s) := fun σ => by
    simp [expInProof_16]
  obtain ⟨polynomialInProof_3, hPolynomialMvPolynomial_12⟩ : ∃ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      P = ∑ σ, C (n σ) * ∏ s, X (Sum.inl (T.hConeEquiv.symm (σ s))) := ⟨_, rfl⟩
  have hPolynomialIdentity_43 : T.ρ polynomialInProof_3 = T.ρ (T.ch k) := by
    rw [hn, hPolynomialMvPolynomial_12, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, htrImpl, map_prod]
    congr 1
    · exact eq_intCast (T.ρ.comp C) (n σ)
    · exact Finset.prod_congr rfl fun s _ => by rw [T.hInlEqAlgebraMap, Equiv.apply_symm_apply]
  have hIccEqMemIcc : T.ch k - polynomialInProof_3 ∈ T.cone.I := by
    rw [← T.hRingHomEqCone, RingHom.mem_ker, map_sub, hPolynomialIdentity_43, sub_self]
  have coneInProof_46 : ∀ y : T.cone.θ ⊕ T.cone.η → ℂ, (∀ G ∈ T.cone.I, aeval y G = 0) →
      aeval y (T.ch k) = ∑ σ, (n σ : ℂ) * ∏ s, y (Sum.inl (T.hConeEquiv.symm (σ s))) := by
    intro y hy
    have h := hy _ hIccEqMemIcc
    rw [map_sub, sub_eq_zero] at h
    rw [h, hPolynomialMvPolynomial_12]
    simp
  have hS : (∑ σ, (n σ : ℂ) * ∏ s, expInProof M τ (σ s)) ≠ 0 := by
    rw [coneInProof_46 _ hCone_29] at hAevalDistinct_4
    simpa [Cone.elimValueValue, Cone.elimValue] using hAevalDistinct_4
  obtain ⟨h, isLocalInProof⟩ : ∃ h : subalgebraOpens g, h = ∑ σ, (n σ : subalgebraOpens g) * ∏ s, expInProof_5 M (σ s) := ⟨_, rfl⟩
  have hh : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) h = T.ρ (T.ch k) := by
    rw [hn, isLocalInProof, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, htrImpl]
  have hDegIdentity_2 : subalgebraInProof_12.valueImpl p₀ h =
      κ ^ Fintype.card (CharZeroDerivationRankGermData g 2) * ∑ σ, (n σ : ℂ) * ∏ s, expInProof M τ (σ s) := by
    rw [isLocalInProof, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hSubalgebraDistinct_2 : subalgebraInProof_12.valueImpl p₀ h ≠ 0 := by
    rw [hDegIdentity_2]
    exact mul_ne_zero (pow_ne_zero _ hκ) hS
  have hρ : ∀ G, ∃ (m : ℕ) (F : subalgebraOpens g), T.ρ G * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) h ^ m =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F := by
    intro G
    obtain ⟨m, F, -, hF⟩ := T.powMemI G k
    exact ⟨m, F, by rw [hh]; exact hF⟩
  obtain ⟨Φ₀, pointIsOfFinAddOrder⟩ := powIdentity_356 T.ρ h hρ (subalgebraInProof_12.valueImpl p₀).toRingHom
    (isUnit_iff_ne_zero.2 hSubalgebraDistinct_2)
  have hSubalgebraIdentity_23 : ∀ G F, T.ρ G = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F → Φ₀ G = subalgebraInProof_12.valueImpl p₀ F := by
    intro G F hG
    simpa using pointIsOfFinAddOrder G 0 F (by simpa using hG)
  let x : T.cone.θ ⊕ T.cone.η → ℂ := fun l => Φ₀ (X l)
  have hAddLeX : ∀ l, x l = Φ₀ (X l) := fun _ => rfl
  have hx : ∀ G, aeval x G = Φ₀ G := by
    intro G
    have h1 : (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom = Φ₀ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun
        (RingHom.ext_int (((aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom).comp C)
          (Φ₀.comp C)) z) (fun l => by simp [hAddLeX])
    exact RingHom.congr_fun h1 G
  have kInProof : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.hRingHomEqCone]
    exact hG
  have hxI : ∀ G ∈ T.cone.I, aeval x G = 0 := by
    intro G hG
    rw [hx, hSubalgebraIdentity_23 G 0 (by rw [kInProof G hG, map_zero]), map_zero]
  have hAlgebraMapIdentity_14 : ∀ a, x (Sum.inl a) = κ * expInProof M τ (T.hConeEquiv a) := fun a => by
    rw [hAddLeX, hSubalgebraIdentity_23 _ _ (T.hInlEqAlgebraMap a), hθ]
  have hAevalIdentity_98 : aeval x T.root = expInProof_7 M := by
    rw [hx, hSubalgebraIdentity_23 _ (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M))
      (by rw [T.hRootEqAlgebraMap, IsScalarTower.algebraMap_apply ℂ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)]), AlgHom.commutes]
    rfl
  have hxW : ∀ f, aeval x (T.cone.W f) = T.c * κ ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ (T.hConeEquivFrame f) := by
    intro f
    rw [hx, hSubalgebraIdentity_23 _ ((T.c : subalgebraOpens g) * subalgebraOpens_3 M (T.hConeEquivFrame f)) (by rw [T.hConeEqAlgebraMap, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show subalgebraInProof_12.valueImpl p₀ (subalgebraOpens_3 M (T.hConeEquivFrame f)) =
        p₀.1 none ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M (matrixInProof_68 p₀.1) (T.hConeEquivFrame f) from
      subalgebraOpensEqMatrix M (T.hConeEquivFrame f) p₀, hMatrixIdentity_251, hMatrixIdentity_253]
    ring
  have hxD : ∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * matrixDet_5 M τ E := by
    intro E
    rw [hx, hSubalgebraIdentity_23 _ ((T.c : subalgebraOpens g) * subalgebraOpens_4 M E) (by rw [T.hAlgebraMapIdentity, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show subalgebraInProof_12.valueImpl p₀ (subalgebraOpens_4 M E) =
        p₀.1 none ^ (g + 2) * matrixDet_5 M (matrixInProof_68 p₀.1) E from subalgebraOpensEqMatrixDet M E p₀,
      hMatrixIdentity_251, hMatrixIdentity_253]
    ring
  have hJ₀ : genFinsuppMembership M τ (T.hConeEquivFrame f₀) ≠ 0 := by
    intro h0
    apply hf₀
    rw [hHWdefIdentity f₀, h0, mul_zero]
  have hc : (T.c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 T.ofRealPosDef.ne'
  have monicInProof_36 : aeval x (T.cone.W f₀) ≠ 0 := by
    rw [hxW]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hJ₀
  have hFactorialIdentity : aeval x (T.D E₀) ≠ 0 := by
    rw [hxD]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) distInProof_12
  have hxk : aeval x (T.ch k) ≠ 0 := by
    rw [hx, hSubalgebraIdentity_23 _ h hh.symm]
    exact hSubalgebraDistinct_2
  have hN : aeval x (C (T.N₀ : ℤ) * T.ch k) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hxk
    simpa using T.hValuePos_11.ne'
  have hΔ : ∃ α, aeval x (T.cone.Δ α) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle : T.cone.I ⊔ Ideal.span (Set.range T.cone.Δ) ≤
        RingHom.ker (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine sup_le (fun G hG => RingHom.mem_ker.2 (hxI G hG)) (Ideal.span_le.2 ?_)
      rintro _ ⟨α, rfl⟩
      exact RingHom.mem_ker.2 (hno α)
    obtain ⟨m, hm⟩ := T.xMemIdeal k f₀ E₀
    have h0 := RingHom.mem_ker.1 (hle hm)
    rw [map_pow] at h0
    have h1 : aeval x (C (T.N₀ : ℤ) * T.ch k * T.D E₀ * T.cone.W f₀) = 0 := IsNilpotent.eq_zero ⟨m, h0⟩
    exact (mul_ne_zero (mul_ne_zero hN hFactorialIdentity) monicInProof_36) (by simpa only [map_mul] using h1)
  have hSpanGtWithLp : ∀ t : arithmeticAbelianHeights_4 g, ∃ V : T.cone.θ ⊕ T.cone.η → ℂ, ConeFintypeDecEqLabelData.EqnCondition T.cone x V ∧
      ∀ a, V (Sum.inl a) = subalgebraInProof_12.valueImpl p₀
        (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M (T.hConeEquiv a))) := by
    intro t
    have hu : IsUnit (subalgebraOpensDualNumber p₀ (Pi.single t 1) h) := by
      rw [isUnit_iff_isUnit_fst, subalgebraIdentity_38]
      exact isUnit_iff_ne_zero.2 hSubalgebraDistinct_2
    obtain ⟨Φ, hΦ⟩ := powIdentity_356 T.ρ h hρ (subalgebraOpensDualNumber p₀ (Pi.single t 1)) hu
    have hfst : ∀ G, (Φ G).fst = Φ₀ G := by
      intro G
      obtain ⟨m, F, hF⟩ := hρ G
      have h1 := congrArg TrivSqZeroExt.fst (hΦ G m F hF)
      have h2 := pointIsOfFinAddOrder G m F hF
      rw [fst_mul, fst_pow, subalgebraIdentity_38, subalgebraIdentity_38] at h1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      exact mul_right_cancel₀ (pow_ne_zero m hSubalgebraDistinct_2) (h1.trans h2.symm)
    let V : T.cone.θ ⊕ T.cone.η → ℂ := fun l => (Φ (X l)).snd
    have hInlIdentity_29 : ∀ G, Φ G = inl (aeval x G) + inr (∑ l, V l * aeval x (pderiv l G)) := by
      intro G
      rw [← aevalEqTrivSqZeroExt]
      have h1 : (aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom = Φ := by
        refine MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
          (((aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom).comp C) (Φ.comp C)) z)
          (fun l => ?_)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        ext
        · simp [hAddLeX, hfst]
        · simp [V]
      exact (RingHom.congr_fun h1 G).symm
    refine ⟨V, ?_, fun a => ?_⟩
    · intro G hG
      have h1 := hΦ G 0 0 (by rw [kInProof G hG, zero_mul, map_zero])
      rw [pow_zero, mul_one, map_zero, hInlIdentity_29] at h1
      simpa using congrArg TrivSqZeroExt.snd h1
    · have h1 := hΦ (X (Sum.inl a)) 0 _ (by rw [pow_zero, mul_one]; exact T.hInlEqAlgebraMap a)
      rw [pow_zero, mul_one] at h1
      rw [show V (Sum.inl a) = (Φ (X (Sum.inl a))).snd from rfl, h1, subalgebraIdentity_27]
  choose V hTendstoIdentity coneInProof_52 using hSpanGtWithLp
  let φ : Option (arithmeticAbelianHeights g) → T.cone.θ ⊕ T.cone.η := fun s => Sum.inl (T.hConeEquiv.symm (T.hConeEquivFrame f₀ s))
  let A : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ := Matrix.of fun s t => V t (φ s)
  have hA : A.det ≠ 0 := by
    have h1 : A.det = subalgebraInProof_12.valueImpl p₀ (subalgebraInProof_12.matrixDependent fun s => expInProof_5 M (T.hConeEquivFrame f₀ s)) := by
      rw [subalgebraInProof_12.matrixDependent, AlgHom.map_det]
      congr 1
      ext s t
      simp [A, φ, coneInProof_52]
    have h2 := subalgebraOpensEqMatrix M (T.hConeEquivFrame f₀) p₀
    change subalgebraInProof_12.valueImpl p₀ (subalgebraOpens_3 M (T.hConeEquivFrame f₀)) = _ at h2
    rw [hMatrixIdentity_251, hMatrixIdentity_253, subalgebraOpens_3, subalgebraOpens_5, map_smul, map_mul] at h2
    rw [h1]
    intro h0
    rw [h0, mul_zero, smul_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hκ) hJ₀ h2.symm
  have dependsOnInProof_14 : T.cone.W f₀ ∉ T.cone.I := fun hmem => monicInProof_36 (hxI _ hmem)
  let frameInProof := T.partDerivative T.N₀ dvd_rfl k f₀ dependsOnInProof_14
  refine ⟨x, hxI, hAlgebraMapIdentity_14, hAevalIdentity_98, hxW, hxD, hΔ, fun v hvImpl => ?_⟩
  let y : Option (arithmeticAbelianHeights g) → ℂ := fun s => v (φ s)
  let cf : Option (arithmeticAbelianHeights g) → ℂ := Matrix.mulVec A⁻¹ y
  let w : T.cone.θ ⊕ T.cone.η → ℂ := fun l => v l - ∑ t, cf t * V t l
  have hw : ConeFintypeDecEqLabelData.EqnCondition T.cone x w := by
    intro G hG
    have h1 : ∑ l, w l * aeval x (pderiv l G) =
        ∑ l, v l * aeval x (pderiv l G) - ∑ t, cf t * ∑ l, V t l * aeval x (pderiv l G) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hvImpl G hG]
    simp [hTendstoIdentity _ G hG]
  have hasCompactSupportInProof_5 : Matrix.mulVec A cf = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  have hPowIdentity_44 : ∀ s, w (φ s) = 0 := by
    intro s
    have h2 := congrFun hasCompactSupportInProof_5 s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at h2
    show v (φ s) - _ = 0
    rw [sub_eq_zero, show v (φ s) = y s from rfl, ← h2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hw0 := vEqZero_21 x w hxI hw (C (T.N₀ : ℤ) * T.ch k) (T.cone.W f₀) hN monicInProof_36 φ frameInProof hPowIdentity_44
  have hv' : ∀ l, v l = ∑ t, cf t * V t l := fun l => sub_eq_zero.1 (congrFun hw0 l)
  refine ⟨cf none / κ, ∑ q, (cf (some q) * κ * (2 * Real.pi * I) / 2) • matrixInProof_67 q,
    isSymmInProof_16 _, fun a => ?_⟩
  have hsum := sumIdentity_328 (fun q => cf (some q) * κ * (2 * Real.pi * I))
    (fun j k => prodCexp {j, k} M τ 0 (T.hConeEquiv a)) (fun j k => by rw [Multiset.pair_comm])
  rw [hsum, hv', Fintype.sum_option, hAlgebraMapIdentity_14]
  simp only [coneInProof_52, subalgebraEqElim, Option.elim_none, Option.elim_some, hMatrixIdentity_251, hMatrixIdentity_253]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic.AbelianHeights.ThetaNullHeight
