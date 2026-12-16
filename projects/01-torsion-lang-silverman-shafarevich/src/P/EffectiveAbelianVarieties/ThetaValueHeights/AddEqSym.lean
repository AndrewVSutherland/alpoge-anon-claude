import P.EffectiveAbelianVarieties.ThetaValueHeights.InlIdentityGt
import P.EffectiveAbelianVarieties.ThetaValueHeights.CoverIdentity
import P.EffectiveAbelianVarieties.ThetaValueHeights.VIdentity
import P.EffectiveAbelianVarieties.ThetaValueHeights.Continuous
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.MvPolynomialIdentity
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.SpaceNeZero

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory

open private hfMulApply from P.EffectiveAbelianVarieties.AbelianVarietyEncoding.MvPolynomialIdentity

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {u : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))}

private theorem mulVecNegAbelGt {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : OpensDifferentiableAtToMulData Ω r F) :
    OpensDifferentiableAtToMulData Ω r fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  have hc (x : Fin g → ℝ) : ofRealIdentity (-x) = -ofRealIdentity x := funext fun i => by simp [ofRealIdentity]
  have hp : mapsToIdentity Ω (-a) = -mapsToIdentity Ω a := by simp [mapsToIdentity, hc, Matrix.mulVec_neg, add_comm]
  show F (-a) = _
  rw [e (-a), hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem oneGt_8 {Ω : Matrix (Fin g) (Fin g) ℂ} : OpensDifferentiableAtToMulData Ω 0 fun _ => 1 :=
  ⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩

private theorem powApplyMulPow {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : OpensDifferentiableAtToMulData Ω r F) (n : ℕ) :
    OpensDifferentiableAtToMulData Ω (n * r) fun a => F a ^ n := by
  induction n with
  | zero => simpa using oneGt_8
  | succ n ih =>
    convert hfMulApply ih hF using 1
    · push_cast
      ring
    · funext a
      simp [pow_succ]

theorem subalgebraBallGt (Z : MatrixLinearCoverActionData c u k) (i : ElimCarrier g m) : OpensDifferentiableAtToMulData Z.Ω 256 fun a => valuationLtOne_7 Z a i := by
  rcases i with ⟨p, q⟩ | b
  · have h1 (j : Fin m) := Z.subalgebraBall j
    have h2 (j : Fin m) := mulVecNegAbelGt (Z.subalgebraBall j)
    have hp (i : Fin 4 → Fin m) : OpensDifferentiableAtToMulData Z.Ω 4 fun a => Z.infinitePlaceEqZero i a := by
      have := hfMulApply (hfMulApply (h1 (i 0)) (h2 (i 1))) (hfMulApply (h1 (i 2)) (h2 (i 3)))
      norm_num at this
      exact this
    have := hfMulApply (hp p) (powApplyMulPow (hp q) 63)
    norm_num at this
    exact this
  · exact inlIdentityGt Z.pNeEval b

theorem addEqSym_8 (Z : MatrixLinearCoverActionData c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (a : V (Fin g)) :
    valuationLtOne_7 Z (a + l) = ex (256 * sym a l) • valuationLtOne_7 Z a := by
  obtain ⟨l', rfl⟩ := Z.kernel l hl
  funext i
  rcases i with ⟨p, q⟩ | b
  · simp only [valuationLtOne_7, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, addEqSym_7 Z hl, mul_pow, ← mulEqPow_10]
    rw [show ((63 : ℕ) : ℂ) * (4 * (sym a (weierstrassPIdentity l') : ℂ)) = 252 * sym a (weierstrassPIdentity l') by push_cast; ring]
    rw [show (256 : ℂ) * sym a (weierstrassPIdentity l') = 4 * sym a (weierstrassPIdentity l') + 252 * sym a (weierstrassPIdentity l') by ring, addEqMul_2]
    ring
  · exact congrFun (inlIdentityEqSym_2 Z.pNeEval a l') b

theorem inlNeZero_2 (Z : MatrixLinearCoverActionData c u k) (a : V (Fin g)) : ∃ p, valuationLtOne_7 Z a (.inl p) ≠ 0 := by
  obtain ⟨i, hi⟩ := valueNeZero_249 Z a
  exact ⟨(i, i), by simpa [valuationLtOne_7] using hi⟩

theorem coverIdentity_6 (Z : MatrixLinearCoverActionData c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ p, valuationLtOne_7 Z a (.inl p) = μ * valuationLtOne_7 Z b (.inl p)) : Z.cover a = Z.cover b := by
  obtain ⟨J, hJImpl⟩ := valueNeZero_249 Z b
  have hInrEqEval : Z.infinitePlaceEqZero J a ≠ 0 := by
    intro z
    obtain ⟨I, hI⟩ := valueNeZero_249 Z a
    have e₁ := h (J, J)
    have e₂ := h (I, I)
    simp only [valuationLtOne_7, Sum.elim_inl, z, zero_mul] at e₁ e₂
    have μ₀ : μ = 0 := by
      rcases mul_eq_zero.1 e₁.symm with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 (mul_eq_zero.1 h' |>.resolve_left hJImpl)) hJImpl
    rw [μ₀, zero_mul] at e₂
    exact hI (by simpa using e₂)
  refine coverIdentity_3 Z (μ := μ * Z.infinitePlaceEqZero J b ^ 63 / Z.infinitePlaceEqZero J a ^ 63) fun I => ?_
  have e := h (I, J)
  simp only [valuationLtOne_7, Sum.elim_inl] at e
  field_simp
  linear_combination e

theorem inlDistinct (Z : MatrixLinearCoverActionData c u k) {φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ (Pt A (e.comp (algebraMap K AlgebraicNumbers)))}
    (mor : ∀ σ P, (φ σ P).xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    {a a' : V (Fin g)} (h : φ ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 hσ⟩ (Z.cover a) = Z.cover a') :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, σ (valuationLtOne_7 Z a (.inl p)) = μ * valuationLtOne_7 Z a' (.inl p) := by
  have atTopAlgebraMap {x x'} (h : φ ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 hσ⟩ (Z.cover x) = Z.cover x') : Z.MatrixAlgCondition σ x x' :=
    (congrArg Pt.xIdentity_2 h).symm.trans (mor _ _)
  have hn : φ ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 hσ⟩ (Z.cover (-a)) = Z.cover (-a') := by rw [map_neg, map_neg, h, map_neg]
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := wNeForm Z (atTopAlgebraMap h)
  obtain ⟨κ', hHy_4, hκ'⟩ := wNeForm Z (atTopAlgebraMap hn)
  refine ⟨(κ * κ') ^ 128, pow_ne_zero _ (mul_ne_zero infinitePlaceInProof hHy_4), fun p => ?_⟩
  simp only [valuationLtOne_7, Sum.elim_inl, MatrixLinearCoverActionData.infinitePlaceEqZero, map_mul, map_pow, hκ, hκ']
  ring

theorem addEqSym (Z : MatrixLinearCoverActionData c u k)
    {φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ (Pt A (e.comp (algebraMap K AlgebraicNumbers)))} (ga : subgroupInProof_3.J.ValuationMvPolynomialCondition Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ w : V (Fin g) → toLexInProof (Fin g) 4 → ℂ, Continuous w ∧
      (∀ l, Z.cover l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a) ∧
      ∀ a a', φ ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 hσ⟩ (Z.cover a) = Z.cover a' →
        ∃ c : ℂ, (fun b => σ (inlIdentity 4 Z.Ω (4 • a) b)) = c • w (4 • a') := by
  classical
  set τ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) := ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 hσ⟩ with hτ
  have pre (a' : V (Fin g)) : ∃ a, φ τ (Z.cover a) = Z.cover a' := by
    obtain ⟨a, _, h⟩ := (subgroupInProof_3.J.MatrixFrameConeData.memRangeIdentity ga hσ a').2
    exact ⟨a, h⟩
  choose a₀ ha₀ using pre
  choose μ hμ₀ hμ using fun a' => inlDistinct Z mor hσ (ha₀ a')
  let J : V (Fin g) → ElimCarrier g m → ℂ := fun a' i => (μ a')⁻¹ * σ (valuationLtOne_7 Z (a₀ a') i)
  have hInlIdentity_54 (a' p) : J a' (.inl p) = valuationLtOne_7 Z a' (.inl p) := by
    simp only [J, hμ, ← mul_assoc, inv_mul_cancel₀ (hμ₀ a'), one_mul]
  have gen (a a') (h : φ τ (Z.cover a) = Z.cover a') : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, σ (valuationLtOne_7 Z a i) = ν * J a' i := by
    have hl : Z.cover (a - a₀ a') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact subgroupInProof_3.J.MatrixFrameConeData.inj τ (h.trans (ha₀ a').symm)
    refine ⟨σ (ex (256 * sym (a₀ a') (a - a₀ a'))) * μ a', mul_ne_zero ((map_ne_zero σ).2 (valueNeZero_7 _)) (hμ₀ a'),
      fun i => ?_⟩
    have e := congrFun (addEqSym_8 Z hl (a₀ a')) i
    rw [show a₀ a' + (a - a₀ a') = a by abel, Pi.smul_apply, smul_eq_mul] at e
    simp only [J, e, map_mul]
    field_simp [hμ₀ a']
  have hCoverEqSym (l) (hl : Z.cover l = 0) (a') : J (a' + l) = ex (256 * sym a' l) • J a' := by
    have h : φ τ (Z.cover (a₀ (a' + l))) = Z.cover a' := by rw [ha₀, map_add, hl, add_zero]
    obtain ⟨ν, -, hν⟩ := gen _ _ h
    have e₁ (i) : J (a' + l) i = ((μ (a' + l))⁻¹ * ν) * J a' i := by
      change (μ (a' + l))⁻¹ * σ (valuationLtOne_7 Z (a₀ (a' + l)) i) = _
      rw [hν]
      ring
    obtain ⟨p, hp⟩ := inlNeZero_2 Z a'
    have e₂ := e₁ (.inl p)
    rw [hInlIdentity_54, hInlIdentity_54, congrFun (addEqSym_8 Z hl a') (.inl p), Pi.smul_apply, smul_eq_mul] at e₂
    have e₃ : (μ (a' + l))⁻¹ * ν = ex (256 * sym a' l) := (mul_right_cancel₀ hp e₂).symm
    funext i
    rw [e₁, e₃]
    rfl
  let S : Set (ElimCarrier g m → ℂ) := ⋂ (P : MvPolynomial (ElimCarrier g m) ℂ)
    (_ : ∀ a (c : ℂ), MvPolynomial.eval (c • valuationLtOne_7 Z a) P = 0), {v | MvPolynomial.eval v (P.map (σ : ℂ →+* ℂ)) = 0}
  have ev (y : ElimCarrier g m → ℂ) (P : MvPolynomial (ElimCarrier g m) ℂ) :
      MvPolynomial.eval (fun i => σ (y i)) (P.map (σ : ℂ →+* ℂ)) = σ (MvPolynomial.eval y P) :=
    (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y P).symm
  have hToSubringIff (v) : v ∈ S ↔ ∃ (x : V (Fin g)) (d : ℂ), v = fun i => σ (d * valuationLtOne_7 Z x i) := by
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hvImpl
      by_cases v₀ : v = 0
      · exact ⟨0, 0, by rw [v₀]; funext i; simp⟩
      have y₀ : (fun i => σ.symm (v i)) ≠ 0 := fun z => v₀ (funext fun i => by
        simpa using congrArg σ (congrFun z i))
      obtain ⟨x, d, hx⟩ := vIdentity_31 Z (fun l hl a => addEqSym_8 Z hl a) (subalgebraBallGt Z)
        (fun a z => (inlNeZero_2 Z a).elim fun p hp => hp (congrFun z p)) y₀ fun P hP => by
          have e := ev (fun i => σ.symm (v i)) P
          simp only [RingEquiv.apply_symm_apply] at e
          rw [hvImpl P hP] at e
          exact (map_eq_zero_iff _ σ.injective).1 e.symm
      refine ⟨x, d, funext fun i => ?_⟩
      have := congrArg σ (congrFun hx i)
      simpa using this
    · rintro ⟨x, d, rfl⟩ P hP
      rw [show (fun i => σ (d * valuationLtOne_7 Z x i)) = fun i => σ ((d • valuationLtOne_7 Z x) i) from rfl, ev, hP, map_zero]
  have closed : IsClosed S := isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  let G : V (Fin g) → ((Fin 4 → Fin m) × (Fin 4 → Fin m)) → ℂ := fun a' p => valuationLtOne_7 Z a' (.inl p)
  let W : V (Fin g) → toLexInProof (Fin g) 4 → ℂ := fun a' b => J a' (.inr b)
  have elim (a') : Sum.elim (G a') (W a') = J a' := funext fun i => by
    rcases i with p | b
    · exact (hInlIdentity_54 a' p).symm
    · rfl
  have cont : Continuous W := by
    refine continuousInProof_39 closed (fun v hvImpl d => ?_) (continuous_pi fun p => (subalgebraBallGt Z (.inl p)).continuousInProof)
      (fun a' => ?_) (fun v hvImpl z => ?_) (fun a' v hvImpl => ?_)
    · obtain ⟨x, d', rfl⟩ := (hToSubringIff v).1 hvImpl
      exact (hToSubringIff _).2 ⟨x, σ.symm d * d', funext fun i => by simp [mul_assoc]⟩
    · rw [elim, hToSubringIff]
      exact ⟨a₀ a', σ.symm (μ a')⁻¹, funext fun i => by simp [J]⟩
    · obtain ⟨x, d, rfl⟩ := (hToSubringIff v).1 hvImpl
      obtain ⟨p, hp⟩ := inlNeZero_2 Z x
      have : d = 0 := by
        have := z p
        simp only [map_mul, mul_eq_zero, map_eq_zero_iff _ σ.injective] at this
        exact this.resolve_right hp
      funext i
      simp [this]
    · obtain ⟨x, d, hx⟩ := (hToSubringIff _).1 hvImpl
      obtain ⟨x', hx'⟩ := ga.mem τ x
      obtain ⟨κ, infinitePlaceInProof, hκ⟩ := inlDistinct Z mor hσ hx'.symm
      have statement_eq_proof_type : Z.cover a' = Z.cover x' := coverIdentity_6 Z (μ := σ d * κ) fun p => by
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hκ] at this
        rw [this]
        ring
      obtain ⟨ν, -, hν⟩ := gen x a' (hx'.symm.trans statement_eq_proof_type.symm)
      have one : σ d * ν = 1 := by
        obtain ⟨p, hp⟩ := inlNeZero_2 Z a'
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hν, hInlIdentity_54] at this
        exact mul_right_cancel₀ hp (by linear_combination this.symm)
      funext b
      have := congrFun hx (.inr b)
      simp only [Sum.elim_inr, map_mul, hν] at this
      rw [this, ← mul_assoc, one, one_mul]
  refine ⟨fun x => W ((4 : ℝ)⁻¹ • x), cont.comp (continuous_const_smul _), fun l hl a => ?_, fun a a' h => ?_⟩
  · have e : (4 : ℝ)⁻¹ • (a + 4 • l) = (4 : ℝ)⁻¹ • a + l := by
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have s : (256 : ℂ) * sym ((4 : ℝ)⁻¹ • a) l = 16 * sym a (4 • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, symIdentity_21, symIdentity_20]
      push_cast
      ring
    funext b
    simp only [W, e, hCoverEqSym l hl, Pi.smul_apply, smul_eq_mul, s]
  · obtain ⟨ν, -, hν⟩ := gen a a' h
    refine ⟨ν, funext fun b => ?_⟩
    have e : (4 : ℝ)⁻¹ • (4 • a') = a' := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, W, e]
    exact hν (.inr b)

end ExplicitAbelianVarieties.ThetaHeights.RealCondition_3
