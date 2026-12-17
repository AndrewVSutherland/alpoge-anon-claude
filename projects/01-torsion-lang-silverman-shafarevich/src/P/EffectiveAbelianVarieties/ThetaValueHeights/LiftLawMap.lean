import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ComplexUniformization.FEqZero
import P.EffectiveAbelianVarieties.TraceHeightBounds.EvalEqZero2
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField CategoryTheory AlgebraicGeometry SubgroupRingAutMatrixActionData MvPolynomial
open scoped Pointwise

namespace RingHomOpensCondition

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (ZmultiplesCarrier (Fin g))} {q : ℕ}

theorem differentiableConst : ActionCondition Ω L 0 1 :=
  ⟨⟨fun _ => 1, differentiable_const 1, fun a => by simp [ex]⟩, fun l _ => funext fun x => by simp [algebraicIndependentEqZero, ex]⟩

theorem cardGtProd_2 {β : Type} (s : Finset β) {f : β → V (Fin g) → ℂ} (h : ∀ b, ActionCondition Ω L q (f b)) :
    ActionCondition Ω L (s.card * q) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (differentiableConst : ActionCondition Ω L 0 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact (h b).mul ih

end RingHomOpensCondition

open RingHomOpensCondition in
theorem liftLawMap : RealCondition_4 → RingHomOpensCondition := by
  intro lift K _ A e m c U t u hu k Z X α P a law param dense r r₀ hr F hF zero
  obtain ⟨rat, nz, -⟩ := lift K A e m c U t u hu k Z X law
  obtain ⟨s, rfl⟩ := hr
  classical
  have s₀ : s ≠ 0 := by rintro rfl; exact r₀ rfl
  let evalEqZero_3 : Option (Fin (s ^ 2) → Fin 4 → Fin m) → V (Fin (dim A)) → ℂ :=
    fun o => o.elim F fun μ => ∏ j, Z.infinitePlaceEqZero (μ j)
  have mulIdentity_554 (μ : Fin (s ^ 2) → Fin 4 → Fin m) (x) : evalEqZero_3 (some μ) x = ∏ j, Z.infinitePlaceEqZero (μ j) x :=
    Finset.prod_apply ..
  have hfam (o) : ActionCondition X.Ω X.lattice ((s + s) ^ 2) (evalEqZero_3 o) := by
    cases o with
    | none => exact hF
    | some μ =>
      have := cardGtProd_2 Finset.univ fun j => rat.form (μ j)
      rwa [Finset.card_univ, Fintype.card_fin, show s ^ 2 * 2 ^ 2 = (s + s) ^ 2 by ring] at this
  choose h hd he using fun o => (hfam o).1
  obtain ⟨E, E₀, value⟩ : ∃ E : V (Fin (dim A)) → ℂ, (∀ x, E x ≠ 0) ∧ ∀ o x, evalEqZero_3 o x = E x * h o (mapsToIdentity X.Ω x) :=
    ⟨fun x => ex ((((s + s) ^ 2 : ℕ) : ℝ) * (ofRealIdentity x.1 ⬝ᵥ mapsToIdentity X.Ω x)), fun x => valueNeZero_7 _, he⟩
  obtain ⟨R, hR⟩ := X.pNeEval.algebraMapEqAeval
  have hCover (w) : ∃ μ, h (some μ) w ≠ 0 := by
    obtain ⟨x, rfl⟩ : ∃ x, mapsToIdentity X.Ω x = w := ⟨R.symm w, by rw [← hR]; exact R.apply_symm_apply w⟩
    obtain ⟨i, hi⟩ := nz x
    refine ⟨fun _ => i, fun h0 => hi ?_⟩
    have := value (some fun _ => i) x
    rw [h0, mul_zero, mulIdentity_554, Finset.prod_const, Finset.card_univ] at this
    exact (pow_eq_zero_iff (by simp [s₀])).1 this
  let W := (Z.linear.toLinearEquiv' (Z.linear.invertibleOfIsUnitDet Z.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have cover (x) : Z.cover x = u (W (mapsToIdentity X.Ω x)) := by
    rw [Z.baseIdentity, law.period]
    rfl
  have T1 : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ j, eval (fun μ => h (some μ) (mapsToIdentity X.Ω (a j))) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 := by
    intro Q d hQ hz w
    have key := evalEqZero_49 (A := ThetaConstants.repEqZero.comapIffValuation A) (P := P) ⟨hu.1, hu.2, hu.3, hu.4⟩ (e.comp (algebraMap K AlgebraicNumbers))
      (f := fun v μ => h (some μ) (W.symm v)) (differentiable_pi.2 fun μ => (hd (some μ)).comp W.symm.differentiable)
      (fun v h0 => (hCover (W.symm v)).elim fun μ hμ => hμ (congrFun h0 μ)) (fun τ v hτ hp b c' => ?_) dense
      (z := fun j => W (mapsToIdentity X.Ω (a j))) (fun j => (congrArg Pt.xIdentity_2 (cover (a j))).symm.trans (param j)) hQ
      (fun j => by simpa using hz j) (W w)
    · simpa using key
    · obtain ⟨x, hx⟩ : ∃ x, W (mapsToIdentity X.Ω x) = v := ⟨R.symm (W.symm v), by rw [← hR, R.apply_symm_apply, W.apply_symm_apply]⟩
      subst hx
      simp only [W.symm_apply_apply]
      have hRingHomIdentity_5 : (τ : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) = e.comp (algebraMap K AlgebraicNumbers) := RingHom.ext hτ
      have hSpecMapEqCover_2 : specMapImpl (τ : ℂ →+* ℂ) ≫ (Z.cover x).xIdentity_2 = (Z.cover x).xIdentity_2 := by rw [cover]; exact hp
      have hSpecMapEqCover : specMapImpl (τ : ℂ →+* ℂ) ≫ (Z.cover (-x)).xIdentity_2 = (Z.cover (-x)).xIdentity_2 := by
        have h1 : Pt.map A (τ : ℂ →+* ℂ) hRingHomIdentity_5 (Z.cover x) = Z.cover x := Pt.ext hSpecMapEqCover_2
        rw [map_neg]
        exact congrArg Pt.xIdentity_2 ((map_neg _ _).trans (congrArg Neg.neg h1))
      let co : ChartsAndUniformization.OverSpecOpensData A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
      have scale (y) (hy : specMapImpl (τ : ℂ →+* ℂ) ≫ (Z.cover y).xIdentity_2 = (Z.cover y).xIdentity_2) :
          ∃ l : ℂ, l ≠ 0 ∧ ∀ i, τ (Z.form i y) = l * Z.form i y := by
        have h1 := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map co (τ : ℂ →+* ℂ) (Z.valueIdentity y)
        rw [hy] at h1
        obtain ⟨l, hl⟩ := (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul co (Z.valueIdentity y)).1 h1
        exact ⟨l, l.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hl i⟩
      obtain ⟨l₁, hScale_11, hl₁⟩ := scale x hSpecMapEqCover_2
      obtain ⟨l₂, hScale_12, hl₂⟩ := scale (-x) hSpecMapEqCover
      have hCover_4 (μ : Fin (s ^ 2) → Fin 4 → Fin m) :
          τ (evalEqZero_3 (some μ) x) = ((l₁ * l₂) ^ 2) ^ (s ^ 2) * evalEqZero_3 (some μ) x := by
        have hPowIdentity_601 (i : Fin 4 → Fin m) : τ (Z.infinitePlaceEqZero i x) = (l₁ * l₂) ^ 2 * Z.infinitePlaceEqZero i x := by
          simp only [MatrixLinearCoverActionData.infinitePlaceEqZero, map_mul, hl₁, hl₂]
          ring
        rw [mulIdentity_554, map_prod, Finset.prod_congr rfl fun j _ => hPowIdentity_601 (μ j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hh (μ : Fin (s ^ 2) → Fin 4 → Fin m) : h (some μ) (mapsToIdentity X.Ω x) = (E x)⁻¹ * evalEqZero_3 (some μ) x := by
        rw [value, inv_mul_cancel_left₀ (E₀ x)]
      rw [hh, hh, mul_div_mul_left _ _ (inv_ne_zero (E₀ x)), map_div₀, hCover_4, hCover_4,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero hScale_11 hScale_12)))]
  have transfer : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ w, h none w = 0 → eval (fun μ => h (some μ) w) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 :=
    fun Q d hQ H => T1 Q d hQ fun j => H _ (by
      have := value none (a j)
      rw [show evalEqZero_3 none (a j) = F (a j) from rfl, zero (a j) ⟨j, rfl⟩] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (E₀ _))
  have cMFieldProperties_8 (x : V (Fin (dim A))) (l : (Fin (dim A) → ℤ) × (Fin (dim A) → ℤ)) :
      ∃ c : ℂ, (fun o => h o (mapsToIdentity X.Ω (x + (k : ℝ) • weierstrassPIdentity l))) = c • fun o => h o (mapsToIdentity X.Ω x) := by
    have mem : k • zmultiplesCarrier l ∈ X.lattice := X.exponent _ (submoduleMembership_12 l)
    have hreImpl : existsEncArr (k • zmultiplesCarrier l) = (k : ℝ) • weierstrassPIdentity l := by rw [actionEq, zmultiplesCarrierIdentity]
    refine ⟨(E (x + (k : ℝ) • weierstrassPIdentity l))⁻¹ *
      (ex ((((((s + s) ^ 2 : ℕ) : ℝ) * sym ((k : ℝ) • weierstrassPIdentity l) x : ℝ) : ℂ)))⁻¹ * E x, funext fun o => ?_⟩
    have t := congrFun ((hfam o).2 _ mem) x
    rw [hreImpl, algebraicIndependentEqZero] at t
    rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ (E₀ (x + (k : ℝ) • weierstrassPIdentity l)) (h o _), ← value,
      ← inv_mul_cancel_left₀ (valueNeZero_7 _) (evalEqZero_3 o _), t, value]
    push_cast
    ring
  obtain ⟨K₀, hK₀, hDim_21⟩ := ChartsAndUniformization.isCompactEqAdd (n := Fin (dim A))
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ w ∈ Set.univ, ∃ y ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, (fun o => h o w) = c • fun o => h o y) ∧
        ∀ _ : Unit, ∃ c : ℂ, periodPair 2 X.Ω w = c • periodPair 2 X.Ω y := by
    refine ⟨R '' ((k : ℝ) • K₀), (hK₀.smul (k : ℝ)).image R.continuous, Set.subset_univ _, fun w _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective w
    obtain ⟨y, hy, l, hl⟩ := hDim_21 ((k : ℝ)⁻¹ • x)
    have hx : x = (k : ℝ) • y + (k : ℝ) • weierstrassPIdentity l := by rw [← smul_add, ← hl, smul_inv_smul₀ k₀]
    have submoduleSpanInProof_52 : (k : ℝ) • weierstrassPIdentity l = weierstrassPIdentity ((k : ℤ) • l) := by ext i <;> simp [weierstrassPIdentity]
    refine ⟨R ((k : ℝ) • y), ⟨_, Set.smul_mem_smul_set hy, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hx, hR]
      exact cMFieldProperties_8 _ l
    · rw [hx, submoduleSpanInProof_52, hR]
      exact ⟨_, by rw [inlIdentityIdentity_7 X.pNeEval, X.pNeEval.inlIdentityEqSym even_two, X.pNeEval.inlIdentityEqPow, smul_smul, smul_smul]⟩
  have analyticAtGt_6 : AnalyticOnNhd ℂ (periodPair 2 X.Ω) Set.univ := analyticOnNhdGt (Ω := fun _ => X.Ω) (z := fun z => z) isOpen_univ
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => X.pNeEval) 2
  have addSubgroupNeZero_2 (w) : periodPair 2 X.Ω w ≠ 0 := by
    obtain ⟨x, rfl⟩ := R.surjective w
    rw [hR, inlIdentityIdentity_7 X.pNeEval]
    exact smul_ne_zero (inv_ne_zero (valueNeZero_7 _)) (X.pNeEval.valueNeZero_10 even_two two_ne_zero x)
  have hAnalyticOnNhdIdentity_13 : AnalyticOnNhd ℂ (fun w o => h o w) Set.univ :=
    analyticOnNhdInProof isOpen_univ (differentiable_pi.2 hd).differentiableOn
  have pointSubmoduleDistinct (w) : (fun o => h o w) ≠ 0 := fun h0 => (hCover w).elim fun μ hμ => hμ (congrFun h0 (some μ))
  obtain ⟨S, hS⟩ := IsOpenIsOpenConnConnData.ringHomIff_2 (K := Unit) (J := Unit) (g := fun _ => periodPair 2 X.Ω) (f := fun _ w o => h o w)
    ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticAtGt_6, fun w _ _ => addSubgroupNeZero_2 w,
      cp.imp fun C k => ⟨k.1, k.2.1, fun w hw => (k.2.2 w hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩,
      fun w _ t k => (k ()).elim fun c hc => X.pNeEval.tEqZero hc⟩ (fun _ => hAnalyticOnNhdIdentity_13) (fun w _ _ => pointSubmoduleDistinct w) cp
  obtain ⟨d, Q, rel⟩ := RingHomOpensCondition.monicEqZero (x := fun w o => h o w)
    (fun o => analyticOnNhdInProof isOpen_univ (hd o).differentiableOn) hS hCover
  have F₀ := RingHomOpensCondition.fEqZero_16 (F := h none) (M := fun w μ => h (some μ) w) (hd none)
    (differentiable_pi.2 fun μ => hd (some μ)) transfer rel
  funext x
  rw [show F x = evalEqZero_3 none x from rfl, value, congrFun F₀, Pi.zero_apply, mul_zero, Pi.zero_apply]

end ExplicitAbelianVarieties.ThetaHeights
