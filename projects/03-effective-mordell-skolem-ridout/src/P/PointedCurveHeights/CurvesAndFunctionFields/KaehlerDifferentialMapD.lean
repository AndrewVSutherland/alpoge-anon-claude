import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace projectiveVarieties_12

section
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def adjoinRootMaximalIdeal (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem parEqShift (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    adjoinRootMaximalIdeal (K := K) d b s = adjoinRootMaximalIdeal d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold adjoinRootMaximalIdeal
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def ext (d : Derivation O B B) (x : K) : K :=
  adjoinRootMaximalIdeal d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem algebraMapIdentity_628 (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    ext d (algebraMap B K b / algebraMap B K s) = adjoinRootMaximalIdeal d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact parEqShift d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem mvPolynomialEqEval (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem addIdentity_397 (d : Derivation O B B) (x y : K) : ext d (x + y) = ext d x + ext d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := mvPolynomialEqEval (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := mvPolynomialEqEval (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, algebraMapIdentity_628 d _ _ (mul_ne_zero hs ht), algebraMapIdentity_628 d _ _ hs, algebraMapIdentity_628 d _ _ ht]
  unfold adjoinRootMaximalIdeal
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem mulEqAdd_120 (d : Derivation O B B) (x y : K) : ext d (x * y) = x * ext d y + y * ext d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := mvPolynomialEqEval (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := mvPolynomialEqEval (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, algebraMapIdentity_628 d _ _ (mul_ne_zero hs ht), algebraMapIdentity_628 d _ _ hs, algebraMapIdentity_628 d _ _ ht]
  unfold adjoinRootMaximalIdeal
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem algebraMapIdentity_23 (d : Derivation O B B) (b : B) :
    ext d (algebraMap B K b) = algebraMap B K (d b) := by
  have := algebraMapIdentity_628 (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold adjoinRootMaximalIdeal; simp

end

end projectiveVarieties_12

namespace projectiveVarieties_12

theorem wMembership_33 {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (W : ValuationSubring K) (f s : K) (hf : f ∈ W) (hs : W.valuation s = 1) (h1 : δ s ∈ W)
    (h2 : δ (s * f) ∈ W) : δ f ∈ W := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have siImpl : s⁻¹ ∈ W := by rw [← W.valuation_le_one_iff]; simp [hs]
  have e : δ f = s⁻¹ * (δ (s * f) - f * δ s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]; exact mul_mem siImpl (sub_mem h2 (mul_mem hf h1))

theorem smulSmulAddSmulEq {L N : Type} [Field L] [AddCommGroup N] [Module L N] (Dd : L → N)
    (hD : ∀ x y, Dd (x * y) = x • Dd y + y • Dd x) (ω : N) (s f morSubalgebraEndGt differentiableOnGtEval kaehlerDifferential_6 : L) (hs : s ≠ 0)
    (h1 : Dd (s * f) = kaehlerDifferential_6 • ω) (h2 : Dd s = morSubalgebraEndGt • ω) (h3 : kaehlerDifferential_6 = s * differentiableOnGtEval + f * morSubalgebraEndGt) :
    Dd f = differentiableOnGtEval • ω := by
  rw [hD, h2, h3, smul_smul, add_smul] at h1
  have h := add_right_cancel h1
  rw [← smul_smul] at h
  exact smul_right_injective N hs h

theorem algebraMapEqZero_34 (M : ModelInProof) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (a : M.F) : ext d (algebraMap M.F M.K a) = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have hq0Impl : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have coeffInProof_55 : algebraMap M.O B q ≠ 0 := by
    intro h
    have h' : algebraMap M.O M.K q = 0 := by
      rw [IsScalarTower.algebraMap_apply M.O B M.K, h, map_zero]
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K] at h'
    exact hq0Impl ((map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)).1
      ((map_eq_zero_iff _ (algebraMap M.F M.K).injective).1 h'))
  have e : algebraMap M.F M.K (algebraMap M.O M.F p / algebraMap M.O M.F q) =
      algebraMap B M.K (algebraMap M.O B p) / algebraMap B M.K (algebraMap M.O B q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [e, algebraMapIdentity_628 d _ _ coeffInProof_55]; unfold adjoinRootMaximalIdeal; simp

def derivationInProof_8 (M : ModelInProof) (B : Subalgebra M.O M.K) [IsFractionRing B M.K] (d : Derivation M.O B B) :
    Derivation M.F M.K M.K where
  toFun := ext d
  map_add' := addIdentity_397 d
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, mulEqAdd_120, algebraMapEqZero_34]; ring
  map_one_eq_zero' := by
    show ext d 1 = 0
    have h := algebraMapEqZero_34 M B d 1; rwa [map_one] at h
  leibniz' a b := by
    show ext d (a * b) = a • ext d b + b • ext d a
    rw [mulEqAdd_120]; rfl

theorem injectiveEqAlgebraMap (M : ModelInProof) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (P : ValuationSubring M.K) (hP : Over M.F P)
    (castInProof_95 : (B : Set M.K) ⊆ P) (x : M.K) (a : M.O) (ha : a ≠ 0) (hx : a • x ∈ B) :
    x ∈ P ∧ derivationInProof_8 M B d x ∈ P := by
  set u := algebraMap M.F M.K (algebraMap M.O M.F a) with starProjectionInProof
  have hu : u ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hax : a • x = u * x := by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K]
  have hui : u⁻¹ ∈ P := by rw [starProjectionInProof, ← map_inv₀]; exact hP _
  have hB2 : derivationInProof_8 M B d (a • x) ∈ P := by
    have h : derivationInProof_8 M B d (a • x) = ((d ⟨_, hx⟩ : B) : M.K) := algebraMapIdentity_23 d ⟨_, hx⟩
    rw [h]; exact castInProof_95 (d _).2
  refine ⟨?_, ?_⟩
  · have e1 : x = u⁻¹ * (a • x) := by rw [hax]; field_simp
    rw [e1]; exact mul_mem hui (castInProof_95 hx)
  · have e2 : derivationInProof_8 M B d x = u⁻¹ * derivationInProof_8 M B d (a • x) := by
      have hIsUnitIdentity_3 : derivationInProof_8 M B d u = 0 := Derivation.map_algebraMap _ _
      rw [hax, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hIsUnitIdentity_3, mul_zero, add_zero]
      field_simp
    rw [e2]; exact mul_mem hui hB2

end projectiveVarieties_12

theorem projectiveVarieties_12 : ArithmeticConditionCondition_22 := by
  intro aevalSubalgebraCoe_2 hCF hComp hCA leMaxRight M Γ z c hc hcVImpl hz
  obtain ⟨hValuationIdentity, hBBound_8, het⟩ := M.atlas.chartImpl c hc
  have := hValuationIdentity
  obtain ⟨d, hd1Impl, hDBound⟩ := hCF M.O c.1 ⟨c.2, hBBound_8⟩ het
  set δ := projectiveVarieties_12.derivationInProof_8 M c.1 d with hAddIdentity_8
  have hAlgebraMapEqAeval_3 : ∀ x (hx : x ∈ c.1), δ x = ((d ⟨x, hx⟩ : c.1) : M.K) := fun x hx =>
    projectiveVarieties_12.algebraMapIdentity_23 d ⟨x, hx⟩
  have hKaehlerDifferential_5 : ∀ x ∈ c.1, δ x ∈ c.1 := fun x hx => by rw [hAlgebraMapEqAeval_3 x hx]; exact (d _).2
  have hOneIdentity_20 : δ z.1 = 1 := by rw [hz, hAlgebraMapEqAeval_3 _ hBBound_8, hd1Impl]; rfl
  have hLe_84 : ∀ a : M.O, δ (algebraMap M.O M.K a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact δ.map_algebraMap _
  have depInProof_135 : ∀ b : c.1, KaehlerDifferential.D M.F M.K (b : M.K) =
      δ b • KaehlerDifferential.D M.F M.K c.2 := by
    intro b
    have : SMulCommClass M.F c.1 M.K := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    have h := congrArg (KaehlerDifferential.map M.O M.F c.1 M.K) (hDBound b)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul M.K] at h
    rw [hAlgebraMapEqAeval_3 b.1 b.2]; exact h
  have hK : ∀ f, KaehlerDifferential.D M.F M.K f = δ f • KaehlerDifferential.D M.F M.K z.1 := by
    intro f
    obtain ⟨b, s, hs, rfl⟩ := projectiveVarieties_12.mvPolynomialEqEval (B := c.1) (K := M.K) f
    have hs' : (s : M.K) ≠ 0 := fun h => hs (Subtype.ext h)
    have e : (s : M.K) * (algebraMap c.1 M.K b / algebraMap c.1 M.K s) = b := by
      change (s : M.K) * ((b : M.K) / s) = b
      field_simp
    rw [hz]
    refine projectiveVarieties_12.smulSmulAddSmulEq (KaehlerDifferential.D M.F M.K)
      (fun x y => Derivation.leibniz _ x y) _ (s : M.K) _ (δ s) _ (δ b) hs' ?_ (depInProof_135 s) ?_
    · rw [e]; exact depInProof_135 b
    · rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h3 : ∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P := by
    intro P hP castInProof_95 f hf
    have hA := (hCA M c hc).1
    have hmem := (hCA M c hc).2.2
    obtain ⟨-, -, hW⟩ := aevalSubalgebraCoe_2 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hA.isDedekindDomainInProof
      hA.fraction
    have setInProof_2 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
      exact (projectiveVarieties_12.injectiveEqAlgebraMap M c.1 d P hP castInProof_95 x a ha hax).1
    obtain ⟨s, hs, hvImpl, hsfImpl⟩ := (hW P setInProof_2).1 f hf
    obtain ⟨a, ha, hasImpl⟩ := (hmem s).1 hs
    obtain ⟨a', ha', hHa_5⟩ := (hmem (s * f)).1 hsfImpl
    exact projectiveVarieties_12.wMembership_33 δ P f s hf hvImpl (projectiveVarieties_12.injectiveEqAlgebraMap M c.1 d P hP castInProof_95 s a ha hasImpl).2
      (projectiveVarieties_12.injectiveEqAlgebraMap M c.1 d P hP castInProof_95 _ a' ha' hHa_5).2
  have hCoeffMemSubring := ((leMaxRight M Γ).2.2.2.2 c hc hcVImpl).1
  have hVV : ∀ f ∈ Γ.V, δ f ∈ Γ.V := fun f hf => by
    obtain ⟨s, hs, hvImpl, hsfImpl⟩ := hCoeffMemSubring f hf
    exact projectiveVarieties_12.wMembership_33 δ Γ.V f s hf hvImpl (hcVImpl (hKaehlerDifferential_5 s hs)) (hcVImpl (hKaehlerDifferential_5 _ hsfImpl))
  have kInProof := (hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.gEqInl).1
  have hlt : ∀ x ∈ Γ.V, Γ.V.valuation x < 1 → Γ.V.valuation (δ x) < 1 := by
    intro x hx hx1
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨a, ha⟩ := (leMaxRight M Γ).2.2.1 x
    have hvx : Γ.V.valuation x ≠ 0 := by simpa using x0
    have u0 : algebraMap M.F M.K a ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact hvx ha
    have hg : x / algebraMap M.F M.K a ∈ Γ.V := by
      rw [← Γ.V.valuation_le_one_iff, map_div₀, ← ha, div_self hvx]
    have e : δ x = algebraMap M.F M.K a * δ (x / algebraMap M.F M.K a) := by
      conv_lhs => rw [show x = algebraMap M.F M.K a * (x / algebraMap M.F M.K a) by field_simp]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul, ← ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Γ.V.valuation_le_one_iff _).2 (hVV _ hg))) hx1
  let hGt_50 : Γ.V → Γ.V := fun f => ⟨δ f.1, hVV f.1 f.2⟩
  have hWLeD : ∀ f g : Γ.V, Γ.ρ f = Γ.ρ g → Γ.ρ (hGt_50 f) = Γ.ρ (hGt_50 g) := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    have e : hGt_50 f - hGt_50 g = ⟨δ (f - g).1, hVV _ (f - g).2⟩ := Subtype.ext (by simp [hGt_50, map_sub])
    rw [e, kInProof]; exact hlt _ (f - g).2 ((kInProof _).1 h)
  let r : Γ.L → Γ.L := fun y => Γ.ρ (hGt_50 (Function.surjInv Γ.gEqInl y))
  have hr : ∀ f, r (Γ.ρ f) = Γ.ρ (hGt_50 f) := fun f => hWLeD _ _ (Function.surjInv_eq Γ.gEqInl _)
  have hAddEqSubtype : ∀ f g, hGt_50 (f + g) = hGt_50 f + hGt_50 g := fun f g => Subtype.ext (by simp [hGt_50])
  have hMulEqAdd_14 : ∀ f g, hGt_50 (f * g) = f * hGt_50 g + g * hGt_50 f := fun f g =>
    Subtype.ext (by simp [hGt_50, Derivation.leibniz])
  have hSubtypeIdentity_19 : hGt_50 1 = 0 := Subtype.ext (by simp [hGt_50])
  have hBaseEqSubtype : ∀ a : M.O, hGt_50 ⟨_, Γ.base a⟩ = 0 := fun a => Subtype.ext (by simp [hGt_50, hLe_84])
  let matrixIdentityToLieHom : Derivation M.AlgebraicClosureMvPolynomialCarrier Γ.L Γ.L :=
    { toFun := r
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.gEqInl x
        obtain ⟨g, rfl⟩ := Γ.gEqInl y
        rw [← map_add, hr, hr, hr, hAddEqSubtype, map_add]
      map_smul' := by
        intro a x
        obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
        obtain ⟨f, rfl⟩ := Γ.gEqInl x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← Γ.const o, ← map_mul, hr, hr, hMulEqAdd_14, hBaseEqSubtype, map_add, map_mul, map_mul, map_zero]
        ring
      map_one_eq_zero' := by
        show r 1 = 0
        rw [← map_one Γ.ρ, hr, hSubtypeIdentity_19, map_zero]
      leibniz' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.gEqInl x
        obtain ⟨g, rfl⟩ := Γ.gEqInl y
        show r (Γ.ρ f * Γ.ρ g) = Γ.ρ f • r (Γ.ρ g) + Γ.ρ g • r (Γ.ρ f)
        rw [← map_mul, hr, hr, hr, hMulEqAdd_14, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  have hz' : z = ⟨c.2, hcVImpl hBBound_8⟩ := Subtype.ext hz
  have hKaehlerDifferential_4 : matrixIdentityToLieHom (Γ.ρ z) = 1 := by
    show r (Γ.ρ z) = 1
    have e : hGt_50 z = 1 := Subtype.ext (by simp [hGt_50, hOneIdentity_20])
    rw [hr, e, map_one]
  have h4 : KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z) ≠ 0 := by
    intro h
    have e := matrixIdentityToLieHom.liftKaehlerDifferential_comp_D (Γ.ρ z)
    rw [h, map_zero, hKaehlerDifferential_4] at e
    exact one_ne_zero e.symm
  have hlowerEq : ∀ x (hx : x ∈ c.1), KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ ⟨x, hcVImpl hx⟩) =
      Γ.ρ (hGt_50 ⟨x, hcVImpl hx⟩) • KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z) := by
    let j : c.1 →+* Γ.V :=
      { toFun := fun b => ⟨b.1, hcVImpl b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let : Algebra c.1 Γ.L := (Γ.ρ.comp j).toAlgebra
    let : Algebra M.O Γ.L := ((algebraMap M.AlgebraicClosureMvPolynomialCarrier Γ.L).comp (algebraMap M.O M.AlgebraicClosureMvPolynomialCarrier)).toAlgebra
    have : IsScalarTower M.O M.AlgebraicClosureMvPolynomialCarrier Γ.L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower M.O c.1 Γ.L := IsScalarTower.of_algebraMap_eq (fun a => (Γ.const a).symm)
    have : SMulCommClass M.AlgebraicClosureMvPolynomialCarrier c.1 Γ.L := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    intro x hx
    have h := congrArg (KaehlerDifferential.map M.O M.AlgebraicClosureMvPolynomialCarrier c.1 Γ.L) (hDBound ⟨x, hx⟩)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul Γ.L] at h
    have e : Γ.ρ (hGt_50 ⟨x, hcVImpl hx⟩) = algebraMap c.1 Γ.L (d ⟨x, hx⟩) :=
      congrArg Γ.ρ (Subtype.ext (hAlgebraMapEqAeval_3 x hx))
    rw [hz', e]; exact h
  have h5 : ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧
      KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ f) = Γ.ρ f' • KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z) := by
    intro f
    refine ⟨hGt_50 f, rfl, ?_⟩
    obtain ⟨s, hs, hvImpl, hsfImpl⟩ := hCoeffMemSubring f.1 f.2
    have hS : Γ.ρ ⟨s, hcVImpl hs⟩ ≠ 0 := by rw [Ne, kInProof]; simp [hvImpl]
    refine projectiveVarieties_12.smulSmulAddSmulEq (KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L)
      (fun x y => Derivation.leibniz _ x y) _ (Γ.ρ ⟨s, hcVImpl hs⟩) (Γ.ρ f) (Γ.ρ (hGt_50 ⟨s, hcVImpl hs⟩))
      (Γ.ρ (hGt_50 f)) (Γ.ρ (hGt_50 ⟨s * f.1, hcVImpl hsfImpl⟩)) hS ?_ (hlowerEq s hs) ?_
    · rw [← map_mul]; exact hlowerEq _ hsfImpl
    · rw [← map_mul, ← map_mul, ← map_add, ← hMulEqAdd_14]; rfl
  exact ⟨δ, hOneIdentity_20, hK, h3, h4, h5⟩

end Arithmetic.SmoothCurve
