import P.CurvesOverFunctionFields.FieldOfModuli.DerivationHm
import P.CurvesOverFunctionFields.FieldOfModuli.AlgebraMapEqZero
import P.CurvesOverFunctionFields.FieldOfModuli.SubmoduleDerivation

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory

open Arithmetic.FunctionFieldCurves

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

noncomputable def lift (hP : FrameDerivationCondition) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    Derivation ℤ F F :=
  ((hP Ω F X).1 p.1 p.2).exists.choose

theorem liftIdentity_16 (hP : FrameDerivationCondition) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    RedAlgebraMapMapAlgebraMapOnFunData p.1 (lift hP X p) ∧ lift hP X p X.x = p.2 :=
  ((hP Ω F X).1 p.1 p.2).exists.choose_spec

theorem liftIdentity_31 (hP : FrameDerivationCondition) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (h : RedAlgebraMapMapAlgebraMapOnFunData d a) : a = lift hP X (d, a X.x) :=
  ((hP Ω F X).1 d (a X.x)).unique ⟨h, rfl⟩ (liftIdentity_16 hP X (d, a X.x))

noncomputable def preimageAffineOpenToBase (hP : FrameDerivationCondition) (X : Frame Ω F) :
    (Derivation ℤ Ω Ω × F) →ₗ[Ω] Derivation ℤ F F where
  toFun := lift hP X
  map_add' p q := by
    refine ((hP Ω F X).1 (p.1 + q.1) (p.2 + q.2)).unique (liftIdentity_16 hP X (p + q))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.add_apply, (liftIdentity_16 hP X p).1 z, (liftIdentity_16 hP X q).1 z,
        Derivation.add_apply, map_add]
    · rw [Derivation.add_apply, (liftIdentity_16 hP X p).2, (liftIdentity_16 hP X q).2]
  map_smul' c p := by
    show lift hP X (c • p) = c • lift hP X p
    refine ((hP Ω F X).1 (c • p.1) (c • p.2)).unique (liftIdentity_16 hP X (c • p))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.smul_apply, (liftIdentity_16 hP X p).1 z, Derivation.smul_apply, Algebra.smul_def,
        smul_eq_mul, map_mul]
    · rw [Derivation.smul_apply, (liftIdentity_16 hP X p).2]

def submoduleDerivation_6 (hL : CardInjectiveSupportMonomialPrimes) : Submodule Ω (Derivation ℤ F F) where
  carrier := {a | ∀ Q : PlaceImpl Ω F, Q.oneLeFinrank 0 (a Q.aevalIff_4)}
  add_mem' {a b} ha hb Q := by
    rw [Derivation.add_apply]
    exact hL.addValuationWithTop Ω F Q 0 _ _ (ha Q) (hb Q)
  zero_mem' Q := by
    rw [Derivation.zero_apply]
    exact Q.inlInProof_5 0
  smul_mem' c a ha Q := by
    rw [Derivation.smul_apply, Algebra.smul_def]
    simpa using Q.algebraMapInProof_3 hL.unfoldVAdd (Q.algebraMapInProof_4 hL.ratFunc c) (ha Q)

variable [Algebra ℂ Ω]

noncomputable def mvPolynomialLeCard (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (X : Frame Ω F) :
    Submodule Ω (submoduleDerivation_2 Ω × F) :=
  (submoduleDerivation_6 hL).comap ((preimageAffineOpenToBase hP X).comp ((submoduleDerivation_2 Ω).subtype.prodMap LinearMap.id))

theorem liftIff_2 (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (X : Frame Ω F) (p : submoduleDerivation_2 Ω × F) :
    p ∈ mvPolynomialLeCard hL hP X ↔ lift hP X ((p.1 : Derivation ℤ Ω Ω), p.2) ∈ submoduleDerivation_6 (Ω := Ω) (F := F) hL :=
  Iff.rfl

omit [Algebra ℂ Ω] in
theorem liftMemSubmoduleDerivation (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (X : Frame Ω F) {f : F}
    (hf : f ∈ X.R (-1) 0) : lift hP X (0, f) ∈ submoduleDerivation_6 (Ω := Ω) (F := F) hL := by
  set e : Derivation ℤ F F := f • X.D.restrictScalars ℤ with measurableEquivPiFinSuccAbove
  have he : RedAlgebraMapMapAlgebraMapOnFunData (0 : Derivation ℤ Ω Ω) e := fun c => by simp [e]
  have hex : e X.x = f := by simp [e, X.hD]
  have h := liftIdentity_31 hP X he
  rw [hex] at h
  rw [← h]
  intro Q
  have hz := Q.evalIdentity_6 hL.ratFunc_3
  obtain ⟨-, hK⟩ := X.valuationIdentityDistinct hL.ratFunc hL.frameCondition hL.derivationCondition hL.ratFunc_9 Q hz
  have hfQImpl := (hL.placeCondition Ω F _ f).mp hf Q
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul, neg_one_mul, neg_neg, hK] at hfQImpl
  have h2 := Q.algebraMapInProof_3 hL.unfoldVAdd hfQImpl (Or.inr le_rfl : Q.oneLeFinrank (Q.valuationIdentity (X.D Q.aevalIff_4)) (X.D Q.aevalIff_4))
  simpa [e] using h2

theorem finrankBound_41 (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (X : Frame Ω F)
    [Module.Finite Ω (submoduleDerivation_2 Ω)] [Module.Finite Ω (mvPolynomialLeCard hL hP X)]
    (θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω)
    (hθ : ∀ d, θ d = 0 ↔ ∃ a, RedAlgebraMapMapAlgebraMapOnFunData d a ∧ ∀ P : PlaceImpl Ω F, P.oneLeFinrank 0 (a P.aevalIff_4)) :
    Module.finrank Ω (LinearMap.ker (θ.domRestrict (submoduleDerivation_2 Ω))) +
      Module.finrank Ω (X.R (-1) 0) ≤ Module.finrank Ω (mvPolynomialLeCard hL hP X) := by
  set fs : mvPolynomialLeCard hL hP X →ₗ[Ω] submoduleDerivation_2 Ω :=
    (LinearMap.fst Ω (submoduleDerivation_2 Ω) F).comp (mvPolynomialLeCard hL hP X).subtype with hfsImpl
  have hrn := LinearMap.finrank_range_add_finrank_ker fs
  have h1 : LinearMap.ker (θ.domRestrict (submoduleDerivation_2 Ω)) ≤ LinearMap.range fs := by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hd
    obtain ⟨a, ha, hreg⟩ := (hθ d).mp hd
    refine ⟨⟨(d, a X.x), ?_⟩, rfl⟩
    rw [liftIff_2, ← liftIdentity_31 hP X ha]
    exact hreg
  set j : X.R (-1) 0 →ₗ[Ω] mvPolynomialLeCard hL hP X :=
    ((LinearMap.inr Ω (submoduleDerivation_2 Ω) F).comp (X.R (-1) 0).subtype).codRestrict (mvPolynomialLeCard hL hP X)
      (fun f => liftMemSubmoduleDerivation hL hP X f.2) with hj
  have hInjectiveEqToRingHom : Function.Injective j := by
    intro f f' h
    have := congrArg (fun p : mvPolynomialLeCard hL hP X => p.1.2) h
    exact Subtype.ext this
  have h2 : LinearMap.range j ≤ LinearMap.ker fs := by
    rintro _ ⟨f, rfl⟩
    rfl
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj hInjectiveEqToRingHom] at h4
  omega

theorem finrankLeAdd (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (hD : IntermediateFieldAdjoinCondition_3) (X : Frame Ω F)
    {m n : ℕ} {c : ℕ × ℕ → Ω} {x y : F} {P : PlaceImpl Ω F} (hX : X.x = x)
    (hplImpl : CoeffConditionCondition F m n c x y P) (hmn : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hgm : 2 * genusImpl Ω F ≤ m) (hgn : 2 * genusImpl Ω F ≤ n)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (c '' finitePlaceEqFinrank m n)) Ω) :
    Module.Finite Ω (mvPolynomialLeCard hL hP X) ∧
      Module.finrank Ω (mvPolynomialLeCard hL hP X) + 2 * genusImpl Ω F ≤ m + n + 3 := by
  have hxm := hplImpl.pole.1
  have hynImpl := hplImpl.pole.2
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuationEqWithZero] at hxm; omega
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuationEqWithZero] at hynImpl; omega
  have hnatImpl : ∀ (Q : PlaceImpl Ω F) (k : ℕ), Q.oneLeFinrank 0 (k : F) := fun Q k => by
    simpa using Q.algebraMapInProof_4 hL.ratFunc (k : Ω)
  set L1 := pImpl Ω (Finsupp.single P ((m + 1 : ℕ) : ℤ)) with hL1Impl
  set L2 := pImpl Ω (Finsupp.single P ((n + 1 : ℕ) : ℤ)) with hL2
  set SubmoduleFinrankCondition := pImpl Ω (Finsupp.single P ((m + n : ℕ) : ℤ)) with hL3
  have hmem : ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), RedAlgebraMapMapAlgebraMapOnFunData d a → a ∈ submoduleDerivation_6 (Ω := Ω) (F := F) hL →
      a x ∈ L1 ∧ a y ∈ L2 ∧ (n : F) * y * a x - (m : F) * x * a y ∈ SubmoduleFinrankCondition := by
    intro d a hl hreg
    refine ⟨(hL.placeCondition Ω F _ _).mpr fun Q => ?_, (hL.placeCondition Ω F _ _).mpr fun Q => ?_,
      (hL.placeCondition Ω F _ _).mpr fun Q => ?_⟩ <;> by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.leTransInProof (by push_cast; omega) (valuationIdentityExistsLe hL hl Q (hreg Q) hx0 hxm)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact evalIdentityAevalIff_2 hL hl Q (hreg Q) (hplImpl.reg Q hQ).1
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.leTransInProof (by push_cast; omega) (valuationIdentityExistsLe hL hl Q (hreg Q) hy0 hynImpl)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact evalIdentityAevalIff_2 hL hl Q (hreg Q) (hplImpl.reg Q hQ).2
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.leTransInProof (by push_cast; omega) (inrInProof_19 hL hl Q (hreg Q) hx0 hy0 hxm hynImpl)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      have hxQ := (hplImpl.reg Q hQ).1
      have hyQ := (hplImpl.reg Q hQ).2
      have h1 := Q.algebraMapInProof_3 hL.unfoldVAdd (Q.algebraMapInProof_3 hL.unfoldVAdd (hnatImpl Q n) hyQ)
        (evalIdentityAevalIff_2 hL hl Q (hreg Q) hxQ)
      have h2 := Q.algebraMapInProof_3 hL.unfoldVAdd (Q.algebraMapInProof_3 hL.unfoldVAdd (hnatImpl Q m) hxQ)
        (evalIdentityAevalIff_2 hL hl Q (hreg Q) hyQ)
      simp only [add_zero] at h1 h2
      exact Q.subEqAddNeg hL.unfoldVAdd hL.addValuationWithTop h1 h2
  let derivationInProof_141 : Derivation ℤ F F →ₗ[Ω] F :=
    { toFun := fun a => a y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let hValueNonneg_93 : mvPolynomialLeCard hL hP X →ₗ[Ω] F × F :=
    LinearMap.prod ((LinearMap.snd Ω (submoduleDerivation_2 Ω) F).comp (mvPolynomialLeCard hL hP X).subtype)
      (derivationInProof_141.comp ((preimageAffineOpenToBase hP X).comp (((submoduleDerivation_2 Ω).subtype.prodMap LinearMap.id).comp
        (mvPolynomialLeCard hL hP X).subtype)))
  have hXIdentity_4 : ∀ p : mvPolynomialLeCard hL hP X, hValueNonneg_93 p = (p.1.2, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) y) :=
    fun p => rfl
  have hx : ∀ p : mvPolynomialLeCard hL hP X, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) x = p.1.2 :=
    fun p => hX ▸ (liftIdentity_16 hP X _).2
  have hinImpl : ∀ p : mvPolynomialLeCard hL hP X, hValueNonneg_93 p ∈ L1.prod L2 := by
    intro p
    rw [hXIdentity_4, Submodule.mem_prod]
    obtain ⟨h1, h2, -⟩ := hmem _ _ (liftIdentity_16 hP X _).1 ((liftIff_2 hL hP X p.1).mp p.2)
    exact ⟨hx p ▸ h1, h2⟩
  let Ψ := hValueNonneg_93.codRestrict (L1.prod L2) hinImpl
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : hValueNonneg_93 p = 0 := congrArg Subtype.val hp
    rw [hXIdentity_4, Prod.mk_eq_zero] at hp'
    obtain ⟨rEqZero, hay⟩ := hp'
    set a := lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)
    have hax : a x = 0 := (hx p).trans rEqZero
    have hsum := algebraMapEqZero_16 (liftIdentity_16 hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)).1 hplImpl.eq hax hay
    have hc := valueEqZero_454 hL P hx0 hy0 hmn hxm hynImpl _ hsum
    have hd0Impl := derivWeierstrassPEqZero hD _ halg _ p.1.1.2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact hc q hq)
    exact Subtype.ext (Prod.ext (Subtype.ext hd0Impl) rEqZero)
  have hFinrankEqSubmodule : Module.Finite Ω L1 := hL.ratFunc_5 Ω F _
  have hfin2 : Module.Finite Ω L2 := hL.ratFunc_5 Ω F _
  have hProdEqEquiv : Module.Finite Ω (L1.prod L2) := Module.Finite.equiv (Submodule.prodEquiv L1 L2).symm
  have hOfInjectiveIdentity : Module.Finite Ω (mvPolynomialLeCard hL hP X) := Module.Finite.of_injective Ψ hinj
  refine ⟨hOfInjectiveIdentity, ?_⟩
  obtain ⟨u, hu, hu'⟩ := existsFinsuppSingle hL P (N := m) (by omega)
  have hNeInProof : LinearMap.range Ψ ≠ ⊤ := by
    intro htop
    have hSubmoduleMembership_9 : (⟨(u, 0), Submodule.mem_prod.mpr ⟨hu, L2.zero_mem⟩⟩ : L1.prod L2) ∈
        LinearMap.range Ψ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := hSubmoduleMembership_9
    have hp' : hValueNonneg_93 p = (u, 0) := congrArg Subtype.val hp
    rw [hXIdentity_4, Prod.mk.injEq] at hp'
    obtain ⟨hf, hay⟩ := hp'
    obtain ⟨-, -, h3⟩ := hmem _ _ (liftIdentity_16 hP X _).1 ((liftIff_2 hL hP X p.1).mp p.2)
    rw [hay, hx p, hf, mul_zero, sub_zero] at h3
    have hAffinePoint := (hL.placeCondition Ω F _ _).mp h3 P
    rw [Finsupp.single_eq_same] at hAffinePoint
    have hu0 : u ≠ 0 := fun h => hu' (Or.inl h)
    have onePosFinrank : P.valuationIdentity u < -m := by
      by_contra h
      exact hu' (Or.inr (by omega))
    have hcz : CharZero Ω := (inferInstance : IrreducibleSubmoduleCondition Ω F).charZeroInProof
    have hn0Impl : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hprodImpl : (n : F) * y * u = algebraMap Ω F (n : Ω) * (y * u) := by
      rw [map_natCast, mul_assoc]
    rw [hprodImpl] at hAffinePoint
    rcases hAffinePoint with h | h
    · rw [← hprodImpl] at h
      simp [hy0, hu0, show (n : F) ≠ 0 from by
        rw [← map_natCast (algebraMap Ω F)]; exact (map_ne_zero _).mpr hn0Impl] at h
    · rw [P.valuationIdentityIdentity_7 hL.unfoldVAdd hL.ratFunc hn0Impl, hL.unfoldVAdd Ω F P y u hy0 hu0, hynImpl] at h
      push_cast at h
      omega
  have hlt := Submodule.finrank_lt hNeInProof
  rw [LinearMap.finrank_range_of_inj hinj, (Submodule.prodEquiv L1 L2).finrank_eq,
    Module.finrank_prod] at hlt
  have hr1 : (Module.finrank Ω L1 : ℤ) = (m + 1 : ℕ) + 1 - genusImpl Ω F :=
    finrankEqGenus_4 hL P (by push_cast; omega)
  have hr2Impl : (Module.finrank Ω L2 : ℤ) = (n + 1 : ℕ) + 1 - genusImpl Ω F :=
    finrankEqGenus_4 hL P (by push_cast; omega)
  omega

end Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory
