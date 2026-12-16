import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

open Polynomial

namespace hoverValuationSubring

lemma valuationIffIsLocalRing_2 {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  constructor
  · intro hx
    refine ⟨fun h0 => ?_, hx.le, by simp [hx]⟩
    simp [h0] at hx
  · rintro ⟨h0, h1, h2⟩
    have hvImpl : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hvImpl)).mp h2)

lemma comapIffValuation_33 {L M : Type} [Field L] [Field M] (W : ValuationSubring M)
    (φ : L →+* M) (x : L) : (W.comap φ).valuation x = 1 ↔ W.valuation (φ x) = 1 := by
  rw [valuationIffIsLocalRing_2, valuationIffIsLocalRing_2, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀, _root_.map_ne_zero]

section pushout

variable {R R' B T : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing T] [Algebra R R']
  [Algebra R B] [Algebra R T] [Algebra R' T] [Algebra B T] [IsScalarTower R R' T]
  [IsScalarTower R B T]

lemma isPushoutInProof_3 {ι : Type} [Fintype ι] (b : Module.Basis ι R R')
    (c : Module.Basis ι B T) (hc : ∀ j, c j = algebraMap R' T (b j)) :
    Algebra.IsPushout R B R' T := by
  refine ⟨?_⟩
  have h1 := IsBaseChange.comp_equiv b.equivFun _ (IsBaseChange.of_fintype_basis R c)
  convert h1 using 1
  refine b.ext fun j => ?_
  classical
  simp [hc, Fintype.linearCombination_apply, Finsupp.single_apply]

lemma aevalAlgebraMap_4 [Algebra.IsPushout R B R' T] (z : B)
    (hz : (aeval z : R[X] →ₐ[R] B).toRingHom.Etale) :
    (aeval (algebraMap B T z) : R'[X] →ₐ[R'] T).toRingHom.Etale := by
  let _ : Algebra R[X] R'[X] := Polynomial.algebra R R'
  let _ : Algebra R[X] B := (aeval z).toRingHom.toAlgebra
  let _ : Algebra R'[X] T := (aeval (algebraMap B T z)).toRingHom.toAlgebra
  let _ : Algebra R[X] T :=
    ((aeval (algebraMap B T z)).toRingHom.comp (mapRingHom (algebraMap R R'))).toAlgebra
  have _ : IsScalarTower R[X] R'[X] T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
  have _ : IsScalarTower R' R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R[X] B T := IsScalarTower.of_algebraMap_eq' <| by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · simp [RingHom.algebraMap_toAlgebra]
  have _ : Algebra.IsPushout R[X] B R'[X] T :=
    (Algebra.IsPushout.comp_iff R R[X] R' R'[X] (T := B) (T' := T)).mp inferInstance
  exact RingHom.Etale.isStableUnderBaseChange R[X] B R'[X] T hz

end pushout

section chart

variable {R K K' : Type} [CommRing R] [Field K] [Algebra R K] [Field K'] {h : R[X]}
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K')

def supIdentity : K →+* K' := i.toRingHom.comp (AdjoinRoot.of _)

omit [Algebra (AdjoinRoot h) K'] in
@[simp] lemma supIdentityEqAlgebraMap (f : K) : supIdentity i f = i (AdjoinRoot.of _ f) := rfl

abbrev differentiableAtEqToP (B : Subalgebra R K) : Subalgebra (AdjoinRoot h) K' :=
  Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' (B : Set K))

lemma algebraMapEqAdjoinRoot_2
    (algebraMapAdjoinRoot : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (oneLeExpExp : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (p : R[X]) :
    i.symm (algebraMap _ K' (AdjoinRoot.mk h p)) = AdjoinRoot.mk _ (p.map (algebraMap R K)) := by
  induction p using Polynomial.induction_on with
  | C a => simp [algebraMapAdjoinRoot]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a _ => simp [algebraMapAdjoinRoot, oneLeExpExp]

lemma adjoinRootMembership (B : Subalgebra R K)
    (oneLeExpExp : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (q : B[X]) :
    i (AdjoinRoot.mk _ (q.map (algebraMap B K))) ∈ differentiableAtEqToP i B := by
  have hr : i (AdjoinRoot.root _) ∈ differentiableAtEqToP i B := oneLeExpExp ▸ Subalgebra.algebraMap_mem _ _
  have ha : ∀ a : B, i (AdjoinRoot.of _ (a : K)) ∈ differentiableAtEqToP i B :=
    fun a => Algebra.subset_adjoin ⟨(a : K), a.2, rfl⟩
  induction q using Polynomial.induction_on with
  | C a => simpa using ha a
  | add p q hp hq => simpa only [Polynomial.map_add, map_add] using add_mem hp hq
  | monomial n a _ => simpa using mul_mem (ha a) (pow_mem hr (n + 1))

lemma submoduleEqY (B : Subalgebra R K)
    (algebraMapAdjoinRoot : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (oneLeExpExp : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) {y : K'}
    (hy : y ∈ differentiableAtEqToP i B) : ∃ q : B[X], i.symm y = AdjoinRoot.mk _ (q.map (algebraMap B K)) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨C ⟨f, hf⟩, by simp⟩
  | algebraMap r =>
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    refine ⟨p.map (algebraMap R B), ?_⟩
    rw [algebraMapEqAdjoinRoot_2 i algebraMapAdjoinRoot oneLeExpExp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, by simp [hp, hq]⟩

lemma chartImpl (B : Subalgebra R K) (hm : h.Monic)
    (algebraMapAdjoinRoot : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (oneLeExpExp : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (z : K)
    (hc : CommGroupTopologicalSpaceOpenData B z) : CommGroupTopologicalSpaceOpenData (differentiableAtEqToP i B) (i (AdjoinRoot.of _ z)) := by
  obtain ⟨hfr, hz, het⟩ := hc
  have hBotIdentity : ∀ f ∈ B, i (AdjoinRoot.of _ f) ∈ differentiableAtEqToP i B :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have mvPolynomialEqEval : IsFractionRing (differentiableAtEqToP i B) K' := by
    have := hfr
    refine IsFractionRing.of_field _ _ fun y => ?_
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (i.symm y)
    obtain ⟨d, hMulBound_28, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) p
    have hNeInProof : i (AdjoinRoot.of _ (d : K)) ≠ 0 := by
      rw [← supIdentityEqAlgebraMap, _root_.map_ne_zero]
      exact_mod_cast nonZeroDivisors.ne_zero hMulBound_28
    refine ⟨⟨_, adjoinRootMembership i B oneLeExpExp (IsLocalization.integerNormalization (nonZeroDivisors B) p)⟩,
      ⟨_, hBotIdentity _ d.2⟩, ?_⟩
    show y = i (AdjoinRoot.mk _ _) / i (AdjoinRoot.of _ (d : K))
    rw [eq_div_iff hNeInProof, hd]
    simp [Algebra.smul_def, hp, mul_comm]
  let g : B →+* differentiableAtEqToP i B :=
    ((supIdentity i).comp (algebraMap B K)).codRestrict (differentiableAtEqToP i B) fun x => hBotIdentity x.1 x.2
  let _ : Algebra B (differentiableAtEqToP i B) := g.toAlgebra
  let _ : Algebra R (differentiableAtEqToP i B) :=
    ((algebraMap (AdjoinRoot h) (differentiableAtEqToP i B)).comp (algebraMap R (AdjoinRoot h))).toAlgebra
  have _ : IsScalarTower R (AdjoinRoot h) (differentiableAtEqToP i B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R B (differentiableAtEqToP i B) := IsScalarTower.of_algebraMap_eq fun r => Subtype.ext <| by
    show algebraMap (AdjoinRoot h) K' (algebraMap R (AdjoinRoot h) r) =
      i (AdjoinRoot.of _ (algebraMap R K r))
    rw [AdjoinRoot.algebraMap_eq]
    exact algebraMapAdjoinRoot r
  have hdim : h.natDegree = (h.map (algebraMap R K)).natDegree := (hm.natDegree_map _).symm
  let adjoinRootPowerBasis := AdjoinRoot.powerBasis' (hm.map (algebraMap R K))
  let b : Module.Basis (Fin adjoinRootPowerBasis.dim) R (AdjoinRoot h) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdim)
  have hb : ∀ j, b j = AdjoinRoot.root h ^ (j : ℕ) := by
    intro j
    simp [b, PowerBasis.coe_basis]
    all_goals rfl
  let c : Fin adjoinRootPowerBasis.dim → differentiableAtEqToP i B := fun j => algebraMap (AdjoinRoot h) (differentiableAtEqToP i B) (b j)
  have hsum : ∀ w : Fin adjoinRootPowerBasis.dim → B, ((∑ j, w j • c j : differentiableAtEqToP i B) : K') =
      i (∑ j, ((w j : B) : K) • adjoinRootPowerBasis.basis j) := by
    intro w
    simp [c, hb, Algebra.smul_def, g, RingHom.algebraMap_toAlgebra, oneLeExpExp, map_sum,
      AdjoinRoot.algebraMap_eq, adjoinRootPowerBasis, PowerBasis.coe_basis]
    all_goals rfl
  have li : LinearIndependent B c := by
    rw [Fintype.linearIndependent_iff]
    intro w hw j
    have h0 : ∑ k, ((w k : B) : K) • adjoinRootPowerBasis.basis k = 0 := by
      have := congrArg Subtype.val hw
      rw [hsum, ZeroMemClass.coe_zero] at this
      exact (map_eq_zero_iff i i.injective).mp this
    have := Fintype.linearIndependent_iff.mp adjoinRootPowerBasis.basis.linearIndependent _ h0 j
    exact Subtype.ext (by simpa using this)
  have sp : ⊤ ≤ Submodule.span B (Set.range c) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨q, hq⟩ := submoduleEqY i B algebraMapAdjoinRoot oneLeExpExp hy
    have hmBImpl : (h.map (algebraMap R B)).Monic := hm.map _
    let w : Fin adjoinRootPowerBasis.dim → B := fun j => (q %ₘ h.map (algebraMap R B)).coeff j
    have e : q.map (algebraMap B K) %ₘ h.map (algebraMap R K) =
        (q %ₘ h.map (algebraMap R B)).map (algebraMap B K) := by
      rw [Polynomial.map_modByMonic _ hmBImpl, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hr : i.symm y = ∑ j, ((w j : B) : K) • adjoinRootPowerBasis.basis j := by
      rw [hq]
      conv_lhs => rw [← adjoinRootPowerBasis.basis.sum_repr (AdjoinRoot.mk _ (q.map (algebraMap B K)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hj := AdjoinRoot.powerBasisAux'_repr_apply_to_fun (hm.map (algebraMap R K))
        (AdjoinRoot.mk _ (q.map (algebraMap B K))) j
      rw [AdjoinRoot.modByMonicHom_mk, e, Polynomial.coeff_map] at hj
      exact hj
    have hw : (⟨y, hy⟩ : differentiableAtEqToP i B) = ∑ j, w j • c j := by
      apply Subtype.ext
      rw [hsum, ← hr, i.apply_symm_apply]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let cBImpl : Module.Basis (Fin adjoinRootPowerBasis.dim) B (differentiableAtEqToP i B) := Module.Basis.mk li sp
  have _ : Algebra.IsPushout R B (AdjoinRoot h) (differentiableAtEqToP i B) :=
    isPushoutInProof_3 b cBImpl fun j => by simp [cBImpl, c]
  have hEmptyGtFinrank :=
    aevalAlgebraMap_4 (R := R) (R' := AdjoinRoot h) (B := B) (T := differentiableAtEqToP i B) ⟨z, hz⟩ het
  exact ⟨mvPolynomialEqEval, hBotIdentity z hz, hEmptyGtFinrank⟩

end chart

end hoverValuationSubring

theorem hoverValuationSubring : AdjoinRootAlgebraMapCondition := by
  intro R K K' _ _ _ _ h _ i 𝒜 hm algebraMapAdjoinRoot oneLeExpExp hA
  have hoverImpl : ∀ W : ValuationSubring K', Over (AdjoinRoot h) W →
      Over R (W.comap (hoverValuationSubring.supIdentity i)) := by
    intro W hW r
    rw [ValuationSubring.mem_comap, hoverValuationSubring.supIdentityEqAlgebraMap, ← algebraMapAdjoinRoot]
    exact hW _
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hoverValuationSubring.chartImpl i c.1 hm algebraMapAdjoinRoot oneLeExpExp c.2 (hA.chartImpl c hc)
  · intro W hW
    obtain ⟨c, hc, hsub⟩ := hA.cover _ (hoverImpl W hW)
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    intro x hx
    dsimp only at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact hsub hf
    | algebraMap r => exact hW r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rintro W _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h1 h2 b hb
    dsimp only at h1 h2 hb ⊢
    have s1 : (c.1 : Set K) ⊆ W.comap (hoverValuationSubring.supIdentity i) :=
      fun f hf => h1 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    have s2 : (c'.1 : Set K) ⊆ W.comap (hoverValuationSubring.supIdentity i) :=
      fun f hf => h2 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨s, hs, hvImpl, hsfImpl⟩ := hA.separated _ c hc c' hc' s1 s2 f hf
      refine ⟨i (AdjoinRoot.of _ s), Algebra.subset_adjoin ⟨s, hs, rfl⟩,
        (hoverValuationSubring.comapIffValuation_33 W _ s).mp hvImpl, ?_⟩
      rw [← map_mul, ← map_mul]
      exact Algebra.subset_adjoin ⟨_, hsfImpl, rfl⟩
    | algebraMap r =>
      exact ⟨1, one_mem _, by simp, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hvImpl, hsx⟩ := hx
      obtain ⟨t, ht, hw, intermediateFieldAdjoin_54⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, hvImpl, hw, one_mul], ?_⟩
      have e : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
      rw [e]
      exact add_mem (mul_mem ht hsx) (mul_mem hs intermediateFieldAdjoin_54)
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs, hvImpl, hsx⟩ := hx
      obtain ⟨t, ht, hw, intermediateFieldAdjoin_54⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, hvImpl, hw, one_mul], ?_⟩
      have e : s * t * (x * y) = (s * x) * (t * y) := by ring
      rw [e]
      exact mul_mem hsx intermediateFieldAdjoin_54

end Arithmetic.SmoothCurve
