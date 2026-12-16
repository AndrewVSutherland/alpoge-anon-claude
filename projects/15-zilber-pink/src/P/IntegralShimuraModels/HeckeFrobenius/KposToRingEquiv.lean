import P.IntegralShimuraModels.HeckeFrobenius.ToModuleEndMulSemiringAction
import P.IntegralShimuraModels.HeckeFrobenius.MvPowerSeriesValuation

set_option autoImplicit false

noncomputable section
namespace PureShimura.HeckeFrobenius.KerIsOfFinAddOrderRangeKerData
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof

abbrev basisDerivation_2 (n : ℕ) (F : Type) [Field F] := Module.Basis (Fin n) F (Derivation ℤ F F)

theorem sumIdentity_436 {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (D : Fin n → Derivation ℤ F F) (x : F) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) x).trans (Finset.sum_apply ..)

theorem algebraMapIdentity_488 {F F' : Type} [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra.IsAlgebraic F F'] {n : ℕ}
    (d : basisDerivation_2 n F) (t : Fin n → F) (ht : (of fun a b => d a (t b)).det ≠ 0) :
    ∃ D : basisDerivation_2 n F', ∀ a x, D a (algebraMap F F' x) = algebraMap F F' (d a x) := by
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have ex : ∀ a, ∃ D : Derivation ℤ F' F', ∀ x, D (algebraMap F F' x) = algebraMap F F' (d a x) := fun a => by
    obtain ⟨ψ, hψ⟩ := SubmoduleEqvCondition.PolynomialIdentityCondition.hom (i := algebraMap F F') (δ := fun x => algebraMap F F' (d a x))
      ⟨by simp, fun x y => by simp [mul_comm]⟩
    obtain ⟨D, h1, h2⟩ := SubmoduleEqvCondition.existsSubringIsIntegralElem (algebraMap F F').injective ψ fun x => (hψ x).1
    exact ⟨.mk' (AddMonoidHom.mk' D h1.1).toIntLinearMap fun x y => (h1.2 x y).trans (by simp [mul_comm]),
      fun x => (h2 x).trans (hψ x).2⟩
  choose D hD using ex
  have u : (of fun a b => D a (algebraMap F F' (t b))).det ≠ 0 := by
    simp only [hD]
    exact ((algebraMap F F').map_det _).symm.trans_ne ((map_ne_zero _).2 ht)
  have kill : ∀ δ : Derivation ℤ F' F', (∀ b, δ (algebraMap F F' (t b)) = 0) → δ = 0 := fun δ z => Derivation.ext fun y =>
    SubmoduleEqvCondition.PolynomialIdentityCondition.vanishingIdealIff (A := F) (i := RingHom.id F') (δ := δ) ⟨map_add δ, fun a b => by simp [mul_comm]⟩ Function.injective_id
      (fun x => (Module.forall_dual_apply_eq_zero_iff F _).1 fun l => by
        have e := d.sum_repr (l.compDer (δ.compAlgebraMap F))
        have := eq_zero_of_vecMul_eq_zero ht (v := d.repr (l.compDer (δ.compAlgebraMap F))) (funext fun b =>
          ((sumIdentity_436 _ _ _).symm.trans (DFunLike.congr_fun e (t b))).trans ((congrArg l (z b)).trans (map_zero l)))
        exact (DFunLike.congr_fun e x).symm.trans (by simp [this])) (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e => congrFun (eq_zero_of_vecMul_eq_zero u (funext fun b =>
    (sumIdentity_436 _ _ _).symm.trans (DFunLike.congr_fun e (algebraMap F F' (t b)))))) fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨(fun b => δ (algebraMap F F' (t b))) ᵥ* (of fun a b => D a (algebraMap F F' (t b)))⁻¹, sub_eq_zero.1 (kill _ fun b => ?_)⟩,
    fun a x => by rw [Module.Basis.mk_apply, hD]⟩
  rw [Derivation.sub_apply, sumIdentity_436, sub_eq_zero]
  exact congrFun ((vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ u.isUnit, vecMul_one])) b

theorem detIdentity_69 {F : Type} [Field F] {n : ℕ} (D : basisDerivation_2 n F) (π : F ≃+* F) :
    ∃ c, ∀ t : Fin n → F, π (of fun a b => D a (t b)).det = c * (of fun a b => D a (π (t b))).det := by
  have ex : ∀ a, ∃ E : Derivation ℤ F F, ∀ x, E (π x) = π (D a x) := fun a =>
    ⟨.mk' (AddMonoidHom.mk' (fun x => π (D a (π.symm x))) (by simp)).toIntLinearMap fun x y => by simp,
      fun x => congrArg (fun y => π (D a y)) (π.symm_apply_apply x)⟩
  choose E hE using ex
  refine ⟨(of fun a r => D.repr (E a) r).det, fun t => (π.map_det _).trans ?_⟩
  rw [← det_mul]
  exact congrArg det (Matrix.ext fun a b => (hE a _).symm.trans ((DFunLike.congr_fun (D.sum_repr (E a)) (π (t b))).symm.trans (sumIdentity_436 ..)))

theorem valuationEqOne_96 (T : subgroupInProof) (g : T.G) : ∃ π : T.F ≃+* T.F, ∀ a, T.φ (π a) = T.ext (T.ρ g).toRingEquiv (T.φ a) := by
  have k : ∀ a, ∃ j f f', T.matrixInProof_16 j f ∧ T.matrixInProof_16 j f' ∧ T.φ a = T.ι f / T.ι f' := fun a => (T.rangeIff _).1 ⟨a, rfl⟩
  have ex : ∀ a, ∃ b, T.φ b = T.ext (T.ρ g).toRingEquiv (T.φ a) := fun a =>
    let ⟨j, f, f', p, q, e⟩ := k a
    (T.rangeIff _).2 ⟨j, _, _, matrixInProof_130 p, matrixInProof_130 q, by rw [e, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq]; rfl⟩
  choose π e using ex
  let π' : T.F →+* T.F := ⟨⟨⟨π, T.φ.injective (by simp [e])⟩, fun a b => T.φ.injective (by simp [e])⟩,
    T.φ.injective (by simp [e]), fun a b => T.φ.injective (by simp [e])⟩
  refine ⟨.ofBijective π' ⟨π'.injective, fun a => ?_⟩, e⟩
  obtain ⟨j, f, f', p, q, c⟩ := k a
  obtain ⟨b, t⟩ := (T.rangeIff _).2 ⟨j, _, _, matrixInProof_130 (g := g⁻¹) p, matrixInProof_130 (g := g⁻¹) q, rfl⟩
  exact ⟨b, T.φ.injective ((e b).trans (by
    rw [t, c, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq]; exact congrArg₂ (T.ι · / T.ι ·) (fIdentity_3 g f) (fIdentity_3 g f')))⟩

theorem commutesDetIdentity (T : subgroupInProof) (t₀ : Fin T.n → T.F) (n : (of fun a b => T.d a (t₀ b)).det ≠ 0) (k : ∀ g t', (∀ b, T.φ (t' b) =
    T.ext (T.ρ g).toRingEquiv (T.φ (t₀ b))) → T.integralIdentity t' = T.ext (T.ρ g).toRingEquiv (T.integralIdentity t₀)) : T.EvalIsCompactCondition := fun g => by
  refine ⟨fun a x => (congrArg (T.ev x) ((T.ρ g).commutes a)).trans ((T.ev x).commutes a), fun j f => matrixInProof_130, fun t t' e => ?_⟩
  obtain ⟨π, p⟩ := valuationEqOne_96 T g
  obtain ⟨c, q⟩ := detIdentity_69 T.d π
  obtain rfl : t' = fun b => π (t b) := funext fun b => T.φ.injective ((e b).trans (p _).symm)
  have := k g _ fun b => p (t₀ b)
  have n' := pow_ne_zero T.k ((map_ne_zero T.φ).2 (right_ne_zero_of_mul ((q t₀).symm.trans_ne ((map_ne_zero π).2 n))))
  simp only [integralIdentity, map_mul, map_pow, ← p, q, mul_pow, ← mul_assoc] at this ⊢
  rw [mul_right_cancel₀ n' this]

theorem submonoidEndAppEq {R H K : Type} [CommRing R] [CommRing H] [Algebra R H] [Field K] (δ : H →+* K) (U : ValuationSubring K)
    (k : ∀ r, δ (algebraMap R H r) ∈ U) {f : H} (i : IsIntegral R f) : δ f ∈ U := by
  let _ := (δ.comp (algebraMap R H)).toAlgebra
  exact distLeAdd.T.fMemO (i.map_of_comp_eq (RingHom.id R) δ rfl) U k

variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate}

theorem isTranscendenceBasisEqTrdeg (I : Fin (T.n + 1) → m.κ) : ∃ t : Fin T.n → T.F, ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) :=
  Classical.skolem.1 fun b => (T.rangeIff _).2 ⟨1, _, _, m.z1Impl _, m.z1Impl _, rfl⟩

theorem detNeZero_43 (m : T.AlgebraicNumbersMatrixIntermediate) : ∃ t : Fin T.n → T.F, (of fun a b => T.d a (t b)).det ≠ 0 := by
  obtain ⟨x⟩ := submoduleZModIdentity.isUnitEqResidue T
  obtain ⟨I, n, -⟩ := m.imm x
  refine (isTranscendenceBasisEqTrdeg I).imp fun t e z => n ?_
  have := m.jac I t e
  rw [integralIdentity, z, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero, map_eq_zero_iff _ injectiveInProof_4] at this
  simp [this]

namespace submoduleZModIdentity
variable (h : submoduleZModIdentity m)
abbrev submoduleInProof := FractionRing h.subsemiringMvPolynomial
abbrev matrixInProof : h.subsemiringMvPolynomial →+* h.submoduleInProof := algebraMap _ _
abbrev polynomialInProof_4 (j : ℕ) (f : h.subsemiringMvPolynomial) : Prop := MvPolynomialIsHomogeneousCondition j (h.evalIdentity_62 · f)

theorem polynomialInProof_72 {j j' f f'} (a : h.polynomialInProof_4 j f) (b : h.polynomialInProof_4 j' f') : h.polynomialInProof_4 (j + j') (f * f') := fun s x => by
  simp only [map_mul, a s x, b s x]; ring

theorem evalIdentity_42 (f : T.R) (x : T.X) : h.evalIdentity_62 x (algebraMap T.R h.subsemiringMvPolynomial f) = T.ev x f :=
  h.algebraMapIdentity_259 f x

theorem polynomialAlgebraMap_3 {j f} (a : T.matrixInProof_16 j f) : h.polynomialInProof_4 j (algebraMap T.R h.subsemiringMvPolynomial f) := fun s x => by
  simpa only [evalIdentity_42] using a s x

theorem injectiveAlgebraMap_24 : Function.Injective (algebraMap T.R h.subsemiringMvPolynomial) :=
  fun _ _ e => FaithfulSMul.algebraMap_injective T.R h.H (congrArg Subtype.val e)

def matrixMvPolynomial_3 : Subfield h.submoduleInProof where
  carrier := {a | ∃ j f g, h.polynomialInProof_4 j f ∧ h.polynomialInProof_4 j g ∧ a = h.matrixInProof f / h.matrixInProof g}
  mul_mem' := fun ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ =>
    ⟨_, _, _, h.polynomialInProof_72 a a', h.polynomialInProof_72 b b', by rw [e, e', map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, 1, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  zero_mem' := ⟨0, 0, 0, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  neg_mem' := fun ⟨j, f, g, a, b, e⟩ => ⟨j, -f, g, fun s x => by simpa using a s x, b, by rw [e, map_neg, neg_div]⟩
  inv_mem' := fun _ ⟨j, f, g, a, b, e⟩ => ⟨j, g, f, b, a, by rw [e, inv_div]⟩
  add_mem' := fun ⟨j, f, g, a, b, e⟩ ⟨j', f', g', a', b', e'⟩ => by
    by_cases z : h.matrixInProof g = 0
    · exact ⟨j', f', g', a', b', by rw [e, z, div_zero, zero_add, e']⟩
    by_cases z' : h.matrixInProof g' = 0
    · exact ⟨j, f, g, a, b, by rw [e', z', div_zero, add_zero, e]⟩
    exact ⟨_, f * g' + g * f', _, fun s x => by simp only [map_add, h.polynomialInProof_72 a b' s x, h.polynomialInProof_72 b a' s x, mul_add],
      h.polynomialInProof_72 b b', by rw [e, e', div_add_div _ _ z z', map_add, map_mul, map_mul, map_mul]⟩
def matrixInProof_73 : T.Ω →+* h.submoduleInProof := IsFractionRing.lift (g := h.matrixInProof.comp (algebraMap T.R h.subsemiringMvPolynomial)) 
  ((IsFractionRing.injective h.subsemiringMvPolynomial h.submoduleInProof).comp h.injectiveAlgebraMap_24)

theorem matrixIdentity_1090 (f : T.R) : h.matrixInProof_73 (T.ι f) = h.matrixInProof (algebraMap T.R h.subsemiringMvPolynomial f) :=
  IsFractionRing.lift_algebraMap _ f

theorem matrixMembership_8 (a : T.F) : h.matrixInProof_73 (T.φ a) ∈ h.matrixMvPolynomial_3 :=
  let ⟨j, _, _, p, q, e⟩ := (T.rangeIff _).1 ⟨a, rfl⟩
  ⟨j, _, _, h.polynomialAlgebraMap_3 p, h.polynomialAlgebraMap_3 q, (congrArg h.matrixInProof_73 e).trans ((map_div₀ _ _ _).trans (congrArg₂ _ (h.matrixIdentity_1090 _) (h.matrixIdentity_1090 _)))⟩

instance : Algebra T.F h.matrixMvPolynomial_3 := ((h.matrixInProof_73.comp T.φ).codRestrict h.matrixMvPolynomial_3 h.matrixMembership_8).toAlgebra

theorem isAlgebraicInProof_14 : Algebra.IsAlgebraic T.F h.matrixMvPolynomial_3 := ⟨fun ⟨_, j, f, g, a, b, rfl⟩ => by
  obtain ⟨γ, g1, g2, -⟩ := h.gam
  obtain ⟨K, _, i, κ, hκ⟩ : ∃ (K : Type) (_ : Field K) (i : h.H →+* K) (κ : h.submoduleInProof →+* K), ∀ f, κ (h.matrixInProof f) = i f.1 :=
    ⟨FractionRing h.H, _, algebraMap _ _, IsFractionRing.lift (g := (algebraMap h.H (FractionRing h.H)).comp h.subsemiringMvPolynomial.val.toRingHom)
      ((IsFractionRing.injective h.H _).comp Subtype.val_injective), IsFractionRing.lift_algebraMap _⟩
  let _ : Algebra T.F K := (κ.comp (h.matrixInProof_73.comp T.φ)).toAlgebra
  have n : i (algebraMap T.R h.H T.ν) ≠ 0 := (hκ (algebraMap T.R _ T.ν)).symm.trans_ne
    ((map_ne_zero κ).2 ((h.matrixIdentity_1090 _).symm.trans_ne ((map_ne_zero _).2 ((map_ne_zero_iff _ injectiveInProof_4).2 T.hNeInProof_2.1))))
  have k : ∀ f, h.polynomialInProof_4 j f → IsIntegral T.F (i f.1 * (i (algebraMap T.R h.H T.ν))⁻¹ ^ j) := fun f a => distLeAdd.T.isIntegralAdjoin_2 fun U u => by
    have := submonoidEndAppEq ((Polynomial.eval₂RingHom i (i (algebraMap T.R h.H T.ν))⁻¹).comp γ) U (fun r => by
      rw [RingHom.comp_apply, g2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun l _ => ?_
      obtain ⟨c, e⟩ := (T.rangeIff _).2 ⟨l, _, _, matrixGam r l, one_mul l ▸ diagonalIdentity T.hNeInProof_2.2 l, rfl⟩
      have : κ (h.matrixInProof_73 (T.φ c)) ∈ U := u c
      rwa [e, map_div₀, map_div₀, map_pow, map_pow, map_pow, matrixIdentity_1090, matrixIdentity_1090, hκ, hκ, div_eq_mul_inv, ← inv_pow] at this) f.2
    rwa [RingHom.comp_apply, g1 j f.1 a, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at this
  refine (isAlgebraic_algHom_iff (⟨κ.comp h.matrixMvPolynomial_3.subtype, fun _ => rfl⟩ : h.matrixMvPolynomial_3 →ₐ[T.F] K) (κ.comp h.matrixMvPolynomial_3.subtype).injective).1 ?_
  show IsAlgebraic T.F (κ (h.matrixInProof f / h.matrixInProof g))
  rw [map_div₀, hκ, hκ, ← mul_div_mul_right _ _ (pow_ne_zero j (inv_ne_zero n)), div_eq_mul_inv]
  exact ((k f a).mul (k g b).inv).isAlgebraic⟩

theorem linearIndependentMemSubmodule : ∃ D : basisDerivation_2 T.n h.matrixMvPolynomial_3, ∀ a x, D a (algebraMap T.F h.matrixMvPolynomial_3 x) = algebraMap T.F h.matrixMvPolynomial_3 (T.d a x) :=
  have := h.isAlgebraicInProof_14
  have := T.φ.charZero
  (detNeZero_43 m).elim (algebraMapIdentity_488 T.d)

attribute [local instance] Polynomial.algebra in
theorem mulMembership (f : h.subsemiringMvPolynomial) : ∃ (N : ℕ) (g : ℕ → h.subsemiringMvPolynomial), (∀ j, h.polynomialInProof_4 j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j := by
  obtain ⟨γ, -, g2, continuousLinearMapInProof⟩ := h.gam
  have i := Polynomial.isIntegral_iff_isIntegral_coeff.1 (IsIntegral.map_of_comp_eq (T.gam : T.R →+* Polynomial T.R) γ
    (RingHom.ext fun r => (g2 r).symm) f.2)
  exact ⟨_, fun j => ⟨_, i j⟩, (continuousLinearMapInProof f).2.1, Subtype.ext ((continuousLinearMapInProof f).2.2.trans (map_sum h.subsemiringMvPolynomial.val (fun j => ⟨_, i j⟩) _).symm)⟩

theorem adjoinEqTop (s : Set h.subsemiringMvPolynomial) (i : LinearIndepOn AlgebraicNumbersImpl id s) : LinearIndepOn ℂ (fun f x => h.evalIdentity_62 x f) s :=
  linearIndependent_iff'.2 fun t c e a b => (Module.forall_dual_apply_eq_zero_iff AlgebraicNumbersImpl _).1 fun Λ =>
    linearIndependent_iff'.1 i t (fun a => Λ (c a)) (h.valuationLtOne_5 _ t c Subtype.val (h.inj _ _ fun x => by
      have := congrFun e x
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply] at this ⊢
      exact this) Λ) a b

theorem up : ∀ A ∈ h.submoduleInProof_28, (∀ B, A ≤ B → B ∈ h.submoduleInProof_28) ∧ (∀ B ∈ h.submoduleInProof_28, A ⊓ B ∈ h.submoduleInProof_28) ∧
    ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ h.submoduleInProof_28 := fun A ⟨B, b, E, l⟩ => by
  classical
  refine ⟨fun _ l' => ⟨B, b, E, l.trans l'⟩, fun A' ⟨B', b', E', l'⟩ => ⟨_, (T.up B b).2.1 B' b', E ∪ E', fun g a =>
    ⟨l ⟨a.1.1, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_left _ f.2⟩⟩,
      l' ⟨a.1.2, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_right _ f.2⟩⟩⟩⟩,
    fun g => ⟨_, (T.up B b).2.2 g, E.image (g • ·), ?_⟩⟩
  rintro _ ⟨⟨a, c, rfl⟩, k⟩
  refine ⟨a, l ⟨c, Subgroup.mem_iInf.2 fun f => ?_⟩, rfl⟩
  have : (g * a * g⁻¹) • g • f.1 = g • f.1 := Subgroup.mem_iInf.1 k ⟨_, Finset.mem_image_of_mem _ f.2⟩
  rwa [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this

def mapDomainEqDegree : subgroupInProof where
  X := T.X
  R := h.subsemiringMvPolynomial
  ev := h.evalIdentity_62
  grImpl := h.mulMembership
  ind := h.adjoinEqTop
  Ω := h.submoduleInProof
  F := h.matrixMvPolynomial_3
  φ := h.matrixMvPolynomial_3.subtype
  rangeIff a := ⟨fun ⟨b, e⟩ => e ▸ b.2, fun k => ⟨⟨a, k⟩, rfl⟩⟩
  G := T.G
  mvPolynomialNeAeval := T.mvPolynomialNeAeval
  ρ := MulSemiringAction.toAlgAut T.G AlgebraicNumbersImpl h.subsemiringMvPolynomial
  algebraicNumbersIdentity g f x := (h.renameEqAeval g f.1 _).trans (congrArg (h.ev · f.1) (inv_smul_smul g x))
  Op := h.submoduleInProof_28
  up := h.up
  idealMembership_2 f := ⟨_, ⟨m.Γ, m.op.1, {f}, le_rfl⟩, fun g a => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_singleton_self f⟩⟩
  n := T.n
  k := T.k
  kpos := T.kpos
  d := h.linearIndependentMemSubmodule.choose
  ν := algebraMap T.R _ T.ν
  hNeInProof_2 := ⟨(map_ne_zero_iff _ h.injectiveAlgebraMap_24).2 T.hNeInProof_2.1, h.polynomialAlgebraMap_3 T.hNeInProof_2.2⟩
  h := Units.map (algebraMap T.F h.matrixMvPolynomial_3).toMonoidHom T.h

theorem algebraMapIdentity_559 (t : Fin T.n → T.F) : (of fun a b => h.linearIndependentMemSubmodule.choose a (algebraMap T.F h.matrixMvPolynomial_3 (t b))).det =
    algebraMap T.F h.matrixMvPolynomial_3 (of fun a b => T.d a (t b)).det :=
  (congrArg det (Matrix.ext fun a b => h.linearIndependentMemSubmodule.choose_spec a (t b))).trans ((algebraMap T.F h.matrixMvPolynomial_3).map_det _).symm

theorem integralIdentityEqMatrix_2 (t : Fin T.n → T.F) (t' : Fin T.n → h.matrixMvPolynomial_3) (e : ∀ b, (t' b).1 = h.matrixInProof_73 (T.φ (t b))) : h.mapDomainEqDegree.integralIdentity t' = h.matrixInProof_73 (T.integralIdentity t) := by
  obtain rfl : t' = fun b => algebraMap T.F h.matrixMvPolynomial_3 (t b) := funext fun b => Subtype.ext (e b)
  show h.matrixInProof (algebraMap T.R _ T.ν) * (algebraMap T.F h.matrixMvPolynomial_3 T.h * (of fun a b => h.linearIndependentMemSubmodule.choose a (algebraMap T.F h.matrixMvPolynomial_3 (t b))).det ^ T.k).1 = _
  rw [algebraMapIdentity_559, ← map_pow, ← map_mul (algebraMap T.F h.matrixMvPolynomial_3), integralIdentity, map_mul h.matrixInProof_73, matrixIdentity_1090]
  rfl

theorem algebraMapIdentity_298 (g : T.G) (f : T.R) : g • algebraMap T.R h.subsemiringMvPolynomial f = algebraMap T.R h.subsemiringMvPolynomial (T.ρ g f) :=
  Subtype.ext (h.algebraMapIdentity_230 g f)

theorem overEqLift (c : T.EvalIsCompactCondition) : h.mapDomainEqDegree.EvalIsCompactCondition := by
  obtain ⟨t, n⟩ := detNeZero_43 m
  refine commutesDetIdentity h.mapDomainEqDegree (fun b => algebraMap T.F h.matrixMvPolynomial_3 (t b)) ((h.algebraMapIdentity_559 t).trans_ne ((map_ne_zero _).2 n)) fun g t' e => ?_
  have k : ∀ a, h.mapDomainEqDegree.ext (h.mapDomainEqDegree.ρ g).toRingEquiv (h.matrixInProof_73 a) = h.matrixInProof_73 (T.ext (T.ρ g).toRingEquiv a) :=
    RingHom.congr_fun (f := (h.mapDomainEqDegree.ext (h.mapDomainEqDegree.ρ g).toRingEquiv).toRingHom.comp h.matrixInProof_73)
      (g := h.matrixInProof_73.comp (T.ext (T.ρ g).toRingEquiv).toRingHom) (IsFractionRing.ringHom_ext (A := T.R) fun f =>
        ((congrArg _ (h.matrixIdentity_1090 f)).trans ((isFractionRingRingEquivOfRingEquivEq (T := h.mapDomainEqDegree) _ _).trans (congrArg h.matrixInProof (h.algebraMapIdentity_298 g f)))).trans
          ((congrArg h.matrixInProof_73 (isFractionRingRingEquivOfRingEquivEq _ f)).trans (h.matrixIdentity_1090 _)).symm)
  obtain ⟨π, p⟩ := valuationEqOne_96 T g
  exact (h.integralIdentityEqMatrix_2 (fun b => π (t b)) t' fun b => (e b).trans ((k _).trans (congrArg h.matrixInProof_73 (p _).symm))).trans
    ((congrArg h.matrixInProof_73 ((c g).2.2 t _ fun b => p _)).trans ((congrArg _ (h.integralIdentityEqMatrix_2 t _ fun _ => rfl)).trans (k _)).symm)

abbrev r : T.R →ₐ[AlgebraicNumbersImpl] h.subsemiringMvPolynomial := IsScalarTower.toAlgHom AlgebraicNumbersImpl T.R h.subsemiringMvPolynomial

theorem imm (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (k : ∃! τ, T.SubringDerivationMvPowerSeriesData x t₀ t τ) :
    ∃! τ, h.mapDomainEqDegree.SubringDerivationMvPowerSeriesData x (h.r t₀) (fun b => h.r (t b)) τ := by
  obtain ⟨τ, ⟨a, b, c⟩, u⟩ := k
  let _ := τ.toRingHom.toAlgebra
  have : FaithfulSMul T.R h.subsemiringMvPolynomial := (faithfulSMul_iff_algebraMap_injective ..).2 h.injectiveAlgebraMap_24
  obtain ⟨ψ, p, q⟩ := mvPowerSeriesConstantCoeff_2 (σ := Fin T.n) (fun f => (a f).trans (h.evalIdentity_42 f x).symm) (h.detLog x)
  refine ⟨⟨ψ.toRingHom, fun s => (ψ.commutes (algebraMap AlgebraicNumbersImpl T.R s)).symm.symm.trans (τ.commutes s) ▸ congrArg ψ (h.r.commutes s).symm⟩,
    ⟨p, (ψ.commutes _).trans (b.trans (congrArg _ (h.evalIdentity_42 _ x).symm)), fun l => (ψ.commutes _).trans
      ((c l).trans (congrArg (MvPowerSeries.C · + _) (h.evalIdentity_42 _ x).symm))⟩, fun χ ⟨a', b', c'⟩ => AlgHom.ext fun f => ?_⟩
  exact AlgHom.congr_fun (q ⟨χ.toRingHom, AlgHom.congr_fun (u (χ.comp h.r) ⟨fun f => (a' _).trans (h.evalIdentity_42 f x),
    b'.trans (congrArg _ (h.evalIdentity_42 _ x)), fun l => (c' l).trans (congrArg (MvPowerSeries.C · + _) (h.evalIdentity_42 _ x))⟩)⟩ a') f

theorem iffCongrLeftEqIff {A : Subgroup T.G} {f : T.R} : h.r f ∈ h.mapDomainEqDegree.aevalEqU A ↔ f ∈ T.aevalEqU A :=
  forall₂_congr fun g _ => (Eq.congr_left (h.algebraMapIdentity_298 g f)).trans h.injectiveAlgebraMap_24.eq_iff

def minpolyIdentity : h.mapDomainEqDegree.AlgebraicNumbersMatrixIntermediate where
  κ := m.κ
  z i := h.r (m.z i)
  z1Impl i := h.polynomialAlgebraMap_3 (m.z1Impl i)
  Γ := m.Γ
  op := ⟨⟨_, m.op.1, ∅, inf_le_left⟩, fun _ => h.comapDistinct⟩
  full f := by
    have e : Algebra.adjoin AlgebraicNumbersImpl (Set.range fun i => h.r (m.z i)) = (Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z)).map h.r := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    exact ⟨fun k => (h.fMemRange fun g => k g.1 g.2).elim fun a t => e.ge ⟨a, (m.full a).1 (h.iffCongrLeftEqIff.1
      (t.symm.subst (motive := (· ∈ h.mapDomainEqDegree.aevalEqU m.Γ)) k)), t⟩, fun k => (e.le k).elim fun a t =>
        t.2.subst (motive := (· ∈ h.mapDomainEqDegree.aevalEqU m.Γ)) (h.iffCongrLeftEqIff.2 ((m.full a).2 t.1))⟩
  free := m.free
  sep A o l x x' k := by
    obtain ⟨g, a, rfl⟩ := m.sep _ m.op.1 le_rfl x x' fun f c =>
      (h.evalIdentity_42 f x').symm.trans ((k _ (h.iffCongrLeftEqIff.2 fun g b => c g (l b))).trans (h.evalIdentity_42 f x))
    exact ⟨g, h.totalDegreeEqAeval_2 o l a x k, rfl⟩
  e := m.e
  χ := m.χ
  hDegreeEqE := m.hDegreeEqE
  pts w := (exists_congr fun x => Eq.congr_right (funext fun i => h.evalIdentity_42 _ x)).trans ((m.pts w).trans (and_congr_right'
    (forall_congr' fun P => imp_congr_left ((map_eq_zero_iff h.r h.injectiveAlgebraMap_24).symm.trans
      (Eq.congr_left (MvPolynomial.comp_aeval_apply _ _ _))))))
  J I := h.r (m.J I)
  jac I t' e := by
    obtain ⟨t, k⟩ := isTranscendenceBasisEqTrdeg (m := m) I
    have := congrArg h.matrixInProof_73 (m.jac I t k)
    rw [map_mul, map_pow, matrixIdentity_1090, matrixIdentity_1090, ← h.integralIdentityEqMatrix_2 t t' fun b => (e b).trans (by rw [k, map_div₀, matrixIdentity_1090, matrixIdentity_1090]; rfl)] at this
    exact this
  matrixMorGt I := h.iffCongrLeftEqIff.2 (m.matrixMorGt I)
  imm x := (m.imm x).imp fun I k => ⟨((congrArg (h.evalIdentity_62 x) (map_mul h.r _ _).symm).trans (h.evalIdentity_42 _ x)).trans_ne k.1, h.imm x _ _ k.2⟩
def ext : Ext m h.minpolyIdentity where
  x := .refl _
  g := .refl _
  r := h.r
  κ := .refl _
  n := rfl
  act y := ⟨fun _ => rfl, fun _ => rfl, (h.evalIdentity_42 · y)⟩
  minpolyIdentity := ⟨fun _ => rfl, fun _ => Iff.rfl, fun c => (congrArg (· ∈ m.χ) Finsupp.mapDomain_id).symm.to_iff, fun _ => rfl⟩

end submoduleZModIdentity
end PureShimura.HeckeFrobenius.KerIsOfFinAddOrderRangeKerData
