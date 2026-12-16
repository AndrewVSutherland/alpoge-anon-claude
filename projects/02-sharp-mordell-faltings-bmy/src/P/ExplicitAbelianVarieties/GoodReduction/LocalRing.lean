import Mathlib.Data.Nat.Prime.Factorial
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.Isomorphic

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))}
    {C : Affine.SpecAlgImmData G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : overSpec_6 a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def AevalIdentityCondition (P : overSpec_6 a ⟶ G) (u : C.R →+* R) : Prop :=
  P.left = Affine.specInProof_6 u ≫ C.ι

theorem AevalIdentityCondition.algebraMapEqA_7 (h : AevalIdentityCondition C P u) : u.comp (algebraMap O C.R) = a :=
  Affine.fEqG_8 (by
    rw [Affine.specIdentity_7, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem AevalIdentityCondition.isomorphicImpl (h : AevalIdentityCondition C P u) (h' : AevalIdentityCondition C P v) : u = v :=
  Affine.wIdentity_13 C.ι (h.symm.trans h')

theorem AevalIdentityCondition.eq (h : AevalIdentityCondition C P u) (h' : AevalIdentityCondition C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem AevalIdentityCondition.map (h : AevalIdentityCondition C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    AevalIdentityCondition C (overSpec_7 ψ e ≫ P) (ψ.comp u) := by
  change Affine.specInProof_6 ψ ≫ P.left = _
  rw [Affine.specIdentity_7, Category.assoc]
  exact congrArg _ h

theorem AevalIdentityCondition.congr (h : AevalIdentityCondition C P u) (e : P = Q) : AevalIdentityCondition C Q u := e ▸ h

theorem AevalIdentityCondition.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : AevalIdentityCondition C
    (overSpec_7 ψ e ≫ P) w)
    (surjectiveMulVec : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, AevalIdentityCondition C P u :=
  Affine.hEqSpec_2 C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ surjectiveMulVec]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨Affine.specInProof_6 w q, (congrArg (fun f => f q) h.symm :)⟩)

private theorem existsSpec (e : u.comp (algebraMap O C.R) = a) :
    ∃ P : overSpec_6 a ⟶ G, AevalIdentityCondition C P u :=
  ⟨Over.homMk (Affine.specInProof_6 u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← Affine.specIdentity_7, e]
    rfl), rfl⟩

def subringInProof_303 (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def subringInProof_232 {J : Ideal R} (hJImpl : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : subringInProof_303 J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -hJImpl _ (x.2 0) _ (y.2 2) - hJImpl _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem mulEqAdd_46 {J : Ideal R} (hJImpl : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R}
    (hu : u.comp b = o.comp b)
    (hvImpl : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧
        π₂.comp V = v := by
  let π : Fin 3 → subringInProof_303 J →+* R :=
    fun i => (Pi.evalRingHom (fun _ => R) i).comp (subringInProof_303 J).subtype
  refine ⟨subringInProof_303 J, inferInstance, π 0, π 1, π 2, subringInProof_232 hJImpl,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by
      simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
      RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun hvImpl x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => hJImpl _ (m i) _ (m i))

variable [GrpObj G]

theorem AevalIdentityCondition.mul {J : Ideal R} (hJImpl : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : AevalIdentityCondition C (1 : overSpec_6 a ⟶ G) o)
    (hu : AevalIdentityCondition C P u) (hvImpl : AevalIdentityCondition C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x,
      v x - o x ∈ J) :
    ∃ w, AevalIdentityCondition C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, surjectiveMulVec, nil, hσ, u₀, u₁, lamSubmodule, v₀, v₁, v₂⟩ := mulEqAdd_46 hJImpl
    (hu.algebraMapEqA_7.trans ho.algebraMapEqA_7.symm)
      (hvImpl.algebraMapEqA_7.trans ho.algebraMapEqA_7.symm) hu' hv'
  obtain ⟨P', hP⟩ := existsSpec (u := U) rfl
  obtain ⟨Q', hQ⟩ := existsSpec k
  have e : ∀ (ψ : S →+* R) {P Q : overSpec_6 a ⟶ G} {u v}, AevalIdentityCondition C P u →
    AevalIdentityCondition C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, overSpec_7 ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu hvImpl rfl rfl
    exact ⟨hu.algebraMapEqA_7, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq hvImpl]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho hvImpl lamSubmodule v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ lamSubmodule v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu hvImpl (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift surjectiveMulVec nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.isomorphicImpl ((hW.map _ s₀).congr e₀), ho.isomorphicImpl ((hW.map _ s₁).congr e₁),
    hvImpl.isomorphicImpl ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem AevalIdentityCondition.pow {J : Ideal R} (hJImpl : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : AevalIdentityCondition C (1 : overSpec_6 a ⟶ G) o)
    (hu : AevalIdentityCondition C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, AevalIdentityCondition C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul hJImpl hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem pEqOne [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R))
    (hP : P ^ n = 1)
    (red : overSpec_7 (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := Affine.rangeMembership_10 G.hom
  obtain ⟨j, hj⟩ := hC ((1 : overSpec_6 a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, AevalIdentityCondition (C j) (1 : overSpec_6 a ⟶ G) o :=
    Affine.hEqSpec_3 _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, AevalIdentityCondition (C j) P u :=
    Affine.hEqSpec_3 _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1
        (congrArg _ (RingHom.congr_fun (hu.algebraMapEqA_7.trans ho.algebraMapEqA_7.symm) r))
    | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using Ideal.mul_sub_mul_mem I hx hy
  let π := Ideal.Quotient.mk (I * I)
  have h₁ := ho.map π rfl
  rw [comp_one] at h₁
  obtain ⟨w, hw, hw'⟩ := h₁.pow (J := I.map π) (fun x hx y hy => by
    simpa [← Ideal.map_mul, π] using Ideal.mul_mem_mul hx hy) (hu.map π rfl)
    (fun x => (map_sub π _ _).symm ▸ Ideal.mem_map_of_mem π (mem x)) n
  rw [← comp_pow, hP, comp_one] at hw
  have bot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have := hw' ((C j).x l)
      rw [hw.isomorphicImpl h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero,
        sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).isomorphicImpl ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸
    ho)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry MonObj Obj

variable {K : intermediateFieldInProof_5} [NumberField K]

noncomputable abbrev localRingImpl (w : heightOneSpectrum_2 K) : ValuationSubring K :=
  (w.valuation K).valuationSubring

def SmoothModelIsProperCondition_2 (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRingImpl w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specInProof_5 (localRingImpl w).subtype)).mapGrp.obj G)

def NumberFieldCondition_19 : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K),
  SmoothModelIsProperCondition_2 A w → RangePointsCondition A w

noncomputable def abc_and_logarithmicRadicalBound {p : ℕ} [Fact p.Prime] (e : AlgebraicClosureCarrier →+* PadicAlgCl p) :
    ValuationSubring AlgebraicClosureCarrier :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem abcAndLogarithmicRadicalBoundIffIs {p : ℕ} [Fact p.Prime] {e : AlgebraicClosureCarrier →+* PadicAlgCl p} {z : AlgebraicClosureCarrier} :
    z ∈ abc_and_logarithmicRadicalBound e ↔ ‖e z‖ ≤ 1 := Iff.rfl

private theorem isLocalRingIffNorm {p : ℕ} [Fact p.Prime] {e : AlgebraicClosureCarrier →+* PadicAlgCl p}
    {z : abc_and_logarithmicRadicalBound e} :
    z ∈ IsLocalRing.maximalIdeal (abc_and_logarithmicRadicalBound e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem bijectiveEqSubtype {O : ValuationSubring K} {A : OverSpecGrpData K}
    {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (specInProof_5 O.subtype)).mapGrp.obj G)
      {R : ValuationSubring AlgebraicClosureCarrier} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K AlgebraicClosureCarrier).comp O.subtype) :
    ∃ j : (overSpec_6 a ⟶ G.X) →* (overSpec_6 (algebraMap K AlgebraicClosureCarrier) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (overSpec_7 ρ h ≫ x) = overSpec_7 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (specInProof_5 O.subtype)
  let κ : (Over.map (specInProof_5 O.subtype)).obj (overSpec_6 (algebraMap K AlgebraicClosureCarrier)) ⟶ overSpec_6
    a :=
    Over.homMk (specInProof_5 R.subtype) ((Affine.specIdentity_7 _ _).symm.trans
      ((congrArg Affine.specInProof_6 ha).trans (Affine.specIdentity_7 _ _)))
  have : IsDominant (specInProof_5 R.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : overSpec_6 a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (specInProof_5 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = Affine.specInProof_6 (R.subtype.comp a) :=
        (Over.w P).trans ((Over.w κ).symm.trans (Affine.specIdentity_7 _ _).symm)
      obtain ⟨Q, hQ⟩ := Affine.pEqSpec G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := Affine.hEqSpec_4 (Q ≫ G.X.hom)
      have w' : Affine.specInProof_6 (R.subtype.comp a') = Affine.specInProof_6 (R.subtype.comp a) := by
        rw [← w, hQ, Affine.specIdentity_7, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a :=
        RingHom.ext fun z =>
        R.subtype_injective (RingHom.congr_fun (Affine.fEqG_8 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp
      ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ overSpec_7 ρ h = (Over.map _).map (overSpec_7 g h') ≫ κ :=
      Over.OverMorphism.ext ((Affine.specIdentity_7 _ _).symm.trans
        ((congrArg Affine.specInProof_6 e).trans (Affine.specIdentity_7 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem powOneAlgebraMap : NumberFieldCondition_19 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [ExplicitBoundsDimConditionCondition, pow_one] at hg
  have hw : w = PlaceImpl.heightOneSpectrum_5 (E.e.comp (algebraMap K AlgebraicClosureCarrier)) := by
    ext z
    exact E.above z
  let a : localRingImpl w →+* abc_and_logarithmicRadicalBound E.e :=
    ((algebraMap K AlgebraicClosureCarrier).comp (localRingImpl w).subtype).codRestrict _ fun z =>
    (PlaceImpl.valuationIffNorm (E.e.comp (algebraMap K AlgebraicClosureCarrier))).1 (hw ▸ z.2)
  let ρ : abc_and_logarithmicRadicalBound E.e →+* abc_and_logarithmicRadicalBound E.e :=
    ((g.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier).comp (abc_and_logarithmicRadicalBound E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (abcAndLogarithmicRadicalBoundIffIs.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, surjectiveMulVec⟩, nat⟩ := bijectiveEqSubtype φ (a := a) rfl
  obtain ⟨x, hx⟩ := surjectiveMulVec P.overSpec_3
  have e : j (overSpec_7 ρ hρ ≫ x / x) = (g • P - P).overSpec_3 := by
    rw [map_div, nat ρ g.1 hρ (algebraMapIdentity_65 g) rfl, hx]
    rfl
  have one := pEqOne (P := overSpec_7 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using isLocalRingIffNorm.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((Affine.specIdentity_7 _ _).symm.trans
        (congrArg Affine.specInProof_6 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (isLocalRingIffNorm.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open NumberField

def NumberFieldCondition_18 : Prop := ∀ (K : intermediateFieldInProof_5) [NumberField K] (X : OverSpecGrpData K),
  (∃ n, ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), n < E.p → RangePointsCondition X w) ∧
    ∃ S : Finset (heightOneSpectrum_2 K), ∀ w ∉ S, RangePointsCondition X w

theorem valuationIff_4 {K : intermediateFieldInProof_5} {w : heightOneSpectrum_2 K} (E : CharZeroIsAlgClosedCondition_7 w) (n : ℕ) :
    AsIdealCondition w n ↔ E.p ∣ n := by
  rw [AsIdealCondition, E.above, show ((((n : ℤ) : 𝓞 K) : K) : AlgebraicClosureCarrier) = (n : ℤ) from map_intCast
    (algebraMap (𝓞 K) AlgebraicClosureCarrier) n,
    map_intCast, PlaceImpl.padicAlgClEqNorm_2, Padic.norm_intCast_lt_one_iff,
      Int.natCast_dvd_natCast]

theorem grpProper_2 : NumberFieldCondition_18 := by
  intro K _ X
  obtain ⟨m, hm⟩ := Affine.pointsGtDepGt K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : heightOneSpectrum_2 K, ¬ AsIdealCondition w m.factorial → RangePointsCondition X w :=
    fun w hw g ⟨E, hg⟩ n P hn hP =>
    AdditiveOverSpecCarrier.ext (hm E.p E.e (not_le.1 fun le =>
      hw ((valuationIff_4 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (valuationIff_4 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.overSpec_3 hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((valuationIff_4 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end ExplicitAbelianVarieties

end
