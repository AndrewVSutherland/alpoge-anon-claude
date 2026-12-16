import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.EtaleCoordinates

namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry GaloisIsCommMonObjOfIsProperOfTheory AlgebraicNumberSetting.MulLeProductMapTheory MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))} {C : EtaleCoordinates G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : spec a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def AevalIdentityCondition (P : spec a ⟶ G) (u : C.R →+* R) : Prop := P.left = aevalIdentity_2 u ≫ C.ι

theorem AevalIdentityCondition.algebraMapEqA_7 (h : AevalIdentityCondition C P u) : u.comp (algebraMap O C.R) = a :=
  fEqG_5 (by
    rw [aevalIdentityIdentity_19, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem AevalIdentityCondition.isomorphicImpl (h : AevalIdentityCondition C P u) (h' : AevalIdentityCondition C P v) : u = v :=
  wIdentity_12 C.ι (h.symm.trans h')

theorem AevalIdentityCondition.eq (h : AevalIdentityCondition C P u) (h' : AevalIdentityCondition C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem AevalIdentityCondition.map (h : AevalIdentityCondition C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    AevalIdentityCondition C (specInProof_8 ψ e ≫ P) (ψ.comp u) := by
  change aevalIdentity_2 ψ ≫ P.left = _
  rw [aevalIdentityIdentity_19, Category.assoc]
  exact congrArg _ h

theorem AevalIdentityCondition.congr (h : AevalIdentityCondition C P u) (e : P = Q) : AevalIdentityCondition C Q u := e ▸ h

theorem AevalIdentityCondition.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : AevalIdentityCondition C (specInProof_8 ψ e ≫ P) w)
    (surjectiveMulVec : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, AevalIdentityCondition C P u :=
  idealBound_2 C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ surjectiveMulVec]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨aevalIdentity_2 w q, (congrArg (fun f => f q) h.symm :)⟩)

theorem existsSpec (e : u.comp (algebraMap O C.R) = a) : ∃ P : spec a ⟶ G, AevalIdentityCondition C P u :=
  ⟨Over.homMk (aevalIdentity_2 u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← aevalIdentityIdentity_19, e]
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

theorem mulEqAdd_46 {J : Ideal R} (hJImpl : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R} (hu : u.comp b = o.comp b)
    (hvImpl : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧ π₂.comp V = v := by
  let π : Fin 3 → subringInProof_303 J →+* R := fun i => (Pi.evalRingHom (fun _ => R) i).comp (subringInProof_303 J).subtype
  refine ⟨subringInProof_303 J, inferInstance, π 0, π 1, π 2, subringInProof_232 hJImpl,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun hvImpl x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => hJImpl _ (m i) _ (m i))

variable [GrpObj G]

theorem AevalIdentityCondition.mul {J : Ideal R} (hJImpl : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (ho : AevalIdentityCondition C (1 : spec a ⟶ G) o)
    (hu : AevalIdentityCondition C P u) (hvImpl : AevalIdentityCondition C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ w, AevalIdentityCondition C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, surjectiveMulVec, nil, hσ, u₀, u₁, lamSubmodule, v₀, v₁, v₂⟩ := mulEqAdd_46 hJImpl
    (hu.algebraMapEqA_7.trans ho.algebraMapEqA_7.symm) (hvImpl.algebraMapEqA_7.trans ho.algebraMapEqA_7.symm) hu' hv'
  obtain ⟨P', hP⟩ := existsSpec (u := U) rfl
  obtain ⟨Q', hQ⟩ := existsSpec k
  have e : ∀ (ψ : S →+* R) {P Q : spec a ⟶ G} {u v}, AevalIdentityCondition C P u → AevalIdentityCondition C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, specInProof_8 ψ s ≫ (P' * Q') = P * Q := by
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
  rw [hu.isomorphicImpl ((hW.map _ s₀).congr e₀), ho.isomorphicImpl ((hW.map _ s₁).congr e₁), hvImpl.isomorphicImpl ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem AevalIdentityCondition.pow {J : Ideal R} (hJImpl : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) (ho : AevalIdentityCondition C (1 : spec a ⟶ G) o)
    (hu : AevalIdentityCondition C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, AevalIdentityCondition C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul hJImpl hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem pEqOne [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R)) (hP : P ^ n = 1)
    (red : specInProof_8 (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := mvPolynomialNeEqn G.hom
  obtain ⟨j, hj⟩ := hC ((1 : spec a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, AevalIdentityCondition (C j) (1 : spec a ⟶ G) o := secEqVolume _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, AevalIdentityCondition (C j) P u := secEqVolume _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1 (congrArg _ (RingHom.congr_fun (hu.algebraMapEqA_7.trans ho.algebraMapEqA_7.symm) r))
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
      rw [hw.isomorphicImpl h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero, sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).isomorphicImpl ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸ ho)

end ExplicitAbelianVarieties
