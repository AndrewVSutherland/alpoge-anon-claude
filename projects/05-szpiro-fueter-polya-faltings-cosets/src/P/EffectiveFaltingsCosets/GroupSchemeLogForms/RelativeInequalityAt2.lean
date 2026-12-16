module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CutOutInWeight

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace GroupMapIdProjData
variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t}

def IndexCondition (r t : ℕ) (c : Fin (cardCardCarrier r t + 1)) : Prop :=
  (index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none

theorem indexConditionIffIndex (c : Fin (cardCardCarrier r t + 1)) :
    IndexCondition r t c ↔ ∃ b, c = (index r t).symm (b, b, none) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(index r t c).1, (index r t).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext h1 h2)
  · rintro ⟨b, rfl⟩
    simp [IndexCondition]

namespace ModelDerivationCondition
variable (D : E.ModelDerivationCondition) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardCardCarrier r t + 1)) k}

def RelativeInequalityAt {R : Type} [CommRing R] [Algebra k R] (P : E.Pt R) (c : Fin (cardCardCarrier r t + 1))
    (y : Fin (cardCardCarrier r t + 1) → R) : Prop :=
  (IndexCondition r t c ∨ Subsingleton R) ∧ ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (h : T.RelativeInequalityAt (E.proj P) (index r t c).1 x),
    P = D.sec (index r t c).1 R ⟨x, T.relativeInequalityAtIff h⟩ + E.submoduleLeSum (.ofMul u) ∧ y = D.imLmEqReLm (index r t c).1 x u

private theorem secIdentity_4 {R : Type} [CommRing R] [Algebra k R] {P : E.Pt R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.RelativeInequalityAt (E.proj P) b x) :
    ∃ u : Fin t → Rˣ, P = D.sec b R ⟨x, T.relativeInequalityAtIff h⟩ + E.submoduleLeSum (.ofMul u) := by
  have h0 : E.proj (P - D.sec b R ⟨x, T.relativeInequalityAtIff h⟩) = 0 := by
    rw [map_sub, T.ext (D.relativeInequalityAtProj b R ⟨x, T.relativeInequalityAtIff h⟩) h, sub_self]
  obtain ⟨u, hu⟩ := (E.exact _).1 h0
  exact ⟨Additive.toMul u, by rw [ofMul_toMul, hu]; abel⟩

private theorem relativeInequalityAt_35 {R : Type} [CommRing R] [Algebra k R] {P : E.Pt R} {c : Fin (cardCardCarrier r t + 1)}
    {b : Fin (r + 1)} {x : Fin (r + 1) → R} {u : Fin t → Rˣ} (hc : IndexCondition r t c ∨ Subsingleton R)
    (hb : (index r t c).1 = b) (h : T.RelativeInequalityAt (E.proj P) b x) (hP : P = D.sec b R ⟨x, T.relativeInequalityAtIff h⟩ + E.submoduleLeSum (.ofMul u)) :
    D.RelativeInequalityAt P c (D.imLmEqReLm b x u) := by
  subst hb
  exact ⟨hc, x, u, h, hP, rfl⟩

private theorem indexIdentity_14 {R : Type} [CommRing R] [Algebra k R] {Q : T.Pt R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.RelativeInequalityAt Q b x) (u : Fin t → Rˣ) (l : Fin (r + 1)) :
    D.imLmEqReLm b x u ((index r t).symm (b, l, none)) = x l := by
  simp only [imLmEqReLm, Equiv.apply_symm_apply, secEqOne, mul_one, D.relativeInequalityAt_5 b R Q x h]

private theorem indexIdentity_16 {R : Type} [CommRing R] [Algebra k R] {Q : T.Pt R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.RelativeInequalityAt Q b x) (u : Fin t → Rˣ) (j : Fin t) :
    D.imLmEqReLm b x u ((index r t).symm (b, b, some (j, true))) = u j := by
  simp only [imLmEqReLm, Equiv.apply_symm_apply, D.relativeInequalityAt_5 b R Q x h, (T.relativeInequalityAtIff h).1, secInProof, one_mul]

private theorem powIdentity_801 {R : Type} [CommRing R] [Algebra k R] {Q : T.Pt R} {b b' : Fin (r + 1)}
    {x x' : Fin (r + 1) → R} (hx : T.RelativeInequalityAt Q b x) (hx' : T.RelativeInequalityAt Q b' x') {u u' : Fin t → Rˣ}
    (h : D.sec b R ⟨x, T.relativeInequalityAtIff hx⟩ + E.submoduleLeSum (.ofMul u) = D.sec b' R ⟨x', T.relativeInequalityAtIff hx'⟩ + E.submoduleLeSum (.ofMul u')) :
    D.imLmEqReLm b x u = x b' ^ (D.N + 1) • D.imLmEqReLm b' x' u' := by
  have hd : D.sec b R ⟨x, T.relativeInequalityAtIff hx⟩ - D.sec b' R ⟨x', T.relativeInequalityAtIff hx'⟩ = E.submoduleLeSum (.ofMul (u' / u)) := by
    rw [ofMul_div, map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hxx := T.hXIdentity hx hx'
  funext c
  have hp : secInProof u' (index r t c).2.2 = secInProof (u' / u) (index r t c).2.2 * secInProof u (index r t c).2.2 := by
    rw [← mulIdentity_429, div_mul_cancel]
  simp only [imLmEqReLm, Pi.smul_apply, smul_eq_mul]
  rw [D.finiteIndexInProof_4 b b' R Q x x' hx hx' _ hd, hp, congrFun hxx (index r t c).2.1, Pi.smul_apply, smul_eq_mul]
  ring

section
variable (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hV : D.CardFilterCardCondition ρ') (hC : D.CutOutInWeightImpl ρ')
include hT hV hC

theorem aevalIdentity_605 {R : Type} [CommRing R] [Algebra k R] {P : E.Pt R} {j x} (h : D.RelativeInequalityAt P j x) :
    x j = 1 ∧ ∀ i, aeval x (ρ' i) = 0 := by
  obtain ⟨hc, x0, u, h0, -, rfl⟩ := h
  refine ⟨?_, hV R _ x0 u (T.relativeInequalityAtIff h0).1 (T.relativeInequalityAtIff h0).2⟩
  rcases hc with hc | hc
  · have hj : j = (index r t).symm ((index r t j).1, (index r t j).1, none) :=
      (index r t).injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Prod.ext hc.1 hc.2))
    have h2 := D.indexIdentity_14 h0 u (index r t j).1
    rw [← hj] at h2
    rw [h2, (T.relativeInequalityAtIff h0).1]
  · exact Subsingleton.elim _ _

theorem indexCondition {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : E.Pt R} {j x} (h : D.RelativeInequalityAt P j x) :
    IndexCondition r t j :=
  h.1.resolve_right (not_subsingleton R)

theorem existsRelativeInequalityAt_7 {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (cardCardCarrier r t + 1) → R}
    (hj : IndexCondition r t j) (h1 : x j = 1) (h0 : ∀ i, aeval x (ρ' i) = 0) : ∃ P : E.Pt R, D.RelativeInequalityAt P j x := by
  obtain ⟨b, rfl⟩ := (indexConditionIffIndex j).1 hj
  obtain ⟨x0, u, hb, hρ, rfl⟩ := hC R b x h1 h0
  have hsecImpl : T.RelativeInequalityAt (E.proj (D.sec b R ⟨x0, hb, hρ⟩ + E.submoduleLeSum (.ofMul u))) b x0 := by
    rw [map_add, (E.exact (E.submoduleLeSum (.ofMul u))).2 ⟨_, rfl⟩, add_zero]
    exact D.relativeInequalityAtProj b R _
  exact ⟨_, D.relativeInequalityAt_35 (Or.inl hj) (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) hsecImpl rfl⟩

theorem xEqY_19 {R : Type} [CommRing R] [Algebra k R] {P Q : E.Pt R} {j x} (hP : D.RelativeInequalityAt P j x) (hQ : D.RelativeInequalityAt Q j x) :
    P = Q := by
  obtain ⟨-, x0, u, h0, hP, rfl⟩ := hP
  obtain ⟨-, x1, u1, h1, hQ, hxy⟩ := hQ
  have hx : x0 = x1 := funext fun l => by
    have := congrFun hxy ((index r t).symm ((index r t j).1, l, none))
    rwa [D.indexIdentity_14 h0 u, D.indexIdentity_14 h1 u1] at this
  subst hx
  have hu : u = u1 := funext fun m => Units.ext (by
    have := congrFun hxy ((index r t).symm ((index r t j).1, (index r t j).1, some (m, true)))
    rwa [D.indexIdentity_16 h0 u, D.indexIdentity_16 h1 u1] at this)
  subst hu
  exact hP.trans hQ.symm

theorem xIdentity_152 {R : Type} [CommRing R] [Algebra k R] {P : E.Pt R} {i j x y} (hx : D.RelativeInequalityAt P j x)
    (hy : D.RelativeInequalityAt P i y) : x = x i • y := by
  have hy1 := (D.aevalIdentity_605 hT hV hC hy).1
  obtain ⟨-, x0, u, h0, hP0, rfl⟩ := hx
  obtain ⟨-, x1, u1, h1, hP1, rfl⟩ := hy
  rw [D.powIdentity_801 h0 h1 (hP0.symm.trans hP1), Pi.smul_apply, hy1, smul_eq_mul, mul_one]

theorem relativeInequalityAt_34 {R : Type} [CommRing R] [Algebra k R] {P : E.Pt R} {i j x} {u : R} (hi : IndexCondition r t i)
    (hx : D.RelativeInequalityAt P j x) (hu : u * x i = 1) : D.RelativeInequalityAt P i (u • x) := by
  obtain ⟨-, x0, w, h0, hP0, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := (indexConditionIffIndex i).1 hi
  have hib : index r t ((index r t).symm (b', b', none)) = (b', b', none) := Equiv.apply_symm_apply _ _
  have hxi : D.imLmEqReLm (index r t j).1 x0 w ((index r t).symm (b', b', none)) = x0 b' ^ (D.N + 1) := by
    simp only [imLmEqReLm, hib, D.hMvPolynomialIdentity, secEqOne, mul_one, map_pow, aeval_X]
    ring
  rw [hxi] at hu
  have h1 := T.smul (hT b') h0 (show u * x0 b' ^ D.N * x0 b' = 1 by rw [← hu]; ring)
  obtain ⟨w1Impl, hP1⟩ := D.secIdentity_4 h1
  rw [D.powIdentity_801 h0 h1 (hP0.symm.trans hP1), smul_smul, hu, one_smul]
  exact D.relativeInequalityAt_35 (Or.inl hi) (congrArg Prod.fst hib) h1 hP1

theorem relativeInequalityAtGt {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : E.Pt R}
    {j x} (h : D.RelativeInequalityAt P j x) : D.RelativeInequalityAt (E.map f P) j fun l => f (x l) := by
  obtain ⟨hc, x0, u, h0, hP, rfl⟩ := h
  have h1 : T.RelativeInequalityAt (E.proj (E.map f P)) (index r t j).1 fun l => f (x0 l) := by
    rw [E.proj_map]
    exact T.relativeInequalityAtIff_2 f h0
  have hP1 : E.map f P = D.sec (index r t j).1 S ⟨_, T.relativeInequalityAtIff h1⟩ +
      E.submoduleLeSum (.ofMul fun m => Units.map (f : R →* S) (u m)) := by
    conv_lhs => rw [hP, map_add, E.carrierInProof_6, D.hSecEqC _ R S f _ ⟨_, T.relativeInequalityAtIff h1⟩ fun l => rfl]
  have hc' : IndexCondition r t j ∨ Subsingleton S := hc.imp id fun hR =>
    subsingleton_of_zero_eq_one (by simpa using congrArg f (@Subsingleton.elim R hR 0 1))
  have hu : ∀ ε, secInProof (fun m => Units.map (f : R →* S) (u m)) ε = f (secInProof u ε) :=
    unitsIdentity_3 (f : R →+* S) u
  convert D.relativeInequalityAt_35 hc' rfl h1 hP1 using 1
  funext c
  simp only [imLmEqReLm, map_mul, hu]
  rw [comp_aeval_apply]

theorem existsRelativeInequalityAt_8 {L : Type} [Field L] [Algebra k L] (P : E.Pt L) : ∃ j x, D.RelativeInequalityAt P j x := by
  obtain ⟨b, x0, h0⟩ := T.cover (E.proj P)
  obtain ⟨u, hP⟩ := D.secIdentity_4 h0
  exact ⟨_, _, D.relativeInequalityAt_35 (Or.inl ((indexConditionIffIndex _).2 ⟨b, rfl⟩))
    (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h0 hP⟩

theorem relativeInequalityAtIffTop_3 {R : Type} [CommRing R] [Algebra k R] (P : E.Pt R) (j) : ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, D.RelativeInequalityAt (E.map f P) j y) ↔ I.map f = ⊤ := by
  by_cases hj : IndexCondition r t j
  · obtain ⟨I, hI⟩ := T.isOpen (E.proj P) (index r t j).1
    refine ⟨I, fun S _ _ f => ?_⟩
    rw [← hI S f]
    constructor
    · rintro ⟨y, -, x0, u, h0, -, -⟩
      rw [E.proj_map] at h0
      exact ⟨x0, h0⟩
    · rintro ⟨x0, h0⟩
      rw [← E.proj_map] at h0
      obtain ⟨u, hP⟩ := D.secIdentity_4 h0
      exact ⟨_, D.relativeInequalityAt_35 (Or.inl hj) rfl h0 hP⟩
  · refine ⟨⊥, fun S _ _ f => ?_⟩
    rw [Ideal.map_bot]
    constructor
    · rintro ⟨y, hc, -⟩
      haveI := hc.resolve_left hj
      exact (Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _)
    · intro htop
      haveI : Subsingleton S := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1 htop)).symm
      obtain ⟨I, hI⟩ := T.isOpen (E.proj (E.map f P)) (index r t j).1
      obtain ⟨x0, h0⟩ := (hI S (AlgHom.id k S)).2
        ((Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _))
      rw [T.map_id] at h0
      obtain ⟨u, hP⟩ := D.secIdentity_4 h0
      exact ⟨_, D.relativeInequalityAt_35 (Or.inr inferInstance) rfl h0 hP⟩

end

def group (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hV : D.CardFilterCardCondition ρ') (hC : D.CutOutInWeightImpl ρ') : MvPolynomialGroupMapIdDualNumberData ρ' where
  Pt := E.Pt
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  CommGroupTopologicalSpaceOpenData := IndexCondition r t
  RelativeInequalityAt := D.RelativeInequalityAt
  relativeInequalityAtIff := D.aevalIdentity_605 hT hV hC
  rangeInProof := D.indexCondition hT hV hC
  existsRelativeInequalityAt := D.existsRelativeInequalityAt_7 hT hV hC
  ext := D.xEqY_19 hT hV hC
  hXIdentity := D.xIdentity_152 hT hV hC
  smul := D.relativeInequalityAt_34 hT hV hC
  relativeInequalityAtIff_2 := D.relativeInequalityAtGt hT hV hC
  cover := D.existsRelativeInequalityAt_8 hT hV hC
  isOpen := D.relativeInequalityAtIffTop_3 hT hV hC

end ModelDerivationCondition
end GroupMapIdProjData
end Corollaries.LogCotangent
