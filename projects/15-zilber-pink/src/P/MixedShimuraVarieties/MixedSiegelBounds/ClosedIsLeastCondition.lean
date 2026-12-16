import P.MixedShimuraVarieties.CutOutByForms.TransitionMap
import P.MixedShimuraVarieties.JacobiForms.OrderReductionHypotheses
import P.SiegelModularVarieties.UniformOptimalBounds.ClosedCondition

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.BaseSubalgebraCondition
open Matrix Complex SiegelModularVarieties MvPolynomial OptimalSubvarieties OptimalSubvarieties.JacobiForms
variable {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {θ : A' → κ → ℂ} {σ : A → A'}

section
variable {𝓕 : Set (A → ℂ)} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'} (h : K.CsSupLeCsSupUnionEqRightTheory.OrderReductionHypotheses X 𝓕 X' 𝓕' φ) {setInProof_3 : Set A' → Prop}
include h
theorem isLeastInclusion {W S : Set A} (cW : F.ClosedImpl X 𝓕 W) (cS : F.ClosedImpl X 𝓕 S)
    (l : IsLeast {S' | setInProof_3 S' ∧ φ W ⊆ S'} (φ S)) : IsLeast {S | (F.ClosedImpl X 𝓕 S ∧ setInProof_3 (φ S)) ∧ W ⊆ S} S :=
  ⟨⟨⟨cS, l.1.1⟩, K.CsSupLeCsSupUnionEqRightTheory.reflImpl h cW cS l.1.2⟩, fun _ x => K.CsSupLeCsSupUnionEqRightTheory.reflImpl h cS x.1.1 (l.2 ⟨x.1.2, K.CsSupLeCsSupUnionEqRightTheory.mono h x.2⟩)⟩
theorem closedConditionClosed (no : F.EmptyClosedUnionDimData X' 𝓕') (topIdentity_2 : F.ClosedConditionIsLeastCondition X' 𝓕' setInProof_3) (isLeastInProof : F.EmptyClosedUnionDimData X 𝓕)
    (hClosedGt : F.ClosedConditionIsLeastCondition X 𝓕 fun S => F.ClosedImpl X 𝓕 S ∧ setInProof_3 (φ S)) (sY : setInProof_3 (φ X)) {V W : Set A} (cVImpl : F.ClosedImpl X 𝓕 V)
    (o : F.Optimal X 𝓕 (fun S => F.ClosedImpl X 𝓕 S ∧ setInProof_3 (φ S)) V W) : F.Optimal X' 𝓕' setInProof_3 (φ V) (φ W) := by
  have differentiableOnGtEval : ∀ W, F.Subvariety X 𝓕 W →
      F.defect X' 𝓕' setInProof_3 (φ W) = F.defect X 𝓕 (fun S => F.ClosedImpl X 𝓕 S ∧ setInProof_3 (φ S)) W := fun W s => by
    obtain ⟨S', l⟩ := topIdentity_2.2 _ ((K.CsSupLeCsSupUnionEqRightTheory.closedConditionIff h s.1).1 s)
    obtain ⟨S, c, rfl⟩ := K.CsSupLeCsSupUnionEqRightTheory.surjectiveMvPolynomial h (topIdentity_2.1 _ l.1.1).1 (l.2 ⟨sY, (K.CsSupLeCsSupUnionEqRightTheory.evalDistinct h s.1).2⟩)
    unfold F.defect
    rw [K.CsSupLeCsSupUnionEqRightTheory.sInfEqDim no.bdd topIdentity_2.1 l, K.CsSupLeCsSupUnionEqRightTheory.sInfEqDim isLeastInProof.bdd hClosedGt.1 (isLeastInclusion h s.1 c l), K.CsSupLeCsSupUnionEqRightTheory.trdegEqAlgebraicIndependent h c,
      K.CsSupLeCsSupUnionEqRightTheory.trdegEqAlgebraicIndependent h s.1]
  refine ⟨(K.CsSupLeCsSupUnionEqRightTheory.closedConditionIff h o.1.1).1 o.1, K.CsSupLeCsSupUnionEqRightTheory.mono h o.2.1, fun W' x y z => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := K.CsSupLeCsSupUnionEqRightTheory.surjectiveMvPolynomial h x.1 (z.trans (K.CsSupLeCsSupUnionEqRightTheory.evalDistinct h cVImpl).2)
  have s := (K.CsSupLeCsSupUnionEqRightTheory.closedConditionIff h c).2 x
  rw [differentiableOnGtEval W o.1, differentiableOnGtEval W₁ s]
  exact o.2.2 W₁ s ((K.CsSupLeCsSupUnionEqRightTheory.iffMonoRefl h o.1.1 c).2 y) (K.CsSupLeCsSupUnionEqRightTheory.reflImpl h c cVImpl z)
end

def ClosedIsLeastCondition (X : Set A) (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A') (setInProof_3 : Set A' → Prop) (setInProof_8 : Set (A → ℂ))
    (setInProof_10 : Set A → Prop) (R : A → A → Prop) (𝒟 : Set (Set A)) : Prop := ∀ V, F.ClosedImpl X setInProof_8 V →
  F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) V ∧ ∀ W₀, F.Optimal X setInProof_8 setInProof_10 V W₀ →
    (∃ W', F.Optimal X' (F.isHomogeneousIdentity θ) setInProof_3 (up X' θ σ V) W' ∧ W₀ = isGaloisLeFinrank R {p ∈ X | σ p ∈ W'} ∧ ∀ D ∈ 𝒟,
      IsLeast {S | setInProof_3 S ∧ W' ⊆ S} (up X' θ σ D) → IsLeast {S | setInProof_10 S ∧ W₀ ⊆ S} (isGaloisLeFinrank R D)) ∧
    ∀ p ∈ W₀, ∃ W', F.Optimal X' (F.isHomogeneousIdentity θ) setInProof_3 (up X' θ σ V) W' ∧ σ p ∈ W' ∧ F.dim X' (F.isHomogeneousIdentity θ) W' = F.dim X setInProof_8 W₀

theorem topIdentity_21 (n1 : F.submoduleMatrix) (k3 : F.subgroupInProof_7) (tr : BijOnClosedCondition) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {setInProof_3 : Set A' → Prop} {setInProof_8 : Set (A → ℂ)} {setInProof_10 : Set A → Prop} {R : A → A → Prop}
    (no : F.EmptyClosedUnionDimData X' (F.isHomogeneousIdentity θ)) (topIdentity_2 : F.ClosedConditionIsLeastCondition X' (F.isHomogeneousIdentity θ) setInProof_3)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : setInProof_3 (up X' θ σ X))
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.ClosedImpl X' (F.isHomogeneousIdentity θ) W → F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (singleMembership : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, IdealIndRenameBindData (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, IdealIndRenameBindData (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ setInProof_8, F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.isHomogeneousIdentity θ, ∃ f ∈ setInProof_8, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, setInProof_10 S ↔ ∃ D ∈ 𝒟, S = isGaloisLeFinrank R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, setInProof_3 S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    ClosedIsLeastCondition X X' θ σ setInProof_3 setInProof_8 setInProof_10 R 𝒟 := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, IdealIndRenameBindData (θ (σ p)) (θ (σ q)) → IdealIndRenameBindData (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((ackMembershipMembership (mv γ hγ _ (detLogIff ne u)) hp hq e).2 ⟨hp, u, oneNeZeroOneSmul _⟩).2.2
  have ratFunc_6 := (topIdentity_2.1 _ sY).1
  have mvPolynomialBound_4 : ∀ 𝓕 : Set (A → ℂ), F.ClosedImpl X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have isUnitDet : ∀ W, F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (mvPolynomialIffEven m c h.1).1 h.2, fun h => ⟨computableGtSub c h, (mvPolynomialIffEven m c (computableGtSub c h)).2 h⟩⟩
  have mulNotMemNonunits : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  have hy : K.CsSupLeCsSupUnionEqRightTheory.OrderReductionHypotheses X (F.isHomogeneousIdentity fun p => θ (σ p)) X' (F.isHomogeneousIdentity θ) (up X' θ σ) := K.CsSupLeCsSupUnionEqRightTheory.OrderReductionHypotheses.mk
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨closedInProof_3 ratFunc_6 c, mulNotMemNonunits W (computableGtSub c)⟩, fun W c W₁ c₁ e => by rw [← isUnitDet W c, e, isUnitDet W₁ c₁],
      fun W' c => ⟨_, transitionMapImpl m c.1, closedMem m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := transitionMapImpl m (no.union _ _ (closedInProof_3 ratFunc_6 c) (closedInProof_3 ratFunc_6 c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [isUnitDet W c, isUnitDet W₁ c₁] at this)
    (by simpa using transitionMapImpl m no.empty) (mvPolynomialBound_4 _)
  obtain ⟨isLeastInProof, hClosedGt, -, -⟩ := tr A A' X (F.isHomogeneousIdentity fun p => θ (σ p))
    (fun S => F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) S ∧ setInProof_3 (up X' θ σ S)) X' _ setInProof_3 (up X' θ σ) no topIdentity_2 ⟨mvPolynomialBound_4 _, sY⟩
    hy.U hy.e hy.B hy.Uc hy.c0 fun _ => Iff.rfl
  have lieLeNorm : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, isGaloisLeFinrank R W = F.inrBound a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have ssImpl : ∀ W ⊆ X, W ⊆ F.inrBound a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, subgroupInProof_16, singleMembership⟩ := singleMembership
  have tendstoGtCoeff : ∀ W, F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(subgroupInProof_16.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := singleMembership γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (computableGtSub c hp)
        have v := (lieLeNorm _ he p (computableGtSub c hp)).2
        exact ⟨_, (ackMembershipMembership c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (ackMembershipMembership c (computableGtSub c hp) (am _ he _ (computableGtSub c hp)) (z _ (computableGtSub c hp))).2 hp, k p (computableGtSub c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (closedInProof_3 ratFunc_6 c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (computableGtSub c hq), by rw [(lieLeNorm γ hγ q (computableGtSub c hq)).1]; exact (mvPolynomialIffEven m c (computableGtSub c hq)).2 hq⟩
      · exact fun h => ⟨_, (mvPolynomialIffEven m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (lieLeNorm γ hγ p h.1).2⟩
  have subfieldIff : ∀ W, F.ClosedImpl X setInProof_8 W ↔ F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) W ∧ F.inrBound a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨closedInProof_2 (computableGtSub c) fun p hp n => ?_, Set.Subset.antisymm ?_ (ssImpl W (computableGtSub c))⟩
      · obtain ⟨f, hf, z, nz⟩ := valueNeZero_41 c hp n
        obtain ⟨h, x, y, w⟩ := valueNeZero_41 (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨computableGtSub c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine closedInProof_2 (computableGtSub c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((k3 A κ X _).1 W c).2.2
        (((subgroupInProof_16.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (lieLeNorm γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.isHomogeneousIdentity θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (computableGtSub c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (computableGtSub c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := singleMembership _ (Γ.inv_mem hγ)
      have := (evalIff_2 mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have mulBoundInProof : ∀ D ⊆ X, F.inrBound a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.inrBound a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, oneNeZeroOneSmul _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  intro V cVImpl
  refine ⟨((subfieldIff V).1 cVImpl).1, fun W₀ o => ?_⟩
  obtain ⟨⟨W, w1Impl, w2Impl, submoduleExpSym⟩, submoduleInProof_20⟩ := SiegelOptimalBounds.naturalInProof_48.isLeastEqDim
    (subMembershipSubalgebra := fun S => F.ClosedImpl X (F.isHomogeneousIdentity fun p => θ (σ p)) S ∧ setInProof_3 (up X' θ σ S)) (setInProof_3 := setInProof_10) subfieldIff n1 isLeastInProof ac tendstoGtCoeff
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (mulNotMemNonunits S (computableGtSub c))).1 s
      have c' := (tendstoGtCoeff S c).2 γ hγ
      refine ⟨c', (s1 _ (mulNotMemNonunits _ (computableGtSub c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((mvPolynomialIffEven m c (computableGtSub c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (computableGtSub c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (mvPolynomialIffEven m c u).1 (e.symm.subset ⟨m p u, p, hp, oneNeZeroOneSmul _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (mulNotMemNonunits D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨transitionMapImpl m (topIdentity_2.1 _ s).1, by rwa [closedMem m (topIdentity_2.1 _ s).1 (mulNotMemNonunits D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, mulBoundInProof D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (mulNotMemNonunits S (computableGtSub c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← mulBoundInProof D (dX D hD).1, ← e', isUnitDet S c]⟩⟩) hClosedGt cVImpl o
  have tr := fun W => closedConditionClosed hy no topIdentity_2 isLeastInProof hClosedGt sY ((subfieldIff V).1 cVImpl).1 (W := W)
  refine ⟨⟨_, tr W w1Impl, by rw [isUnitDet W w1Impl.1.1, hs W (computableGtSub w1Impl.1.1), w2Impl], fun D hD h => ?_⟩, fun p hp => ?_⟩
  · have c := (topIdentity_2.1 _ h.1.1).1
    have e := closedMem m c (mulNotMemNonunits D (dX D hD).1)
    rw [hs D (dX D hD).1, ← mulBoundInProof D (dX D hD).1]
    exact submoduleExpSym _ (isLeastInclusion hy w1Impl.1.1 (transitionMapImpl m c) (by rwa [e]))
  · obtain ⟨W, x, y, z⟩ := submoduleInProof_20 p hp
    exact ⟨_, tr W x, (mvPolynomialIffEven m x.1.1 (computableGtSub x.1.1 y)).2 y, (K.CsSupLeCsSupUnionEqRightTheory.trdegEqAlgebraicIndependent hy x.1.1).symm.trans z⟩
end MixedSiegelBounds.BaseSubalgebraCondition
