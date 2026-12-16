module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomialHomogeneousCondition
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalToRingHomConditionGroup
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace CorollariesLogCotangentCondition_27

def idealMvPolynomial_12 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (insert (MvPolynomial.X b - 1) (Set.range σ))

def mvPolynomialInProof_429 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type} [CommRing R]
    [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0) :
    MvPolynomial (Fin (n + 1)) k ⧸ idealMvPolynomial_12 σ b →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    have hle : idealMvPolynomial_12 σ b ≤ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] R) := by
      rw [idealMvPolynomial_12, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.2 (by simp [hxb])
      · exact RingHom.mem_ker.2 (hx j)
    exact RingHom.mem_ker.1 (hle ha)

theorem mvPolynomialEqAeval_44 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type}
    [CommRing R] [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0)
    (p : MvPolynomial (Fin (n + 1)) k) : mvPolynomialInProof_429 σ b x hxb hx (Ideal.Quotient.mk _ p) = aeval x p :=
  rfl

theorem idealEqZero {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    (Ideal.Quotient.mk (idealMvPolynomial_12 σ b) (MvPolynomial.X b) = 1) ∧
      ∀ j, aeval (fun l => Ideal.Quotient.mk (idealMvPolynomial_12 σ b) (MvPolynomial.X l)) (σ j) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (idealMvPolynomial_12 σ b)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← AevalToRingHomCondition.idealEqAeval_2, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem spaceNeZero {T : MvPolynomialGroupMapIdDualNumberData ρ} (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) {t : ℕ} (E : GroupMapIdProjData T t)
    (b : Fin (r + 1)) : ∃ (m : ℕ) (g a : Fin m → MvPolynomial (Fin (r + 1)) k),
      (∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
        ∑ i, aeval x (a i) * aeval x (g i) = 1) ∧
      ∀ i (R : Type) [CommRing R] [Algebra k R] (P : T.Pt R) (x : Fin (r + 1) → R), T.RelativeInequalityAt P b x →
        IsUnit (aeval x (g i)) → ∃ Q : E.Pt R, E.proj Q = P := by
  classical
  obtain ⟨hProjMap, hx₀⟩ := idealEqZero ρ b
  obtain ⟨P₀, hP₀⟩ := T.existsRelativeInequalityAt (hT b) hProjMap hx₀
  obtain ⟨s, hs, hQ⟩ := E.lift P₀
  obtain ⟨t', htsImpl, ht1Impl⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hs)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 ht1Impl
  let e := t'.equivFin
  refine ⟨t'.card, fun i => (Ideal.Quotient.mk_surjective (e.symm i).1).choose,
    fun i => (Ideal.Quotient.mk_surjective (c (e.symm i))).choose, ?_, ?_⟩
  · intro R _ _ x hxb hx
    have key : ∀ p, aeval x p = mvPolynomialInProof_429 ρ b x hxb hx (Ideal.Quotient.mk _ p) := fun p => rfl
    simp only [key, (Ideal.Quotient.mk_surjective _).choose_spec]
    rw [← map_one (mvPolynomialInProof_429 ρ b x hxb hx), ← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  · intro i R _ _ P x hx hu
    obtain ⟨hxb, aevalInProof_91⟩ := T.relativeInequalityAtIff hx
    obtain ⟨Q, hQ'⟩ := hQ _ (htsImpl (e.symm i).2)
    have logHeightLeFinrank : IsUnit (mvPolynomialInProof_429 ρ b x hxb aevalInProof_91 (e.symm i).1) := by
      rw [← (Ideal.Quotient.mk_surjective (e.symm i).1).choose_spec, mvPolynomialEqAeval_44]
      exact hu
    let φ := IsLocalization.Away.liftAlgHom (S := Localization.Away (e.symm i).1) _ logHeightLeFinrank
    have hφ : φ.comp (IsScalarTower.toAlgHom k _ (Localization.Away (e.symm i).1)) =
        mvPolynomialInProof_429 ρ b x hxb aevalInProof_91 := by
      ext a
      simp [φ, IsLocalization.Away.liftAlgHom_apply]
    refine ⟨E.map φ Q, ?_⟩
    rw [E.proj_map, hQ', T.map_map, hφ]
    have h := T.relativeInequalityAtIff_2 (mvPolynomialInProof_429 ρ b x hxb aevalInProof_91) hP₀
    have hxx : (fun l => mvPolynomialInProof_429 ρ b x hxb aevalInProof_91 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = x :=
      funext fun l => by rw [mvPolynomialEqAeval_44, aeval_X]
    rw [hxx] at h
    exact T.ext h hx

def groupInProof (F : AevalToRingHomCondition ρ) (hρ : Homogeneous ρ) {T : MvPolynomialGroupMapIdDualNumberData ρ} (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) {t : ℕ}
    (E : GroupMapIdProjData T t) : GroupMapIdProjData (F.group hρ T hT) t where
  Pt := E.Pt
  group := E.group
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  proj := E.proj
  proj_map := E.proj_map
  submoduleLeSum := E.submoduleLeSum
  carrierInProof_6 := E.carrierInProof_6
  hInjectiveIdentity h := E.hInjectiveIdentity h
  exact := E.exact
  lift := E.lift

theorem groupInProof_2 (F : AevalToRingHomCondition ρ) (hρ : Homogeneous ρ) {T : MvPolynomialGroupMapIdDualNumberData ρ} (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j)
    {t : ℕ} (E : GroupMapIdProjData T t)
    (hE : ∀ d (R : Type) [CommRing R] [Algebra k R] (P : T.Pt R) (x : Fin (r + 1) → R), T.RelativeInequalityAt P (F.chartImpl d) x →
      IsUnit (aeval x (F.Φ d)) → ∃ Q : E.Pt R, E.proj Q = P) :
    (groupInProof F hρ hT E).PrimeWittVectorCondition_13 := by
  intro d
  obtain ⟨distMvPolynomial, hz⟩ := idealEqZero F.valueEqZero_46 d
  obtain ⟨P₀, hP₀⟩ := (F.group hρ T hT).existsRelativeInequalityAt trivial distMvPolynomial hz
  obtain ⟨-, x, u, hx, hzu⟩ := id hP₀
  have hu : IsUnit (aeval x (F.Φ d)) := IsUnit.of_mul_eq_one_right u (by rw [← hzu d]; exact distMvPolynomial)
  obtain ⟨Q₀, inrInProof_38⟩ := hE d _ P₀ x hx hu
  refine ⟨fun R _ _ z => E.map (mvPolynomialInProof_429 F.valueEqZero_46 d z.1 z.2.1 z.2.2) Q₀, ?_, ?_⟩
  · intro R _ _ z
    change (F.group hρ T hT).RelativeInequalityAt (E.proj (E.map _ Q₀)) d z.1
    rw [E.proj_map, inrInProof_38]
    have h := (F.group hρ T hT).relativeInequalityAtIff_2 (mvPolynomialInProof_429 F.valueEqZero_46 d z.1 z.2.1 z.2.2) hP₀
    have hzzImpl : (fun l => mvPolynomialInProof_429 F.valueEqZero_46 d z.1 z.2.1 z.2.2 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = z.1 :=
      funext fun l => by rw [mvPolynomialEqAeval_44, aeval_X]
    rw [hzzImpl] at h
    exact h
  · intro R S _ _ _ _ f z y hzy
    change E.map f (E.map _ Q₀) = E.map _ Q₀
    rw [E.map_map]
    have hcomp : f.comp (mvPolynomialInProof_429 F.valueEqZero_46 d z.1 z.2.1 z.2.2) = mvPolynomialInProof_429 F.valueEqZero_46 d y.1 y.2.1 y.2.2 := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, mvPolynomialEqAeval_44, aeval_X, hzy l]
    rw [hcomp]

theorem coverEqZeroOrPos {T : MvPolynomialGroupMapIdDualNumberData ρ} {m : Fin (r + 1) → ℕ} (a g : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1) : Nonempty (Σ b, Fin (m b)) := by
  obtain ⟨j, x, hx⟩ := T.cover (0 : T.Pt k)
  obtain ⟨hxj, aevalInProof_91⟩ := T.relativeInequalityAtIff hx
  have h := hga j k x hxj aevalInProof_91
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h zero_ne_one
  · exact ⟨⟨j, ⟨0, h0⟩⟩⟩

end CorollariesLogCotangentCondition_27

theorem GroupMapIdProjData.mvPolynomialIdentity_182 (hρ : Homogeneous ρ) {T : MvPolynomialGroupMapIdDualNumberData ρ} (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) {t : ℕ}
    (X : GroupMapIdProjData T t) :
    ∃ (r₁ n₁ : ℕ) (ρ₁ : Fin n₁ → MvPolynomial (Fin (r₁ + 1)) k) (T₁ : MvPolynomialGroupMapIdDualNumberData ρ₁) (X₁ : GroupMapIdProjData T₁ t)
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.Pt R ≃+ X₁.Pt R), Homogeneous ρ₁ ∧ (∀ j, T₁.CommGroupTopologicalSpaceOpenData j) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.Pt R),
        φ S (X.map f P) = X₁.map f (φ R P)) ∧ X₁.PrimeWittVectorCondition_13 := by
  choose m g a hga hlift using CorollariesLogCotangentCondition_27.spaceNeZero hT X
  obtain ⟨F, hF⟩ := aevalIdentity_250 hρ g a hga (CorollariesLogCotangentCondition_27.coverEqZeroOrPos (T := T) a g hga)
  refine ⟨F.r₁, F.cardInProof_74, F.valueEqZero_46, F.group hρ T hT, CorollariesLogCotangentCondition_27.groupInProof F hρ hT X,
    fun R _ _ => AddEquiv.refl _, F.homogeneousInProof hρ, fun _ => trivial, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  refine CorollariesLogCotangentCondition_27.groupInProof_2 F hρ hT X fun d R _ _ P x hx hu => ?_
  obtain ⟨i, hi⟩ := hF d
  obtain ⟨h, hh⟩ := hi R x (T.relativeInequalityAtIff hx).1
  exact hlift _ i R P x hx (isUnit_of_mul_isUnit_left (hh ▸ hu))

end Corollaries.LogCotangent
