import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.submoduleMatrix_10

variable {N : ℕ}

theorem inrBoundIffIsSaturated {A : Type} [CommRing A] {I : Ideal (AddSubmonoidSubmoduleCarrier N A)} {f : AddSubmonoidSubmoduleCarrier N A} : f ∈ inrBound I ↔ IsSaturated I f := Iff.rfl

theorem iLeInrBound {A : Type} [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : I ≤ inrBound I :=
  fun f hf => inrBoundIffIsSaturated.2 fun _ => ⟨0, by simpa using hf⟩

theorem subsetAntisymmWInclusionEq {A : Type} [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : inrBound (inrBound I) = inrBound I := by
  refine le_antisymm (fun f hf => inrBoundIffIsSaturated.2 fun l => ?_) (iLeInrBound _)
  obtain ⟨u, hu⟩ := inrBoundIffIsSaturated.1 hf l
  obtain ⟨v, hvImpl⟩ := inrBoundIffIsSaturated.1 hu l
  exact ⟨v + u, by rw [pow_add, mul_assoc]; exact hvImpl⟩

theorem inrBoundInclusion {A : Type} [CommRing A] {I I' : Ideal (AddSubmonoidSubmoduleCarrier N A)} (h : I ≤ I') : inrBound I ≤ inrBound I' :=
  fun _ hf => inrBoundIffIsSaturated.2 fun l => (inrBoundIffIsSaturated.1 hf l).imp fun _ hu => h hu

theorem inrBoundBound_7 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) :
    (inrBound I).map (map ψ) ≤ inrBound (I.map (map ψ)) :=
  Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (inrBoundIffIsSaturated.2 fun l =>
    (inrBoundIffIsSaturated.1 hf l).imp fun u hu => by simpa using Ideal.mem_map_of_mem (map ψ) hu)

theorem inrBoundIdentity_5 {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (M : Ideal (AddSubmonoidSubmoduleCarrier N B)) :
    inrBound ((inrBound M).map (map φ)) = inrBound (M.map (map φ)) :=
  le_antisymm ((inrBoundInclusion (inrBoundBound_7 φ M)).trans (subsetAntisymmWInclusionEq _).le) (inrBoundInclusion (Ideal.map_mono (iLeInrBound M)))

def ddImpl {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : AddSubmonoidSubmoduleCarrier N R) : k :=
  ∑ i, eval₂ φ x (pderiv i f) * w i

theorem mulEqEval_4 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : AddSubmonoidSubmoduleCarrier N R) :
    ddImpl φ x w (g * f) = eval₂ φ x g * ddImpl φ x w f + eval₂ φ x f * ddImpl φ x w g := by
  unfold ddImpl
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul]
  ring

theorem addIdentity_1154 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : AddSubmonoidSubmoduleCarrier N R) :
    ddImpl φ x w (g + f) = ddImpl φ x w g + ddImpl φ x w f := by
  unfold ddImpl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, eval₂_add]
  ring

theorem pderivMapEvalEq {R S k : Type} [CommRing R] [CommRing S] [Field k] (ψ : R →+* S) (φ : S →+* k) (x w : Fin N → k)
    (f : AddSubmonoidSubmoduleCarrier N R) : ddImpl φ x w (map ψ f) = ddImpl (φ.comp ψ) x w f := by
  simp only [ddImpl, pderiv_map, eval₂_map]

def idealInProof_2 {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) : Ideal (AddSubmonoidSubmoduleCarrier N R) where
  carrier := {f | eval₂ φ x f = 0 ∧ ddImpl φ x w f = 0}
  add_mem' := fun {f g} hf hg => ⟨by rw [eval₂_add, hf.1, hg.1, add_zero], by rw [addIdentity_1154, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp [ddImpl]⟩
  smul_mem' := fun c f hf => ⟨by rw [smul_eq_mul, eval₂_mul, hf.1, mul_zero],
    by rw [smul_eq_mul, mulEqEval_4, hf.1, hf.2]; simp⟩

theorem idealIffEval {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : AddSubmonoidSubmoduleCarrier N R) :
    f ∈ idealInProof_2 φ x w ↔ eval₂ φ x f = 0 ∧ ddImpl φ x w f = 0 := Iff.rfl

theorem tangentIff_3 {R k : Type} [CommRing R] [Field k] (I : Ideal (AddSubmonoidSubmoduleCarrier N R)) (φ : R →+* k) (x w : Fin N → k) :
    w ∈ tangent I φ x ↔ ∀ f ∈ I, ddImpl φ x w f = 0 := Iff.rfl

theorem subringIff_26 {A : Type} [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    subringInProof_3 (inrBound I) φ x ↔ subringInProof_3 I φ x := by
  refine ⟨fun h => ⟨h.1, fun f hf => h.2 f (iLeInrBound I hf)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := inrBoundIffIsSaturated.1 hf l
  have := h.2 _ hu
  rw [eval₂_mul, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem tangentIdentity {A : Type} [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    (h : subringInProof_3 I φ x) : tangent (inrBound I) φ x = tangent I φ x := by
  have hs := (subringIff_26 I φ x).2 h
  ext w
  rw [tangentIff_3, tangentIff_3]
  refine ⟨fun hw f hf => hw f (iLeInrBound I hf), fun hw f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := inrBoundIffIsSaturated.1 hf l
  have := hw _ hu
  rw [mulEqEval_4, hs.2 f hf, zero_mul, add_zero, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem subringIff_5 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) : subringInProof_3 (I.map (map ψ)) φ x ↔ subringInProof_3 I (φ.comp ψ) x := by
  refine ⟨fun h => ⟨h.1, fun f hf => ?_⟩, fun h => ⟨h.1, fun g hg => ?_⟩⟩
  · rw [← eval₂_map]
    exact h.2 _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ RingHom.ker (eval₂Hom φ x) := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
      exact h.2 f hf
    simpa [RingHom.mem_ker] using this hg

theorem evalEqTangent {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) (h : subringInProof_3 I (φ.comp ψ) x) :
    tangent (I.map (map ψ)) φ x = tangent I (φ.comp ψ) x := by
  ext w
  rw [tangentIff_3, tangentIff_3]
  refine ⟨fun hw f hf => ?_, fun hw g hg => ?_⟩
  · rw [← pderivMapEvalEq]
    exact hw _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ idealInProof_2 φ x w := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, idealIffEval, eval₂_map, pderivMapEvalEq]
      exact ⟨h.2 f hf, hw f hf⟩
    exact ((idealIffEval φ x w g).1 (this hg)).2

theorem hISubringMap {A : Type} [CommRing A] {n a b e : ℕ} {I I' : Ideal (AddSubmonoidSubmoduleCarrier N A)} (γ : singleIdentityLeD N n a A)
    (hon : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), subringInProof_3 I φ x ↔ subringInProof_3 I' φ x)
    (htan : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), subringInProof_3 I' φ x → tangent I φ x = tangent I' φ x) :
    IsHomogeneousEvalCondition n a b e I γ → IsHomogeneousEvalCondition n a b e I' γ := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun k _ φ x hx hI' => ?_⟩
  have existsBoundOfContinuousOn : subringInProof_3 I' φ x := ⟨hx, hI'⟩
  obtain ⟨w, c, hw, hspanImpl, hc, hvalImpl⟩ := h2 k φ x hx ((hon k φ x).2 existsBoundOfContinuousOn).2
  exact ⟨w, c, hw, hspanImpl.trans (htan k φ x existsBoundOfContinuousOn), hc, hvalImpl⟩

theorem inrBoundIff_3 {A : Type} [CommRing A] {n a b e : ℕ} (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (γ : singleIdentityLeD N n a A) :
    IsHomogeneousEvalCondition n a b e (inrBound I) γ ↔ IsHomogeneousEvalCondition n a b e I γ :=
  ⟨hISubringMap γ (fun _ _ φ x => subringIff_26 I φ x) (fun _ _ φ x h => tangentIdentity I φ x h),
    hISubringMap γ (fun _ _ φ x => (subringIff_26 I φ x).symm) (fun _ _ φ x h => (tangentIdentity I φ x ((subringIff_26 I φ x).1 h)).symm)⟩

theorem subringSubringIffGt {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {n a b e : ℕ} (I : Ideal (AddSubmonoidSubmoduleCarrier N A))
    (γ : singleIdentityLeD N n a A) (h : IsHomogeneousEvalCondition n a b e I γ) :
    IsHomogeneousEvalCondition n a b e (I.map (map ψ)) fun l S => map ψ (γ l S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l S => (h1 l S).map ψ, fun k _ φ x hx hI => ?_⟩
  have hon : subringInProof_3 I (φ.comp ψ) x := (subringIff_5 ψ I φ x).1 ⟨hx, hI⟩
  obtain ⟨w, c, hw, hspanImpl, hc, hvalImpl⟩ := h2 k (φ.comp ψ) x hx hon.2
  refine ⟨w, c, hw, hspanImpl.trans (evalEqTangent ψ I φ x hon).symm, hc, fun l S => ?_⟩
  rw [eval₂_map]
  exact hvalImpl l S

theorem subringIff_27 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (h : IndexMatrixCondition I) :
    IndexMatrixCondition (I.map (map ψ)) := fun k _ _ φ l hl =>
  h k (φ.comp ψ) l fun x hx => hl x ((subringIff_5 ψ I φ x).2 hx)

theorem inrBound_6 {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) {n d a b : ℕ}
    (h : IdealMvPolynomialCutMoveData n d a b I) : IdealMvPolynomialCutMoveData n d a b (inrBound (I.map (map ψ))) := by
  obtain ⟨hCutEqMin, hint, ⟨e, γ, hcan⟩⟩ := h
  refine ⟨fun f => ?_, fun k _ φ => ?_, ⟨e, _, (inrBoundIff_3 (I.map (map ψ)) _).2 (subringSubringIffGt ψ I γ hcan)⟩⟩
  · have h1 : inrBound (Ideal.span {g | g ∈ inrBound (I.map (map ψ)) ∧ g.IsHomogeneous d}) ≤ inrBound (I.map (map ψ)) :=
      (inrBoundInclusion (Ideal.span_le.2 fun g hg => hg.1)).trans (subsetAntisymmWInclusionEq _).le
    have h0 : I ≤ inrBound (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := fun f hf => inrBoundIffIsSaturated.2 ((hCutEqMin f).1 hf)
    have h2 : I.map (map ψ) ≤ inrBound (Ideal.span {g | g ∈ inrBound (I.map (map ψ)) ∧ g.IsHomogeneous d}) := by
      refine (Ideal.map_mono h0).trans ((inrBoundBound_7 ψ _).trans (inrBoundInclusion ?_))
      rw [Ideal.map_span]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.subset_span ⟨iLeInrBound _ (Ideal.mem_map_of_mem _ hg.1), hg.2.map ψ⟩
    have h3 := (inrBoundInclusion h2).trans (subsetAntisymmWInclusionEq _).le
    exact ⟨fun hf => inrBoundIffIsSaturated.1 (h3 hf), fun hf => h1 (inrBoundIffIsSaturated.2 hf)⟩
  · obtain ⟨P, hP, hiff, hlinImpl⟩ := hint k (φ.comp ψ)
    refine ⟨P, hP, fun f => (hiff f).trans ?_, hlinImpl⟩
    have hc : (map φ).comp (map ψ) = (map (φ.comp ψ) : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N k) :=
      RingHom.ext fun p => by simp [MvPolynomial.map_map]
    rw [← inrBoundIffIsSaturated, ← inrBoundIffIsSaturated, inrBoundIdentity_5, Ideal.map_map, hc]

theorem null {A : Type} [CommRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (f : AddSubmonoidSubmoduleCarrier N A)
    (hf : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), subringInProof_3 I φ x → eval₂ φ x f = 0) (l : Fin N) :
    ∃ e : ℕ, (X l * f) ^ e ∈ I := by
  have hr : X l * f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal (AddSubmonoidSubmoduleCarrier N A)) ⟨hIP, hP⟩
    haveI : P.IsPrime := hP
    let ρ : AddSubmonoidSubmoduleCarrier N A →+* FractionRing (AddSubmonoidSubmoduleCarrier N A ⧸ P) :=
      (algebraMap (AddSubmonoidSubmoduleCarrier N A ⧸ P) (FractionRing (AddSubmonoidSubmoduleCarrier N A ⧸ P))).comp (Ideal.Quotient.mk P)
    have hρ : ∀ g, ρ g = 0 ↔ g ∈ P := fun g => by
      constructor
      · intro h
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact IsFractionRing.injective (AddSubmonoidSubmoduleCarrier N A ⧸ P) (FractionRing (AddSubmonoidSubmoduleCarrier N A ⧸ P)) (h.trans (map_zero _).symm)
      · intro h
        simp [ρ, Ideal.Quotient.eq_zero_iff_mem.2 h]
    have logHeightLeFinrank : ∀ g, eval₂ (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) g = ρ g := fun g => by
      conv_rhs => rw [← eval₂_eta g]
      rw [eval₂_comp_left]
    by_cases hx : (⇑ρ ∘ X : Fin N → FractionRing (AddSubmonoidSubmoduleCarrier N A ⧸ P)) = 0
    · have h0 : ρ (X l) = 0 := congrFun hx l
      exact P.mul_mem_right f ((hρ _).1 h0)
    · have hon : subringInProof_3 I (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) := ⟨hx, fun g hg => by rw [logHeightLeFinrank]; exact (hρ g).2 (hIP hg)⟩
      have h1 := hf _ (ρ.comp MvPolynomial.C) _ hon
      rw [logHeightLeFinrank] at h1
      exact P.mul_mem_left _ ((hρ f).1 h1)
  exact hr

end ProjectiveVarieties.submoduleMatrix_10

theorem ProjectiveVarieties.projectiveVarieties_38 : ProjectiveVarieties.IdealInrBoundCondition := by
  intro N A _ I
  exact ⟨ProjectiveVarieties.submoduleMatrix_10.iLeInrBound I, ProjectiveVarieties.submoduleMatrix_10.subsetAntisymmWInclusionEq I, fun _ h => ProjectiveVarieties.submoduleMatrix_10.inrBoundInclusion h,
    fun _ _ φ x => ⟨ProjectiveVarieties.submoduleMatrix_10.subringIff_26 I φ x, ProjectiveVarieties.submoduleMatrix_10.tangentIdentity I φ x⟩, fun f hf l => ProjectiveVarieties.submoduleMatrix_10.null I f hf l,
    fun _ _ _ _ γ => ProjectiveVarieties.submoduleMatrix_10.inrBoundIff_3 I γ,
    fun _ _ ψ => ⟨ProjectiveVarieties.submoduleMatrix_10.inrBoundBound_7 ψ I, fun _ _ φ x => ⟨ProjectiveVarieties.submoduleMatrix_10.subringIff_5 ψ I φ x, ProjectiveVarieties.submoduleMatrix_10.evalEqTangent ψ I φ x⟩,
      fun _ _ _ _ γ h => ProjectiveVarieties.submoduleMatrix_10.subringSubringIffGt ψ I γ h, ProjectiveVarieties.submoduleMatrix_10.subringIff_27 ψ I, fun _ _ _ _ h => ProjectiveVarieties.submoduleMatrix_10.inrBound_6 ψ I h⟩⟩
