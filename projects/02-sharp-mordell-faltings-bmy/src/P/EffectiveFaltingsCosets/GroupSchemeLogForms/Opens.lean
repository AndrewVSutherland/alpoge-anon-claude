import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CoordBlowupChartRing
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Const

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent Limits

noncomputable section

namespace GroundMvPolynomialCondition

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : GrpOverSpecDomainData K}
  {T : MvPolynomialGroupMapIdDualNumberData ρ}

section Ideal

variable {R S A L : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L]

def idealMvPolynomial_12 (P : T.Pt R) (j : Fin (r + 1)) : Ideal R := (T.isOpen P j).choose

theorem relativeInequalityAtIffTop_2 (P : T.Pt R) (j : Fin (r + 1)) (f : R →ₐ[K] S) :
    (∃ y, T.RelativeInequalityAt (T.map f P) j y) ↔ (idealMvPolynomial_12 P j).map f = ⊤ :=
  (T.isOpen P j).choose_spec S f

theorem relativeInequalityAtIff_4 (P : T.Pt R) (j : Fin (r + 1)) : (∃ y, T.RelativeInequalityAt P j y) ↔ idealMvPolynomial_12 P j = ⊤ := by
  have h := relativeInequalityAtIffTop_2 P j (AlgHom.id K R)
  have e : (idealMvPolynomial_12 P j).map (AlgHom.id K R) = idealMvPolynomial_12 P j :=
    le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => hx) fun x hx => Ideal.mem_map_of_mem _ hx
  rwa [T.map_id, e] at h

theorem topIffRingHom (φ : R →ₐ[K] L) (I : Ideal R) : I.map φ = ⊤ ↔ ¬ I ≤ RingHom.ker φ := by
  rw [← Ideal.map_eq_bot_iff_le_ker]
  rcases (I.map φ).eq_bot_or_top with h | h <;> simp [h]

theorem countEqLinearMap (w : Ideal A) [w.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : A →ₐ[K] L), RingHom.ker φ = w := by
  letI : Algebra K w.ResidueField := ((algebraMap A w.ResidueField).comp (algebraMap K A)).toAlgebra
  exact ⟨w.ResidueField, inferInstance, inferInstance,
    { algebraMap A w.ResidueField with commutes' := fun _ => rfl }, Ideal.ker_algebraMap_residueField w⟩

theorem comapIff_4 {P : T.Pt R} {Q : T.Pt S} (g : R →ₐ[K] A) (h : S →ₐ[K] A)
    (e : T.map g P = T.map h Q) (j : Fin (r + 1)) (w : Ideal A) [w.IsPrime] :
    ¬ idealMvPolynomial_12 P j ≤ w.comap g ↔ ¬ idealMvPolynomial_12 Q j ≤ w.comap h := by
  obtain ⟨L, _, _, φ, hφ⟩ := countEqLinearMap (K := K) w
  have k : ∀ {B : Type} [CommRing B] [Algebra K B] (f : B →ₐ[K] A), RingHom.ker (φ.comp f) = w.comap f := by
    intro B _ _ f
    ext x
    simp [RingHom.mem_ker, ← hφ]
  rw [← k, ← k, ← topIffRingHom, ← topIffRingHom, ← relativeInequalityAtIffTop_2, ← relativeInequalityAtIffTop_2,
    ← T.map_map, ← T.map_map, e]

end Ideal

theorem fromSpecEqZ {Z : Scheme} (z : Z) :
    ∃ (V : Z.Opens) (hV : IsAffineOpen V) (w : Spec Γ(Z, V)), hV.fromSpec w = z := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Z.isBasis_affineOpens)
    (show z ∈ (⊤ : Z.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  have : z ∈ Set.range hV'.fromSpec := by
    rw [hV'.range_fromSpec]
    exact hz
  obtain ⟨w, hw⟩ := this
  exact ⟨V, hV', w, hw⟩

theorem specIdentity_48 {k : Type} [CommRing k] {A : CommRingCat} {R S : Type} [CommRing R] [CommRing S]
    (a : Spec A ⟶ Spec (.of R)) (b : Spec A ⟶ Spec (.of S)) (f : k →+* R) (f' : k →+* S)
    (h : a ≫ specMap f = b ≫ specMap f') : (Spec.preimage a).hom.comp f = (Spec.preimage b).hom.comp f' := by
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X))

theorem asIdealIdentity_10 (hψ : NumberFieldIdealCondition_2 T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] (P : T.Pt R) (Q : T.Pt S) {Z : Scheme} (f₁ : Z ⟶ Spec (.of R)) (f₂ : Z ⟶ Spec (.of S))
    (hf : f₁ ≫ (ψ R P).toMul.left = f₂ ≫ (ψ S Q).toMul.left) (z : Z) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = (f₁ z).asIdeal ∧ w.asIdeal.comap h = (f₂ z).asIdeal := by
  obtain ⟨V, hV, w, hw⟩ := fromSpecEqZ z
  letI : Algebra K Γ(Z, V) := ((Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R)).toAlgebra
  have hab : (hV.fromSpec ≫ f₁) ≫ (ψ R P).toMul.left = (hV.fromSpec ≫ f₂) ≫ (ψ S Q).toMul.left := by
    rw [Category.assoc, Category.assoc, hf]
  have hc : (Spec.preimage (hV.fromSpec ≫ f₂)).hom.comp (algebraMap K S) =
      (Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R) := by
    refine (specIdentity_48 _ _ _ _ ?_).symm
    have e₁ := Over.w (ψ R P).toMul
    have e₂ := Over.w (ψ S Q).toMul
    simp only [Over.mk_hom] at e₁ e₂
    rw [← e₁, ← e₂, ← Category.assoc, hab, Category.assoc]
  let g : R →ₐ[K] Γ(Z, V) := { (Spec.preimage (hV.fromSpec ≫ f₁)).hom with commutes' := fun _ => rfl }
  let h : S →ₐ[K] Γ(Z, V) :=
    { (Spec.preimage (hV.fromSpec ≫ f₂)).hom with commutes' := fun x => congrArg (· x) hc }
  have ga : specMap (g : R →+* Γ(Z, V)) = hV.fromSpec ≫ f₁ := Spec.map_preimage _
  have hb : specMap (h : S →+* Γ(Z, V)) = hV.fromSpec ≫ f₂ := Spec.map_preimage _
  refine ⟨Γ(Z, V), inferInstance, inferInstance, g, h, w, pEqQ_12 (ψ := ψ) ?_, ?_, ?_⟩
  · rw [hψ, hψ, ga, hb, hab]
  · have e : (hV.fromSpec ≫ f₁) w = f₁ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← ga] at e
    exact congrArg PrimeSpectrum.asIdeal e
  · have e : (hV.fromSpec ≫ f₂) w = f₂ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← hb] at e
    exact congrArg PrimeSpectrum.asIdeal e

theorem polynomialNeNum (hψ : NumberFieldIdealCondition_2 T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (P : T.Pt R) (Q : T.Pt S) (p : Spec (.of R)) (q : Spec (.of S))
    (hpq : (ψ R P).toMul.left p = (ψ S Q).toMul.left q) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = p.asIdeal ∧ w.asIdeal.comap h = q.asIdeal := by
  obtain ⟨z, hz1Impl, hz2⟩ := Scheme.Pullback.exists_preimage_pullback p q hpq
  have := asIdealIdentity_10 ψ hψ P Q _ _ pullback.condition z
  rwa [hz1Impl, hz2] at this

def specToMul (j : Fin (r + 1)) : Set G.X.left :=
  {x | ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (P : T.Pt R) (p : Spec (.of R)),
    (ψ R P).toMul.left p = x ∧ ¬ idealMvPolynomial_12 P j ≤ p.asIdeal}

variable {ψ}

theorem toMulIffAsIdeal (hψ : NumberFieldIdealCondition_2 T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.Pt R) (j : Fin (r + 1))
    (p : Spec (.of R)) : (ψ R P).toMul.left p ∈ specToMul ψ j ↔ ¬ idealMvPolynomial_12 P j ≤ p.asIdeal := by
  refine ⟨fun ⟨S, _, _, Q, q, hq, hQ⟩ => ?_, fun h => ⟨R, _, _, P, p, rfl, h⟩⟩
  obtain ⟨A, _, _, g, h, w, e, hg, hh⟩ := polynomialNeNum ψ hψ Q P q p hq
  rw [← hg] at hQ
  rw [← hh]
  exact (comapIff_4 g h e j w.asIdeal).1 hQ

def algHomLiftEquiv {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap (algebraMap K R)) : T.Pt R :=
  (ψ R).symm (.ofMul (Over.homMk P hP))

theorem toMulInProof {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap (algebraMap K R)) : (ψ R (algHomLiftEquiv (ψ := ψ) P hP)).toMul.left = P := by
  simp [algHomLiftEquiv]

abbrev specPreimage {A : CommRingCat} (P : Spec A ⟶ G.X.left) : Algebra K A :=
  (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra

theorem letIInProof_21 {A : CommRingCat} (P : Spec A ⟶ G.X.left) :
    letI := specPreimage P
    P ≫ G.X.hom = specMap (algebraMap K A) :=
  (Spec.map_preimage _).symm

theorem isOpenInProof_21 (hψ : NumberFieldIdealCondition_2 T ψ) (j : Fin (r + 1)) : IsOpen (specToMul (G := G) ψ j) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV, w, rfl⟩ := fromSpecEqZ x
  letI := specPreimage hV.fromSpec
  set P : T.Pt Γ(G.X.left, V) := algHomLiftEquiv hV.fromSpec (letIInProof_21 hV.fromSpec)
  have hP : (ψ _ P).toMul.left = hV.fromSpec := toMulInProof _ _
  refine ⟨hV.fromSpec '' (PrimeSpectrum.zeroLocus (idealMvPolynomial_12 P j : Set Γ(G.X.left, V)))ᶜ, ?_,
    hV.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [← hP]
    exact (toMulIffAsIdeal hψ P j q).2 hq
  · refine ⟨w, ?_, rfl⟩
    rw [← hP] at hx
    exact (toMulIffAsIdeal hψ P j w).1 hx

def opensInProof_4 (hψ : NumberFieldIdealCondition_2 T ψ) (j : Fin (r + 1)) : G.X.left.Opens := ⟨specToMul ψ j, isOpenInProof_21 hψ j⟩

theorem toMulIffRelativeInequalityAt (hψ : NumberFieldIdealCondition_2 T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.Pt R)
    (j : Fin (r + 1)) : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ opensInProof_4 hψ j ↔ ∃ y, T.RelativeInequalityAt P j y := by
  rw [relativeInequalityAtIff_4]
  constructor
  · intro h
    by_contra hNeInProof
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    exact (toMulIffAsIdeal hψ P j ⟨M, hM.isPrime⟩).1 (h (show (⟨M, hM.isPrime⟩ : Spec (.of R)) ∈ ⊤ from trivial)) hle
  · intro h p _
    exact (toMulIffAsIdeal hψ P j p).2 fun hle => p.2.ne_top (top_le_iff.1 (h ▸ hle))

end GroundMvPolynomialCondition

end

end AbelianSetting.GrpOverSpecDomainData
