import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformSubscheme
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateSubscheme
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.JacobianChartChange
import R.ResolutionOfSingularities.EtaleCoordinates.SmoothHypersurfaceLocalCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.LiftDerivationOfKerEqSpan
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsChartNormalization
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsAddHypersurface
import R.ResolutionOfSingularities.EtaleCoordinates.SmoothCenterChart
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.EtaleCoordinates.DerivativeIdealSheafSmoothPullback
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

section uLiftInProof_6

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

private theorem appLE_preimage_naturality {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

end uLiftInProof_6

section uLiftInProof_7

variable {X : Scheme.{u}}

theorem presheafIffPrimeIdealOf {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ U) {x : X} (hx : x ∈ V) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE hVU).op).hom f ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      f ∈ (hU.primeIdealOf ⟨x, hVU hx⟩).asIdeal := by
  have hbo : X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) = V ⊓ X.basicOpen f := by
    simp
  constructor
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen f := mem_basicOpen_of_notMem_primeIdealOf hU (hVU hx) f hf
    refine notMem_basicOpen_of_mem_primeIdealOf hV hx _ hmem ?_
    rw [hbo]
    exact ⟨hx, hxb⟩
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) :=
      mem_basicOpen_of_notMem_primeIdealOf hV hx _ hf
    rw [hbo] at hxb
    exact notMem_basicOpen_of_mem_primeIdealOf hU (hVU hx) f hmem hxb.2

end uLiftInProof_7

section uLiftInProof_3

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_derivation_mul_sub_mem_of_eq_one_or_mem {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have hmat : (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b)))
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b)))
        * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rcases h b with hvImpl | hxb
    · simp [Matrix.mul_diagonal, hvImpl]
    · have hx0 : (Ideal.Quotient.mk m) (x b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxb
      simp [Matrix.mul_diagonal, Derivation.leibniz, hx0, mul_comm]
  have h1 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (v b * x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b))).det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b))).det := by
    rw [RingHom.map_det]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_prod, h1, h2, hmat,
    Matrix.det_mul, Matrix.det_diagonal, sub_self]

theorem det_derivation_notMem_comap_of_eq_one_or_mem {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (q : R →+* S) (δ : ι → Derivation k R R)
    (δ' : ι → Derivation k S S)
    (hcompat : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S)
    (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m)
    (hdetImpl : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hcon
  rw [Ideal.mem_comap] at hcon
  have hmat : q.mapMatrix (Matrix.of fun a b : ι => δ a (f b))
      = Matrix.of fun a b : ι => δ' a ((v b : S) * x b) := by
    ext a b
    show q (δ a (f b)) = δ' a ((v b : S) * x b)
    rw [hcompat, hf]
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, hmat]
  rw [hq] at hcon
  have hv1 : ∀ b : ι, ((v b : S)) = 1 ∨ x b ∈ m := by
    intro b
    rcases h b with hb | hb
    · exact Or.inl (by rw [hb, Units.val_one])
    · exact Or.inr hb
  have h3 := det_derivation_mul_sub_mem_of_eq_one_or_mem (k := k) δ' (fun b : ι => ((v b : S))) x m hv1
  have h4 : (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, ((v b : S)) ∈ m := by
    have h5 := Ideal.sub_mem m hcon h3
    simpa using h5
  have hp : IsUnit (∏ b : ι, ((v b : S))) :=
    Finset.prod_induction (fun b : ι => ((v b : S))) IsUnit (fun r s hr hs => hr.mul hs)
      isUnit_one fun b _ => (v b).isUnit
  exact hm (Ideal.eq_top_of_isUnit_mem m h4 (hdetImpl.mul hp))

end uLiftInProof_3

section uLiftInProof_4

theorem basisKaehler_det_eq_jacobian_det (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra k S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (w : ι → S) :
    (EtaleCoordinates_3.basisKaehlerImpl k ι S).det
        (fun i : ι => KaehlerDifferential.D k S (w i)) =
      (Matrix.of fun i j : ι => EtaleCoordinates_3.partialDeriv k ι S i (w j)).det := by
  have hM : (EtaleCoordinates_3.basisKaehlerImpl k ι S).toMatrix
        (fun i : ι => KaehlerDifferential.D k S (w i))
      = Matrix.of fun i j : ι => EtaleCoordinates_3.partialDeriv k ι S i (w j) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [EtaleCoordinates_3.partialDeriv_apply]
  rw [Module.Basis.det_apply, hM]

end uLiftInProof_4

section MaxCandidateOrderCondition

private theorem primeIdealOf_eq_comap_primeIdealOf {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen (f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ f ⁻¹ᵁ U) :
    (hU.primeIdealOf ⟨f.base y, hy⟩).asIdeal
      = Ideal.comap (Scheme.Hom.app f U).hom (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hbo : ∀ s : Γ(Q, U),
      f ⁻¹ᵁ Q.basicOpen s = Y.basicOpen ((Scheme.Hom.app f U).hom s) := by
    intro s
    simp
  ext s
  simp only [Ideal.mem_comap]
  constructor
  · intro hs
    by_contra hcon
    have hyb : y ∈ Y.basicOpen ((Scheme.Hom.app f U).hom s) :=
      mem_basicOpen_of_notMem_primeIdealOf hW hy _ hcon
    rw [← hbo s] at hyb
    exact notMem_basicOpen_of_mem_primeIdealOf hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      mem_basicOpen_of_notMem_primeIdealOf hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact notMem_basicOpen_of_mem_primeIdealOf hW hy _ hs hyb

private theorem subschemeEqX_2 {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx

private theorem subschemeLeBasicOpen {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have hWaff : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := isAffineOpenSubscheme H hU
  obtain ⟨g, hgleImpl, hyg⟩ :=
    hWaff.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans hgleImpl inf_le_left

private theorem span_image_eq_of_isUnit_mul {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
    (a b : ι → R) (h : ∀ i ∈ s, ∃ u : R, IsUnit u ∧ a i = u * b i) :
    Ideal.span (a '' s) = Ideal.span (b '' s) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, -, hu⟩ := h i hi
    rw [hu]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, hunit, hu⟩ := h i hi
    obtain ⟨u', hu'⟩ := hunit.exists_left_inv
    have hb : b i = u' * a i := by
      rw [hu, ← mul_assoc, hu', one_mul]
    rw [hb]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

private theorem exists_equiv_subtype_ne_compatible {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (lenInProof_13 : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (hinja : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (hMulLeAdd : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (hfwdImpl : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ jjImpl : {jjImpl : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((jjImpl : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((jjImpl : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨jjImpl, i₀, hi₀, linkInProof_2⟩
    obtain ⟨b, hb⟩ := hfwdImpl i₀ hi₀ _ linkInProof_2
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := lenInProof_13 i₀ i hi₀ hi _ linkInProof_2 hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ hgjImpl
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [hgjImpl]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := hinja i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {jjImpl : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((jjImpl : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ jjImpl, g jjImpl = b}, ∀ jjImpl, ((e1 jjImpl : {b : Fin m // ∃ jjImpl, g jjImpl = b}) : Fin m)
        = g jjImpl := by
    refine ⟨Equiv.ofBijective (fun jjImpl => ⟨g jjImpl, ⟨jjImpl, rfl⟩⟩) ⟨?_, ?_⟩, fun jjImpl => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, jjImpl, rfl⟩
      exact ⟨jjImpl, rfl⟩
  obtain ⟨e1, he1val⟩ := he1
  have hcardTImpl : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {jjImpl : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((jjImpl : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {jjImpl : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((jjImpl : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ jjImpl, g jjImpl = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ jjImpl, g jjImpl = b} :=
    Fintype.card_subtype_compl _
  have hcard1 := Fintype.card_congr e1
  have hcardm : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {jjImpl : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((jjImpl : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ jjImpl, g jjImpl = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (jjImpl : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((jjImpl : Fin n))), σ jjImpl = g ⟨jjImpl, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun jjImpl : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((jjImpl : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ jjImpl, g jjImpl = b))), ?_⟩
    intro jjImpl hQ
    have hsymm : (Equiv.sumCompl (fun jjImpl : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((jjImpl : Fin n)))).symm jjImpl = Sum.inl ⟨jjImpl, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ jjImpl, g jjImpl = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun jjImpl : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((jjImpl : Fin n)))).symm jjImpl)) = g ⟨jjImpl, hQ⟩
    rw [hsymm]
    show ((e1 ⟨jjImpl, hQ⟩ : {b : Fin m // ∃ jjImpl, g jjImpl = b}) : Fin m) = g ⟨jjImpl, hQ⟩
    exact he1val ⟨jjImpl, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have hjne : j ≠ j₀ := by
    intro hcon
    exact hMulLeAdd i hi (by rw [hγ, hcon])
  have hQj : ∃ i', i' < len ∧ γ i' = some (((⟨j, hjne⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, hjne⟩, hQj⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, hjne⟩, hQj⟩ i hi hγ).symm.trans hb)
  have hMapZeroDistinct : σ ⟨j, hjne⟩ = b := by
    rw [hσ ⟨j, hjne⟩ hQj, hgb]
  have hfin : σ.symm b = ⟨j, hjne⟩ := by
    rw [← hMapZeroDistinct, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin

end MaxCandidateOrderCondition

section CharZeroTrdegCondition_2

variable {X : Scheme.{u}} {k : Type u} [Field k]

private theorem subschemeEqChartPartialDeriv {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleChart p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : restrictIdeal H U = c.coordIdeal {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (chartPartialDeriv hU c (complOrderEmb n {j₀} i) r)
      = chartPartialDeriv (isAffineOpenSubscheme H hU)
          (c.restrictToSubscheme hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have hWaff : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := isAffineOpenSubscheme H hU
  let instU : Algebra k Γ(X, U) := sectionsAlgebra k p U
  let instW : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    sectionsAlgebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let instcU : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have instTU : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.isScalarTowerImpl
  have instFEU : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.algebra_formallyEtale hU
  let instcW : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.restrictToSubscheme hU H {j₀} hH).algebra
  have instTW : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.restrictToSubscheme hU H {j₀} hH).isScalarTowerImpl
  have instFEW : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.restrictToSubscheme hU H {j₀} hH).algebra_formallyEtale hWaff
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact sectionsAlgebraMap_appLE_apply k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have hSurjectiveEqBy : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have hkerImpl : RingHom.ker π.toRingHom = Ideal.span ({c.coordImpl j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.coordImpl '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.ideal_eq_span_coord hU H {j₀} hH
    have h3 : (c.coordImpl '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.coordImpl j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have hNeInProof : complOrderEmb n {j₀} i ≠ j₀ := by
    have hnm := complOrderEmb_notMem n {j₀} i
    simpa using hnm
  have hD0 : (EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complOrderEmb n {j₀} i))) (c.coordImpl j₀) = 0 := by
    rw [← c.etaleCoordinates_coord j₀]
    refine EtaleCoordinates_3.partialDeriv_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complOrderEmb n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact hNeInProof (congrArg ULift.down hcon)
  set δ := EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complOrderEmb n {j₀} i)) with hAddIdentity_8
  set δ' := liftDerivationOfKerEqSpan π hSurjectiveEqBy (c.coordImpl j₀) hkerImpl δ hD0 with liftDerivationOfKerEqSpanCoord
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    liftDerivationOfKerEqSpan_apply π hSurjectiveEqBy (c.coordImpl j₀) hkerImpl δ hD0 z
  have hvalImpl : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (EtaleCoordinates_3.coordImpl k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : EtaleCoordinates_3.coordImpl k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.restrictToSubscheme hU H {j₀} hH).coordImpl b.down :=
      (c.restrictToSubscheme hU H {j₀} hH).etaleCoordinates_coord b.down
    have hcd : (c.restrictToSubscheme hU H {j₀} hH).coordImpl b.down
        = π (c.coordImpl (complOrderEmb n {j₀} b.down)) :=
      EtaleChart.restrictToSubscheme_coord c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.coordImpl (complOrderEmb n {j₀} b.down)) = 1 := by
        rw [hb, hAddIdentity_8, ← c.etaleCoordinates_coord (complOrderEmb n {j₀} i)]
        exact EtaleCoordinates_3.partialDeriv_coord_self k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complOrderEmb n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.coordImpl (complOrderEmb n {j₀} b.down)) = 0 := by
        rw [hAddIdentity_8, ← c.etaleCoordinates_coord (complOrderEmb n {j₀} b.down)]
        refine EtaleCoordinates_3.partialDeriv_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complOrderEmb n {j₀} i)) (ULift.up (complOrderEmb n {j₀} b.down)) ?_
        intro hcon
        exact hb ((complOrderEmb n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have hEtaleCoordinatesIdentity_3 : δ' = EtaleCoordinates_3.partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [EtaleCoordinates_3.eq_sum_smul_partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [hvalImpl]
  show π (δ r) = EtaleCoordinates_3.partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← hEtaleCoordinatesIdentity_3]
  exact (hdesc r).symm

end CharZeroTrdegCondition_2

section MvPowerSeriesCondition

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem hasLocalCoordsOnSmoothHypersurface_of_comap (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : InStrictNormalCrossingPosition p (H :: N))
    (hZImpl : HasStrictNormalCrossingsWith (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    HasLocalCoordsOnSmoothHypersurface p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (hLeSubscheme H Z) hx
  have hHsm : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have hHft : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := subschemeEqX_2 H hxH
  obtain ⟨U₀, hBoundaryGet, n₀, c₀, a₀, hULift_2, hULift_5, hULift_6⟩ := hN.2 x
  obtain ⟨U₁, hU₁, hHnoneHsome, hExistsIsAffineOpenMemAndSubset_7⟩ := exists_isAffineOpen_mem_and_subset hBoundaryGet
  have hULift : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → restrictIdeal ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          restrictIdeal ((H :: N)[i]'hi) U₁ = (c₀.restrictImpl hExistsIsAffineOpenMemAndSubset_7).coordIdeal {j}) := by
    intro i hi
    exact ⟨fun hn => restrictIdeal_eq_top_of_le _ hExistsIsAffineOpenMemAndSubset_7 (hULift_5 i hi hn),
      fun j hj => restrictIdeal_eq_restrict_coordIdeal_of_le hExistsIsAffineOpenMemAndSubset_7 c₀ _ {j} (hULift_6 i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, hcoord⟩ :=
    exists_etaleChart_coord_mem_primeIdealOf (H :: N) x U₁ hU₁ hHnoneHsome (c₀.restrictImpl hExistsIsAffineOpenMemAndSubset_7) a₀ hULift
      (fun i i' hi hi' j h1 h2 => hULift_2 i hi i' hi' j h1 h2)
  have h0len : 0 < (H :: N).length := by simp
  have hH0 : restrictIdeal ((H :: N)[0]'h0len) U = restrictIdeal H U := by simp
  obtain ⟨j₀, hMulLeAdd⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (xNotMemSupport H U x hxU ?_)
        rw [← hH0]
        exact (hdesc 0 h0len).1 hc
    | some j => exact ⟨j, rfl⟩
  have hHUImpl : restrictIdeal H U = c.coordIdeal {j₀} := by
    rw [← hH0]
    exact (hdesc 0 h0len).2 j₀ hMulLeAdd
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have hWaff : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := isAffineOpenSubscheme H hU
  have hPx : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (hWaff.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have hptImpl : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← hptImpl]
    exact primeIdealOf_eq_comap_primeIdealOf H.subschemeι hU hWaff hyU
  have hyZ : y ∈ Z.support := by
    refine mem_support_of_ideal_le_primeIdealOf Z hWaff hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have hbker : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [subschemeEqIdeal H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := ideal_le_primeIdealOf (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx hbker
    rw [hPx, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', hinjImpl, hnone', hsome', hZV⟩ := hZImpl y hyZ
  obtain ⟨V₁, hV₁, hExistsIsAffineOpenMemAndSubset_8, hExistsIsAffineOpenMemAndSubset_6⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', hIsAffineEqHU, hyU', hHyU, hMatrixIdentity_26⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := subschemeLeBasicOpen H hU V₁ hyU hExistsIsAffineOpenMemAndSubset_8
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have hxUImpl : x ∈ U' := by
    rw [← hyx]
    exact hyU'
  have hAlgebraicGeometryEqIsAffineSigma : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := isAffineOpenSubscheme H hIsAffineEqHU
  have hHU' : restrictIdeal H U' = (c.restrictImpl hMatrixIdentity_26).coordIdeal {j₀} :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hMatrixIdentity_26 c H {j₀} hHUImpl
  have hZW' : restrictIdeal Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordIdeal S' := by
    have h1 : restrictIdeal Z V₁ = (c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).coordIdeal S' :=
      restrictIdeal_eq_restrict_coordIdeal_of_le hExistsIsAffineOpenMemAndSubset_6 c' Z S' hZV
    exact restrictIdeal_eq_restrict_coordIdeal_of_le hHyU (c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6) Z S' h1
  have hmn : m + 1 = n :=
    etaleChart_numCoords_add_one_of_hypersurface p H hIsAffineEqHU (c.restrictImpl hMatrixIdentity_26) j₀ hHU' hAlgebraicGeometryEqIsAffineSigma
      ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU) y hyU' hyU'
  have hPx' : (hIsAffineEqHU.primeIdealOf ⟨x, hxUImpl⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (hAlgebraicGeometryEqIsAffineSigma.primeIdealOf ⟨y, hyU'⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have hptImpl : (⟨H.subschemeι.base y, hyU'⟩ : ↥U') = ⟨x, hxUImpl⟩ := Subtype.ext hyx
    rw [← hptImpl]
    exact primeIdealOf_eq_comap_primeIdealOf H.subschemeι hIsAffineEqHU hAlgebraicGeometryEqIsAffineSigma hyU'
  have hSurjectiveEqBy : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', hIsAffineEqHU⟩
  have hcomapideal : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', hAlgebraicGeometryEqIsAffineSigma⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', hIsAffineEqHU⟩) := fun D =>
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE D H.subschemeι ⟨U', hIsAffineEqHU⟩
      ⟨H.subschemeι ⁻¹ᵁ U', hAlgebraicGeometryEqIsAffineSigma⟩ le_rfl
  have hNsome : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      restrictIdeal (N[i]'hi) U' = (c.restrictImpl hMatrixIdentity_26).coordIdeal {j} := by
    intro i hi j hij
    refine restrictIdeal_eq_restrict_coordIdeal_of_le hMatrixIdentity_26 c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have hxNImpl : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_primeIdealOf _ hU hxU ?_
    have hidImpl : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.coordImpl '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.ideal_eq_span_coord hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [hidImpl, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have hjj : j' = j := by simpa using hj'
    subst hjj
    exact hcoord (i + 1) (by simpa using hi) j' hij
  have hyND : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_primeIdealOf _ hAlgebraicGeometryEqIsAffineSigma hyU' ?_
    rw [hcomapideal, Ideal.map_le_iff_le_comap, ← hPx']
    exact ideal_le_primeIdealOf _ hIsAffineEqHU hxUImpl (hxNImpl i hi j hij)
  have hAddIdentity_458 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have hiE : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := hnone' i hiE hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'hiE)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have htop' : restrictIdeal ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          restrictIdeal_eq_top_of_le _ (le_trans hHyU hExistsIsAffineOpenMemAndSubset_6) htop
        exact xNotMemSupport _ _ y hyU' htop' (hyND i hi j hij)
  have hinja : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact hinjImpl i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have lenInProof_13 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have hAddDistinct_24 : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) h0len (by simpa using hi) j₀ hMulLeAdd hcon
    omega
  obtain ⟨ρ, hρ⟩ := exists_equiv_subtype_ne_compatible hmn j₀ N.length (fun i => γ (i + 1)) a'
    lenInProof_13 hinja hAddDistinct_24 (fun i hi j hij => hAddIdentity_458 i hi j hij)
  have hmatched : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.restrictImpl hMatrixIdentity_26).coordImpl j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b) ∧
      ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b ∈
        (hAlgebraicGeometryEqIsAffineSigma.primeIdealOf ⟨y, hyU'⟩).asIdeal := by
    intro i hi j b hij hib
    have hiE : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'hiE)
        = (N[i]'hi).comap H.subschemeι := by simp
    have hcoordW : restrictIdeal ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordIdeal {b} := by
      have h1 := hsome' i hiE b hib
      rw [hE] at h1
      have h2 := restrictIdeal_eq_restrict_coordIdeal_of_le hExistsIsAffineOpenMemAndSubset_6 c' _ {b} h1
      exact restrictIdeal_eq_restrict_coordIdeal_of_le hHyU (c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6) _ {b} h2
    have hspanW : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', hAlgebraicGeometryEqIsAffineSigma⟩
        = Ideal.span {((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b} := by
      have h := ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).ideal_eq_span_coord hAlgebraicGeometryEqIsAffineSigma _ {b} hcoordW
      simpa using h
    have hspanU : (N[i]'hi).ideal ⟨U', hIsAffineEqHU⟩
        = Ideal.span {(c.restrictImpl hMatrixIdentity_26).coordImpl j} := by
      have h := (c.restrictImpl hMatrixIdentity_26).ideal_eq_span_coord hIsAffineEqHU _ {j} (hNsome i hi j hij)
      simpa using h
    have hmapeq : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.restrictImpl hMatrixIdentity_26).coordImpl j)}
        = Ideal.span {((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b} := by
      rw [← hspanW, hcomapideal, hspanU, Ideal.map_span, Set.image_singleton]
    refine ⟨exists_unit_mul_coord_of_span_eq (H.subschemeι ≫ p) hAlgebraicGeometryEqIsAffineSigma
      ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU) b _ hmapeq, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← hspanW]
    exact ideal_le_primeIdealOf _ hAlgebraicGeometryEqIsAffineSigma hyU' (hyND i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (wbb : Γ(P, U'))
      (vbb : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom wbb
          = (vbb : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b ∧
      (vbb = 1 ∨ ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b ∈
        (hAlgebraicGeometryEqIsAffineSigma.primeIdealOf ⟨y, hyU'⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        wbb = (c.restrictImpl hMatrixIdentity_26).coordImpl j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, hvImpl⟩, hmem⟩ := hmatched i hi j b hij hib
      refine ⟨(c.restrictImpl hMatrixIdentity_26).coordImpl j, v, hvImpl, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' hib'
      have hii : i' = i := hinja i' i hi' hi b hib' hib
      subst hii
      have hjj : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [hjj]
    · obtain ⟨wbb, hwbb⟩ := hSurjectiveEqBy (((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b)
      refine ⟨wbb, 1, ?_, Or.inl rfl, ?_⟩
      · rw [hwbb]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose wbImpl vb hvb1 hvb2 hvb3 using hlift
  obtain ⟨w, hw0, hLe_83⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.restrictImpl hMatrixIdentity_26).coordImpl j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = wbImpl b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.restrictImpl hMatrixIdentity_26).coordImpl j₀
      else wbImpl (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have hNeInProof : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.restrictImpl hMatrixIdentity_26).coordImpl j₀
        else wbImpl (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = wbImpl b
      rw [dif_neg hNeInProof]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), hNeInProof⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let instkU : Algebra k Γ(P, U') := sectionsAlgebra k p U'
  let instcU : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrictImpl hMatrixIdentity_26).algebra
  have instTU : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrictImpl hMatrixIdentity_26).isScalarTowerImpl
  have instFEU : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.restrictImpl hMatrixIdentity_26).algebra_formallyEtale hIsAffineEqHU
  let instkW : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    sectionsAlgebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let instcW : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).algebra
  have instTW : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).isScalarTowerImpl
  have instFEW : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).algebra_formallyEtale hAlgebraicGeometryEqIsAffineSigma
  let instcA : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrictImpl hMatrixIdentity_26).restrictToSubscheme hIsAffineEqHU H {j₀} hHU').algebra
  have instTA : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrictImpl hMatrixIdentity_26).restrictToSubscheme hIsAffineEqHU H {j₀} hHU').isScalarTowerImpl
  have instFEA : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.restrictImpl hMatrixIdentity_26).restrictToSubscheme hIsAffineEqHU H {j₀} hHU').algebra_formallyEtale hAlgebraicGeometryEqIsAffineSigma
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have hCard_8 : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      complOrderEmb n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact exists_complOrderEmb_eq n {j₀} (by simpa using (ρ b).2)
  choose powMembershipPowMemMem hIsLocalizationIdentity using hCard_8
  have hInjectiveEqBy_26 : Function.Injective powMembershipPowMemMem := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← hIsLocalizationIdentity a, ← hIsLocalizationIdentity b, hab]
    exact ρ.injective (Subtype.ext h)
  have hBijectiveEqBy_4 : Function.Bijective powMembershipPowMemMem := by
    refine (Fintype.bijective_iff_injective_and_card powMembershipPowMemMem).mpr ⟨hInjectiveEqBy_26, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have hcompat : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = EtaleCoordinates_3.partialDeriv k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (powMembershipPowMemMem a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := subschemeEqChartPartialDeriv hIsAffineEqHU (c.restrictImpl hMatrixIdentity_26) H j₀ hHU' (powMembershipPowMemMem a) r
    rw [hIsLocalizationIdentity a] at h
    exact h
  have hdetImpl : IsUnit (Matrix.of fun a b : Fin m =>
      EtaleCoordinates_3.partialDeriv k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (powMembershipPowMemMem a))
        (((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (powMembershipPowMemMem t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective powMembershipPowMemMem hBijectiveEqBy_4).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, hULift_3⟩ := hτ
    have h1 : IsUnit (((EtaleCoordinates_3.basisKaehlerImpl k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(EtaleCoordinates_3.basisKaehlerImpl k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((EtaleCoordinates_3.basisKaehlerImpl k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(EtaleCoordinates_3.basisKaehlerImpl k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            EtaleCoordinates_3.partialDeriv k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (powMembershipPowMemMem a))
              (((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          EtaleCoordinates_3.partialDeriv k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (powMembershipPowMemMem a))
            (((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        EtaleCoordinates_3.basisKaehler_applyImpl, hULift_3,
        ← EtaleCoordinates_3.partialDeriv_apply,
        ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).etaleCoordinates_coord t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, hFsucc⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
      F 0 = ULift.up j₀ ∧ ∀ b : Fin m, F b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨fun t => if h : t = 0 then ULift.up.{u} j₀
      else ULift.up.{u} ((ρ (t.pred h) : Fin n)), ?_, ?_⟩
    · show (if h : (0 : Fin (m + 1)) = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ ((0 : Fin (m + 1)).pred h) : Fin n))) = ULift.up j₀
      exact dif_pos rfl
    · intro b
      show (if h : b.succ = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ (b.succ.pred h) : Fin n))) = ULift.up ((ρ b : Fin n))
      rw [dif_neg (Fin.succ_ne_zero b), Fin.pred_succ]
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨b₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · rw [hF0, hFsucc] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, hFsucc] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [hFsucc, hFsucc] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, hesucc⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact hFsucc b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.restrictImpl hMatrixIdentity_26).etaleCoordinates_coord j₀]
    exact EtaleCoordinates_3.partialDeriv_coord k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (wbImpl b) := by
    ext a b
    show EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (wbImpl b)
    rw [hesucc a, hesucc b, hLe_83 b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (wbImpl b)).det := by
    rw [det_eq_det_submatrix_of_col_eq_single e _ hcol]
    exact congrArg Matrix.det hsub
  have hnotmemImpl := det_derivation_notMem_comap_of_eq_one_or_mem (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => EtaleCoordinates_3.partialDeriv k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (powMembershipPowMemMem a)))
    hcompat wbImpl vb (fun b => ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b) hvb1
    (hAlgebraicGeometryEqIsAffineSigma.primeIdealOf ⟨y, hyU'⟩).asIdeal
    (hAlgebraicGeometryEqIsAffineSigma.primeIdealOf ⟨y, hyU'⟩).isPrime.ne_top hvb2 hdetImpl
  have hdet0 : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (hIsAffineEqHU.primeIdealOf ⟨x, hxUImpl⟩).asIdeal := by
    rw [hM, hPx']
    exact hnotmemImpl
  have hdetImpl_2 : ((EtaleCoordinates_3.basisKaehlerImpl k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (hIsAffineEqHU.primeIdealOf ⟨x, hxUImpl⟩).asIdeal := by
    rw [basisKaehler_det_eq_jacobian_det k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact hdet0
  obtain ⟨V', hAlgebraicGeometryIdentity, hHxV, hxVImpl, c₃, hc₃⟩ :=
    exists_etaleChart_restrict_coord_eq_of_jacobianDet_notMem hIsAffineEqHU
      (c.restrictImpl hMatrixIdentity_26) hxUImpl w hdetImpl_2
  have hLeTransIdentity_59 : V' ≤ U := le_trans hHxV hMatrixIdentity_26
  have hpreV' : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => hHxV ha
  refine ⟨V', hAlgebraicGeometryIdentity, hxVImpl, n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hAlgebraicGeometryIdentity c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', hIsAffineEqHU⟩ = Ideal.span {(c.restrictImpl hMatrixIdentity_26).coordImpl j₀} := by
      have h := (c.restrictImpl hMatrixIdentity_26).ideal_eq_span_coord hIsAffineEqHU H {j₀} hHU'
      simpa using h
    have h2 := ideal_eq_span_image_map_of_le H hIsAffineEqHU hAlgebraicGeometryIdentity hHxV _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : restrictIdeal (N[i]'hi) U = ⊤ := by simpa using h
    exact restrictIdeal_eq_top_of_le _ hLeTransIdentity_59 h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := hAddIdentity_458 i hi j hij
    have boundedDegree_142 : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have hwjImpl : w (ULift.up j) = (c.restrictImpl hMatrixIdentity_26).coordImpl j := by
      have h1 : w (ULift.up j) = wbImpl b := by
        rw [← boundedDegree_142]
        exact hLe_83 b
      rw [h1]
      exact hvb3 b i hi j hij hb
    refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hAlgebraicGeometryIdentity c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', hIsAffineEqHU⟩ = Ideal.span {(c.restrictImpl hMatrixIdentity_26).coordImpl j} := by
      have h := (c.restrictImpl hMatrixIdentity_26).ideal_eq_span_coord hIsAffineEqHU _ {j} (hNsome i hi j hij)
      simpa using h
    have h2 := ideal_eq_span_image_map_of_le (N[i]'hi) hIsAffineEqHU hAlgebraicGeometryIdentity hHxV _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, hwjImpl]
  · intro i i' hi hi' j h1 h2
    exact lenInProof_13 i i' hi hi' j h1 h2
  · have hZideal : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', hAlgebraicGeometryEqIsAffineSigma⟩
        = Ideal.span (((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl '' (S' : Set (Fin m))) :=
      ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).ideal_eq_span_coord hAlgebraicGeometryEqIsAffineSigma Z S' hZW'
    have hZres : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', isAffineOpenSubscheme H hAlgebraicGeometryIdentity⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE hpreV').op).hom ''
            (((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl '' (S' : Set (Fin m)))) :=
      ideal_eq_span_image_map_of_le Z hAlgebraicGeometryEqIsAffineSigma (isAffineOpenSubscheme H hAlgebraicGeometryIdentity)
        hpreV' _ hZideal
    rw [hZres, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (span_image_eq_of_isUnit_mul (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.coordImpl ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE hpreV').op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.restrictImpl hExistsIsAffineOpenMemAndSubset_6).restrictImpl hHyU).coordImpl b) := by
      rw [hc₃ ((ρ b : Fin n)), appLE_preimage_naturality H.subschemeι hHxV hpreV', hLe_83 b,
        hvb1 b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE hpreV').op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩

end MvPowerSeriesCondition

theorem hasStrictNormalCrossingsWith_ker_cons_of_comap :
    ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      (H : P.IdealSheafData) (N : List P.IdealSheafData),
      InStrictNormalCrossingPosition p (H :: N) →
      ∀ Z : H.subscheme.IdealSheafData,
        HasStrictNormalCrossingsWith (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι) →
        HasStrictNormalCrossingsWith p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  intro k _ _ P p _ H N hN Z hZImpl
  exact hasStrictNormalCrossingsWith_ker_cons_of_hasLocalCoordsOnSmoothHypersurface p H N Z hN hZImpl
    (hasLocalCoordsOnSmoothHypersurface_of_comap p H N Z hN hZImpl)

end FunctorialResolution

end
