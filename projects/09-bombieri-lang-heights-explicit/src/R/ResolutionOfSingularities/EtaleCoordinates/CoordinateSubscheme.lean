import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

theorem isAffineOpenSubscheme {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem card_compl_eq_sub (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def complOrderEmb (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (card_compl_eq_sub m S)

theorem complOrderEmb_notMem (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    complOrderEmb m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (card_compl_eq_sub m S) i)

theorem exists_complOrderEmb_eq (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), complOrderEmb m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (card_compl_eq_sub m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def mvPolynomialCoordIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem mvPolynomialCoordIdeal_eq_span (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    mvPolynomialCoordIdeal k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem X_mem_mvPolynomialCoordIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ mvPolynomialCoordIdeal k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def renameCompl (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (complOrderEmb m S i.down))

@[simp] theorem renameCompl_X (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    renameCompl k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (complOrderEmb m S i)) :=
  MvPolynomial.aeval_X _ _

theorem renameCompl_C (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    renameCompl k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (complOrderEmb m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def substZeroOnFinset (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complOrderEmb_eq m S h)))

def setCoordsZero (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (substZeroOnFinset k m S)

theorem setCoordsZero_X_of_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : setCoordsZero k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : setCoordsZero k m S (MvPolynomial.X (ULift.up.{u} j)) = substZeroOnFinset k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem setCoordsZero_X_complOrderEmb (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    setCoordsZero k m S (MvPolynomial.X (ULift.up.{u} (complOrderEmb m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : complOrderEmb m S i ∉ S := complOrderEmb_notMem m S i
  have h1 : setCoordsZero k m S (MvPolynomial.X (ULift.up.{u} (complOrderEmb m S i)))
      = substZeroOnFinset k m S (ULift.up.{u} (complOrderEmb m S i)) := MvPolynomial.aeval_X _ _
  have h2 : substZeroOnFinset k m S (ULift.up.{u} (complOrderEmb m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complOrderEmb_eq m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (exists_complOrderEmb_eq m S hnot) = i :=
    (complOrderEmb m S).injective (Classical.choose_spec (exists_complOrderEmb_eq m S hnot))
  rw [h1, h2, h3]

theorem setCoordsZeroEqMvPolynomial (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    setCoordsZero k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (substZeroOnFinset k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem setCoordsZero_eq_zero_of_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ mvPolynomialCoordIdeal k m S) :
    setCoordsZero k m S q = 0 := by
  have hkerImpl : mvPolynomialCoordIdeal k m S ≤ RingHom.ker ((setCoordsZero k m S).toRingHom) := by
    rw [mvPolynomialCoordIdeal_eq_span, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (setCoordsZero k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      setCoordsZero_X_of_mem k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((setCoordsZero k m S).toRingHom) := hkerImpl hq
  have h2 : (setCoordsZero k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem etale_quotientMap {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let instPA : Algebra P A := f.toAlgebra
  have hfA : Algebra.Etale P A := hf
  let instQuot : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hqm : ∀ x : P, algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk (Ideal.map f I) (f x) := by
    intro x
    show Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map (Ideal.Quotient.mk I x) = _
    rw [Ideal.quotientMap_mk]
  have hst : IsScalarTower P (P ⧸ I) (A ⧸ Ideal.map f I) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show Ideal.Quotient.mk (Ideal.map f I) (f x)
      = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (algebraMap P (P ⧸ I) x)
    rw [Ideal.Quotient.algebraMap_eq, hqm x]
  have hcomm : ∀ x : P, (1 : P ⧸ I) ⊗ₜ[P] (f x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := by
    intro x
    have h1 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h2 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h3 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x) := rfl
    have h4 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := rfl
    rw [← h3, ← h4, h1, h2]
  have hb : ∀ (x : P) (a : A),
      (1 : P ⧸ I) ⊗ₜ[P] (f x * a) = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
    intro x a
    have e1 : ((1 : P ⧸ I) ⊗ₜ[P] (f x)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x * a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e1, ← e2, hcomm]
  obtain ⟨φ, hφ⟩ : ∃ φ : ((P ⧸ I) ⊗[P] A) →ₐ[P ⧸ I] (A ⧸ Ideal.map f I),
      ∀ (q : P ⧸ I) (a : A), φ (q ⊗ₜ[P] a)
        = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) q * Ideal.Quotient.mk (Ideal.map f I) a :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId (P ⧸ I) (A ⧸ Ideal.map f I))
        (Ideal.Quotient.mkₐ P (Ideal.map f I)) (fun _ _ => Commute.all _ _),
      fun q a => by
        simp [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A ⧸ Ideal.map f I) →+* ((P ⧸ I) ⊗[P] A),
      ∀ a : A, ψ (Ideal.Quotient.mk (Ideal.map f I) a) = (1 : P ⧸ I) ⊗ₜ[P] a := by
    have hzeroImpl : ∀ a ∈ Ideal.map f I,
        (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom a = 0 := by
      have hle : Ideal.map f I ≤ RingHom.ker
          (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show (1 : P ⧸ I) ⊗ₜ[P] (f x) = 0
        rw [hcomm, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
    exact ⟨Ideal.Quotient.lift (Ideal.map f I)
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom hzeroImpl,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.induction_on (motive := fun t => ψ (φ t) = t) t ?_ ?_ ?_
    · simp
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu hvImpl
      rw [map_add, map_add, hu, hvImpl]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(1 : P ⧸ I) ⊗ₜ[P] a, by rw [hφ, map_one, one_mul]⟩
  have e : ((P ⧸ I) ⊗[P] A) ≃ₐ[P ⧸ I] (A ⧸ Ideal.map f I) :=
    AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩
  have hbc : Algebra.Etale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := inferInstance
  have hfe : Algebra.FormallyEtale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.formallyEtale
  have hfp : Algebra.FinitePresentation (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.finitePresentation
  show Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I)
  exact ⟨Algebra.FormallyEtale.of_equiv e, hfp.equiv e⟩

private theorem setCoordsZero_renameCompl (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    setCoordsZero k m S (renameCompl k m S q) = q := by
  have h : (setCoordsZero k m S).comp (renameCompl k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, renameCompl_X, setCoordsZero_X_complOrderEmb, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem quotientMk_renameCompl_setCoordsZero (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (mvPolynomialCoordIdeal k m S) (renameCompl k m S (setCoordsZero k m S p))
      = Ideal.Quotient.mk (mvPolynomialCoordIdeal k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (mvPolynomialCoordIdeal k m S)).comp
        ((renameCompl k m S).comp (setCoordsZero k m S))
      = Ideal.Quotient.mkₐ k (mvPolynomialCoordIdeal k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, setCoordsZero_X_of_mem k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact X_mem_mvPolynomialCoordIdeal k m S hj
    · obtain ⟨i, rfl⟩ := exists_complOrderEmb_eq m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, setCoordsZero_X_complOrderEmb, renameCompl_X]
  exact DFunLike.congr_fun h p

private theorem bijective_quotientMk_comp_renameCompl (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (mvPolynomialCoordIdeal k m S)).comp (renameCompl k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : renameCompl k m S q ∈ mvPolynomialCoordIdeal k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := setCoordsZero_eq_zero_of_mem k m S hq'
    rwa [setCoordsZero_renameCompl] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨setCoordsZero k m S p, ?_⟩
    show Ideal.Quotient.mk (mvPolynomialCoordIdeal k m S) (renameCompl k m S (setCoordsZero k m S p))
        = Ideal.Quotient.mk (mvPolynomialCoordIdeal k m S) p
    exact quotientMk_renameCompl_setCoordsZero k m S p

theorem etale_quotientMk_comp_renameCompl (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (hJImpl : J = Ideal.map f (mvPolynomialCoordIdeal k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (renameCompl k m S).toRingHom).Etale := by
  subst hJImpl
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (mvPolynomialCoordIdeal k m S))).comp f).comp
        (renameCompl k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (mvPolynomialCoordIdeal k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (mvPolynomialCoordIdeal k m S)).comp (renameCompl k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact bijective_quotientMk_comp_renameCompl k m S
  · exact etale_quotientMap hf (mvPolynomialCoordIdeal k m S)

private theorem instPAMvPolynomialEq {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (algebraMapInProof_170 : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let instPA : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let toAlgebraInProof_7 : Algebra A B := ρ.toAlgebra
  let instPB : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hFormallyEtaleEqHfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
  have hfu : Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin n)) k) A := inferInstance
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (ULift.{u} (Fin n)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential ..
  have key : ∀ a y : A, ρ (D (a * y)) - D' (ρ (a * y))
      = ρ a * (ρ (D y) - D' (ρ y)) + ρ y * (ρ (D a) - D' (ρ a)) := by
    intro a y
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
    ring
  have hP : ∀ q : MvPolynomial (ULift.{u} (Fin n)) k, ρ (D (f q)) = D' (ρ (f q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [hC a, algebraMapInProof_170 a]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q j hq =>
        have hk := key (f q) (f (MvPolynomial.X j))
        rw [hq, hX j, sub_self, sub_self, mul_zero, mul_zero, add_zero, ← map_mul f] at hk
        exact sub_eq_zero.mp hk
  let G : Derivation (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    { toFun := fun y => ρ (D y) - D' (ρ y)
      map_add' := by
        intro a b
        show ρ (D (a + b)) - D' (ρ (a + b))
            = (ρ (D a) - D' (ρ a)) + (ρ (D b) - D' (ρ b))
        simp only [map_add]
        ring
      map_smul' := by
        intro r y
        show ρ (D (r • y)) - D' (ρ (r • y)) = r • (ρ (D y) - D' (ρ y))
        have hsA : r • y = f r * y := rfl
        have hsB : ∀ b : B, r • b = ρ (f r) * b := fun _ => rfl
        rw [hsA, hsB, key, hP r]
        ring
      map_one_eq_zero' := by
        show ρ (D 1) - D' (ρ 1) = 0
        simp
      leibniz' := by
        intro a b
        show ρ (D (a * b)) - D' (ρ (a * b))
            = a • (ρ (D b) - D' (ρ b)) + b • (ρ (D a) - D' (ρ a))
        have hsA : ∀ (a : A) (b : B), a • b = ρ a * b := fun _ _ => rfl
        rw [hsA, hsA]
        exact key a b }
  have hfin : ρ (D x) - D' (ρ x) = 0 := by
    have hKaehlerDifferentialIdentity_6 : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [hKaehlerDifferentialIdentity_6, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem EtaleChart.coord_restrict {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.restrictImpl hVU).coordImpl j = (X.presheaf.map (homOfLE hVU).op).hom (c.coordImpl j) := by
  have key : ∀ {A B C D : (Opens ↥X)ᵒᵖ} {R : CommRingCat.{u}} (f : R ⟶ X.presheaf.obj A)
      (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D) (z : R),
      (X.presheaf.map β).hom ((f ≫ X.presheaf.map α).hom z)
        = (X.presheaf.map δ).hom ((X.presheaf.map γ).hom (f.hom z)) := by
    intro A B C D R f α β γ δ z
    have h : X.presheaf.map α ≫ X.presheaf.map β = X.presheaf.map γ ≫ X.presheaf.map δ :=
      (X.presheaf.map_comp α β).symm.trans
        ((congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (X.presheaf.map_comp γ δ))
    exact congrArg (fun g : X.presheaf.obj A ⟶ X.presheaf.obj D => g.hom (f.hom z)) h
  simp [EtaleChart.restrictImpl, EtaleChart.coordImpl]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem EtaleChart.map_mvPolynomialCoordIdeal_eq_ideal (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S) :
    Ideal.map c.homogeneousLocalizationAway (mvPolynomialCoordIdeal k m S) = Z.ideal ⟨U, hU⟩ := by
  have hfunImpl : (fun j : Fin m => c.homogeneousLocalizationAway (MvPolynomial.X (ULift.up.{u} j))) = c.coordImpl :=
    funext fun j => c.coordRingHom_X j
  rw [c.ideal_eq_span_coord hU Z S h, mvPolynomialCoordIdeal_eq_span, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) hfunImpl

def EtaleChart.restrictToSubschemeCoords (c : EtaleChart p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl (complOrderEmb m S i.down)))

private theorem concreteCategoryIdentity {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem commRingCatIso_inv_hom_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem commRingCatIso_hom_inv_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem bijective_commRingCatIso_inv {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [commRingCatIso_hom_inv_apply, commRingCatIso_hom_inv_apply] at h
  · intro x
    exact ⟨e.hom.hom x, commRingCatIso_inv_hom_apply e x⟩

private theorem iso_hom_appTop_inv_appTop_apply {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [concreteCategoryIdentity] at h1
  rw [h1]
  simp

private theorem affineSpaceGlobalSectionsHom_apply (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    affineSpaceGlobalSectionsHom K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem affineSpaceGlobalSectionsHom_X_eq_coord (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    affineSpaceGlobalSectionsHom K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [affineSpaceGlobalSectionsHom_apply, ← h]
  exact iso_hom_appTop_inv_appTop_apply
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem affineSpaceGlobalSectionsHom_C (K : Type u) [Field K] (n : ℕ) (a : K) :
    affineSpaceGlobalSectionsHom K n (MvPolynomial.C a) =
      ((affineSpaceFinToSpec K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have hov : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      affineSpaceFinToSpec K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have hmor : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = affineSpaceFinToSpec K n := by
    rw [← hov, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have hnatImpl := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [hnatImpl]
    rfl
  rw [affineSpaceGlobalSectionsHom_apply, h1, ← concreteCategoryIdentity, hmor]

private theorem etale_specMap_of_etale {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem etale_homOfVector_of_appTop_etale {Wsch : Scheme.{u}} [IsAffine Wsch]
    {K : Type u} [Field K]
    {n : ℕ} (q : Wsch ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(Wsch, ⊤))
    (hvImpl : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have hEqInProof_44 : φ.hom.Etale := hvImpl
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = Wsch.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = Wsch.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (Wsch.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = Wsch.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := etale_specMap_of_etale φ hEqInProof_44
  rw [key]
  infer_instance

private theorem appTop_comp_specIso_eq_affineSpaceGlobalSectionsHom {Wsch : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : Wsch ⟶ affineSpaceFin K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (affineSpaceGlobalSectionsHom K n x) := by
  rw [affineSpaceGlobalSectionsHom_apply]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [concreteCategoryIdentity]

private theorem subschemeEqSubschemeObjIso (Zd : X.IdealSheafData) (UoImpl : X.Opens)
    (hUo : IsAffineOpen UoImpl) (z : Γ(X, UoImpl)) :
    (Zd.subschemeι.appLE UoImpl (Zd.subschemeι ⁻¹ᵁ UoImpl) le_rfl).hom z
      = (Zd.subschemeObjIso ⟨UoImpl, hUo⟩).inv.hom
          (Ideal.Quotient.mk (Zd.ideal ⟨UoImpl, hUo⟩) z) := by
  have hh : Zd.subschemeι.app UoImpl
      = CommRingCat.ofHom (Ideal.Quotient.mk (Zd.ideal ⟨UoImpl, hUo⟩)) ≫
        (Zd.subschemeObjIso ⟨UoImpl, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app Zd ⟨UoImpl, hUo⟩
  have h2 : Zd.subschemeι.appLE UoImpl (Zd.subschemeι ⁻¹ᵁ UoImpl) le_rfl = Zd.subschemeι.app UoImpl := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem coordRingHom_apply (c : EtaleChart p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.homogeneousLocalizationAway x = U.topIso.hom.hom (c.map.appTop.hom (affineSpaceGlobalSectionsHom k m x)) :=
  rfl

private theorem subschemeIdentity_10 {Wsch Ysch : Scheme.{u}} (q : Wsch ⟶ Ysch)
    (Zd : Wsch.IdealSheafData) (UoImpl : Wsch.Opens) (x : Γ(Ysch, ⊤)) :
    (Zd.subschemeι ⁻¹ᵁ UoImpl).topIso.inv.hom
        ((Zd.subschemeι.appLE UoImpl (Zd.subschemeι ⁻¹ᵁ UoImpl) le_rfl).hom
          (UoImpl.topIso.hom.hom (((UoImpl.ι ≫ q).appTop).hom x)))
      = (((Zd.subschemeι ⁻¹ᵁ UoImpl).ι ≫ (Zd.subschemeι ≫ q)).appTop).hom x := by
  have htop1 : q ⁻¹ᵁ (⊤ : Ysch.Opens) = ⊤ := by simp
  have hIntermediateFieldEqTop_8 : (Zd.subschemeι ≫ q) ⁻¹ᵁ (⊤ : Ysch.Opens) = ⊤ := by simp
  have e1 : UoImpl ≤ q ⁻¹ᵁ (⊤ : Ysch.Opens) := le_top.trans htop1.ge
  have e2 : (Zd.subschemeι ⁻¹ᵁ UoImpl) ≤ (Zd.subschemeι ≫ q) ⁻¹ᵁ (⊤ : Ysch.Opens) :=
    le_top.trans hIntermediateFieldEqTop_8.ge
  have hq : (UoImpl.ι ≫ q).appTop = q.appLE ⊤ UoImpl e1 ≫ UoImpl.topIso.inv :=
    (appLE_top_comp_topIso_inv q UoImpl e1).symm
  have hq2Impl : (Zd.subschemeι ≫ q).appLE ⊤ (Zd.subschemeι ⁻¹ᵁ UoImpl) e2 ≫
        (Zd.subschemeι ⁻¹ᵁ UoImpl).topIso.inv
      = ((Zd.subschemeι ⁻¹ᵁ UoImpl).ι ≫ (Zd.subschemeι ≫ q)).appTop :=
    appLE_top_comp_topIso_inv (Zd.subschemeι ≫ q) (Zd.subschemeι ⁻¹ᵁ UoImpl) e2
  have key : (UoImpl.ι ≫ q).appTop ≫ UoImpl.topIso.hom ≫
        Zd.subschemeι.appLE UoImpl (Zd.subschemeι ⁻¹ᵁ UoImpl) le_rfl ≫
          (Zd.subschemeι ⁻¹ᵁ UoImpl).topIso.inv
      = ((Zd.subschemeι ⁻¹ᵁ UoImpl).ι ≫ (Zd.subschemeι ≫ q)).appTop := by
    rw [hq, ← hq2Impl, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((UoImpl.ι ≫ q).appTop ≫ UoImpl.topIso.hom ≫
      Zd.subschemeι.appLE UoImpl (Zd.subschemeι ⁻¹ᵁ UoImpl) le_rfl ≫
        (Zd.subschemeι ⁻¹ᵁ UoImpl).topIso.inv).hom x = _
  rw [key]

private theorem appTop_homOfVector_restrictToSubschemeCoords_eq (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.restrictToSubschemeCoords Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.homogeneousLocalizationAway).comp
            (renameCompl k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have hoverImpl : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restrictToSubschemeCoords Z S) ≫ affineSpaceFinToSpec k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [appTop_comp_specIso_eq_affineSpaceGlobalSectionsHom, affineSpaceGlobalSectionsHom_C, ← concreteCategoryIdentity, hoverImpl]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.homogeneousLocalizationAway (renameCompl k m S (MvPolynomial.C a)))))
    rw [renameCompl_C, coordRingHom_apply, affineSpaceGlobalSectionsHom_C, ← concreteCategoryIdentity,
      c.comp_struct, ← subschemeEqSubschemeObjIso Z U hU, subschemeIdentity_10]
  · obtain ⟨i⟩ := i
    rw [appTop_comp_specIso_eq_affineSpaceGlobalSectionsHom, affineSpaceGlobalSectionsHom_X_eq_coord, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl (complOrderEmb m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.homogeneousLocalizationAway (renameCompl k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [renameCompl_X, EtaleChart.coordRingHom_X, ← subschemeEqSubschemeObjIso Z U hU]

theorem EtaleChart.etale_homOfVector_restrictToSubschemeCoords (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal Z U = c.coordIdeal S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.restrictToSubschemeCoords Z S)) := by
  have hVa : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := isAffineOpenSubscheme Z hU
  refine etale_homOfVector_of_appTop_etale _ _ ?_
  rw [appTop_homOfVector_restrictToSubschemeCoords_eq c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact etale_quotientMk_comp_renameCompl k m S c.homogeneousLocalizationAway (c.coordRingHom_etale hU) (Z.ideal ⟨U, hU⟩)
      (c.map_mvPolynomialCoordIdeal_eq_ideal hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (bijective_commRingCatIso_inv (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (bijective_commRingCatIso_inv (Z.subschemeObjIso ⟨U, hU⟩))

def EtaleChart.restrictToSubscheme (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S) :
    EtaleChart (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  EtaleChart.ofCoords (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.restrictToSubschemeCoords Z S)
    (c.etale_homOfVector_restrictToSubschemeCoords hU Z S h)

theorem EtaleChart.restrictToSubscheme_coord (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S)
    (i : Fin (m - S.card)) :
    (c.restrictToSubscheme hU Z S h).coordImpl i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl (complOrderEmb m S i)) := by
  have hmapeq : (c.restrictToSubscheme hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restrictToSubschemeCoords Z S) :=
    EtaleChart.ofCoords_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.restrictToSubschemeCoords Z S) (c.etale_homOfVector_restrictToSubschemeCoords hU Z S h)
  have hcoord : ((c.restrictToSubscheme hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.coordImpl (complOrderEmb m S i))) := by
    rw [hmapeq]
    apply AffineSpace.homOfVector_appTop_coord
  rw [EtaleChart.coord_def (c.restrictToSubscheme hU Z S h) i, hcoord]
  exact commRingCatIso_hom_inv_apply _ _

private theorem restrictToSubschemeEqSubscheme (c : EtaleChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.restrictToSubscheme hU Z S h).homogeneousLocalizationAway x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.homogeneousLocalizationAway (renameCompl k m S x)) := by
  have hmapeq : (c.restrictToSubscheme hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restrictToSubschemeCoords Z S) :=
    EtaleChart.ofCoords_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.restrictToSubschemeCoords Z S) (c.etale_homOfVector_restrictToSubschemeCoords hU Z S h)
  have hψ := DFunLike.congr_fun (appTop_homOfVector_restrictToSubschemeCoords_eq c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [coordRingHom_apply (c.restrictToSubscheme hU Z S h) x, hmapeq, ← appTop_comp_specIso_eq_affineSpaceGlobalSectionsHom, hψ,
    commRingCatIso_hom_inv_apply]
  exact (subschemeEqSubschemeObjIso Z U hU _).symm

private theorem presheaf_map_comp_eq {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem appLEEqTopIso_6 {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact presheaf_map_comp_eq _ _ _

private theorem restrictToSubscheme_map_appTop_coord (c : EtaleChart p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal Z U = c.coordIdeal S)
    (i : Fin (m - S.card)) :
    ((c.restrictToSubscheme hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl (complOrderEmb m S i))) := by
  simp [EtaleChart.restrictToSubscheme, EtaleChart.ofCoords_map,
    EtaleChart.restrictToSubschemeCoords]

theorem EtaleChart.restrictToSubscheme_coordIdeal_singleton (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal Z U = c.coordIdeal S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : restrictIdeal E U = c.coordIdeal {complOrderEmb m S i}) :
    restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.restrictToSubscheme hU Z S h).coordIdeal {i} := by
  have hVaff : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := isAffineOpenSubscheme Z hU
  have hVa : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := hVaff
  have hAa : IsAffine (affineSpaceFin k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have hL1Impl : (restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, hVaff⟩ le_rfl
  have hL3 : E.ideal ⟨U, hU⟩ = Ideal.span {c.coordImpl (complOrderEmb m S i)} := by
    rw [c.ideal_eq_span_coord hU E {complOrderEmb m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.restrictToSubscheme hU Z S h).coordIdeal {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.restrictToSubscheme hU Z S h).map.appTop).hom
        ((coordSubspaceIdeal k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal]
    exact Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop _ _
  have hR2Impl : (coordSubspaceIdeal k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [coordSubspaceIdeal_eq_ofIdealTop_span_coord, Scheme.IdealSheafData.ofIdealTop_ideal_top, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.restrictToSubscheme hU Z S h).coordIdeal {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [hL1Impl, hL2, hL3, hR1, hR2Impl]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [restrictToSubscheme_map_appTop_coord, appLEEqTopIso_6]

theorem restrictIdealEqTop {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : restrictIdeal E U = ⊤) :
    restrictIdeal (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [restrictIdealEqComap] at hE
  rw [restrictIdealEqComap, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem surjectiveSubscheme {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [subschemeEqSubschemeObjIso Z U hU, hz]
  exact commRingCatIso_inv_hom_apply _ y

theorem EtaleChart.existsBasisDerivation_2 [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = sectionsAlgebraMap k p U)
    (c : EtaleChart p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.coordImpl j) = if j = i then 1 else 0 := by
  classical
  let instPoly : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (EtaleChart.coordRingHom_C c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.algebra_formallyEtale hU
  refine ⟨(EtaleCoordinates_3.basisDerivation k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((EtaleCoordinates_3.basisDerivation k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = EtaleCoordinates_3.partialDeriv k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, EtaleCoordinates_3.basisDerivation_apply]
    rfl
  have hcoord : c.coordImpl j
      = EtaleCoordinates_3.coordImpl k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (EtaleChart.etaleCoordinates_coord c j).symm
  rw [hB, hcoord, EtaleCoordinates_3.partialDeriv_coord]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem EtaleChart.subschemeIdentity_3 (c : EtaleChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal Z U = c.coordIdeal S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = sectionsAlgebraMap k p U)
    (algebraMapSubscheme : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      sectionsAlgebraMap k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.coordImpl j) = if j = complOrderEmb m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.restrictToSubscheme hU Z S h).coordImpl j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have hcoord : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.coordImpl j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl j)) := by
    intro j
    by_cases hj : j ∈ S
    · have hmemI : c.coordImpl j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.ideal_eq_span_coord hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have hzeroImpl : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coordImpl j) = 0 := by
        rw [subschemeEqSubschemeObjIso Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr hmemI, map_zero]
      have hNeInProof : j ≠ complOrderEmb m S i := fun hh => complOrderEmb_notMem m S i (hh ▸ hj)
      rw [hD j, if_neg hNeInProof, hzeroImpl]
      simp
    · obtain ⟨l, rfl⟩ := exists_complOrderEmb_eq m S hj
      have hclImpl : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.coordImpl (complOrderEmb m S l)) = (c.restrictToSubscheme hU Z S h).coordImpl l :=
        (EtaleChart.restrictToSubscheme_coord c hU Z S h l).symm
      rw [hD (complOrderEmb m S l), hclImpl, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : complOrderEmb m S l = complOrderEmb m S i =>
          hli ((complOrderEmb m S).injective hh))]
        exact map_zero _
  refine instPAMvPolynomialEq c.homogeneousLocalizationAway (c.algebra_formallyEtale hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.coordRingHom_C a
  · intro a
    rw [halg, algebraMapSubscheme, ← EtaleChart.coordRingHom_C c a,
      ← EtaleChart.coordRingHom_C (c.restrictToSubscheme hU Z S h) a,
      restrictToSubschemeEqSubscheme c hU Z S h, renameCompl_C]
  · rintro ⟨j⟩
    rw [EtaleChart.coordRingHom_X]
    exact hcoord j

end FunctorialResolution
