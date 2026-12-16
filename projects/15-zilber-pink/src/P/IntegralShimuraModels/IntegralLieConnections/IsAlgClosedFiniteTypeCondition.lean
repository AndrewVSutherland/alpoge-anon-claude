import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix MvPolynomial
open matrixInProof_3 (DepTauCardDepData)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : DepTauCardDepData} {n N : ℕ}

theorem continuousMatrixEq (P : RangeIsAlgClosedCondition A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : MatrixMvPolynomialCondition s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [RangeIsAlgClosedCondition.ad, continuousInProof_2, Matrix.sum_apply, map_sum]

theorem matrixSumApplyEq_6 (L : LieLattice N) (ψ : B →+* B') (x : MatrixMvPolynomialCondition N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem matrixMembershipIdentity_4 (ψ : B →+* B') : (matrixMembership s B).map ψ = matrixMembership s B' := by
  ext i j; by_cases h : i = j <;> simp [matrixMembership, diagonal_apply, h]

theorem sumIdentity_499 (L : LieLattice N) (g : FlipCondition N B) (x : MatrixMvPolynomialCondition N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem singleIdentity_108 (P : RangeIsAlgClosedCondition A s.N n) (φ : A →+* B) (i : Fin s.N) : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
  simp [RangeIsAlgClosedCondition.ad, continuousInProof_2, Pi.single_apply]

theorem continuousMatrix_5 {P : RangeIsAlgClosedCondition A s.N n} {φ : A →+* B} {g : FlipCondition s.N B} (hu : IsUnit g)
    (hb : ∀ i, g * (P.c i).map φ = ad s.L B (fun a => g a i) * g) (hd : g * P.ad φ (φ ∘ P.h) = matrixMembership s B * g) :
    matrixSubmoduleZMod P φ g := by
  refine ⟨hu, fun x => ?_, hd⟩
  calc g * P.ad φ x = ∑ i, x i • (g * (P.c i).map φ) := by
        simp [RangeIsAlgClosedCondition.ad, continuousInProof_2, Matrix.mul_sum, Matrix.mul_smul]
    _ = ∑ i, x i • (ad s.L B (fun a => g a i) * g) := by simp only [hb]
    _ = ad s.L B (g *ᵥ x) * g := by rw [sumIdentity_499, Finset.sum_mul]; simp [Matrix.smul_mul]

theorem mulIdentity_534 {P : RangeIsAlgClosedCondition A s.N n} {φ : A →+* B} {g : FlipCondition s.N B} (h : matrixSubmoduleZMod P φ g) (i : Fin s.N) :
    g * (P.c i).map φ = ad s.L B (fun a => g a i) * g := by
  have e := h.2.1 (Pi.single i 1)
  rw [singleIdentity_108] at e
  have h2 : g *ᵥ Pi.single i 1 = fun a => g a i := by funext a; simp [mulVec_single]
  rwa [h2] at e

variable (A N) in
abbrev mvPolynomialInProof_835 := MvPolynomial (Fin N × Fin N) A

variable (A N) in
def mvPolynomialInProof_1012 : FlipCondition N (mvPolynomialInProof_835 A N) := Matrix.of fun i j => X (i, j)

variable (P : RangeIsAlgClosedCondition A s.N n)

def idealMvPolynomial_53 : Ideal (mvPolynomialInProof_835 A s.N) := Ideal.span
  ({r | ∃ i a b, r = (mvPolynomialInProof_1012 A s.N * (P.c i).map (algebraMap A (mvPolynomialInProof_835 A s.N)) -
      ad s.L (mvPolynomialInProof_835 A s.N) (fun a => mvPolynomialInProof_1012 A s.N a i) * mvPolynomialInProof_1012 A s.N) a b} ∪
    {r | ∃ a b, r = (mvPolynomialInProof_1012 A s.N * P.ad (algebraMap A (mvPolynomialInProof_835 A s.N)) (algebraMap A _ ∘ P.h) - matrixMembership s (mvPolynomialInProof_835 A s.N) * mvPolynomialInProof_1012 A s.N) a b})

abbrev localizationAwayInProof_12 (w : mvPolynomialInProof_835 A s.N) := Localization.Away (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * w))

def mvPolynomialLocalizationAway (w : mvPolynomialInProof_835 A s.N) : mvPolynomialInProof_835 A s.N →+* localizationAwayInProof_12 P w :=
  (algebraMap (mvPolynomialInProof_835 A s.N ⧸ idealMvPolynomial_53 P) (localizationAwayInProof_12 P w)).comp (Ideal.Quotient.mk (idealMvPolynomial_53 P))

def localizationAwayInProof_6 (w : mvPolynomialInProof_835 A s.N) : A →+* localizationAwayInProof_12 P w := (mvPolynomialLocalizationAway P w).comp (algebraMap A (mvPolynomialInProof_835 A s.N))

def localizationAwayInProof_4 (w : mvPolynomialInProof_835 A s.N) : FlipCondition s.N (localizationAwayInProof_12 P w) := (mvPolynomialInProof_1012 A s.N).map (mvPolynomialLocalizationAway P w)

theorem mvPolynomialIdentity_479 (f : mvPolynomialInProof_835 A s.N →+* B) (i : Fin s.N) :
    (mvPolynomialInProof_1012 A s.N * (P.c i).map (algebraMap A (mvPolynomialInProof_835 A s.N)) - ad s.L (mvPolynomialInProof_835 A s.N) (fun a => mvPolynomialInProof_1012 A s.N a i) * mvPolynomialInProof_1012 A s.N).map f =
      (mvPolynomialInProof_1012 A s.N).map f * (P.c i).map (f.comp (algebraMap A (mvPolynomialInProof_835 A s.N))) -
        ad s.L B (fun a => (mvPolynomialInProof_1012 A s.N).map f a i) * (mvPolynomialInProof_1012 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, matrixSumApplyEq_6, Matrix.map_map]
  rfl

theorem mvPolynomialIdentity_352 (f : mvPolynomialInProof_835 A s.N →+* B) :
    (mvPolynomialInProof_1012 A s.N * P.ad (algebraMap A (mvPolynomialInProof_835 A s.N)) (algebraMap A _ ∘ P.h) - matrixMembership s (mvPolynomialInProof_835 A s.N) * mvPolynomialInProof_1012 A s.N).map f =
      (mvPolynomialInProof_1012 A s.N).map f * P.ad (f.comp (algebraMap A (mvPolynomialInProof_835 A s.N))) (f.comp (algebraMap A (mvPolynomialInProof_835 A s.N)) ∘ P.h) -
        matrixMembership s B * (mvPolynomialInProof_1012 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, continuousMatrixEq, matrixMembershipIdentity_4]
  rfl

theorem ringHomBound_16 (f : mvPolynomialInProof_835 A s.N →+* B) (hf : matrixSubmoduleZMod P (f.comp (algebraMap A (mvPolynomialInProof_835 A s.N))) ((mvPolynomialInProof_1012 A s.N).map f)) :
    idealMvPolynomial_53 P ≤ RingHom.ker f := by
  rw [idealMvPolynomial_53, Ideal.span_le]
  rintro r (⟨i, a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · have hz := mvPolynomialIdentity_479 P f i
    rw [mulIdentity_534 hf i, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e
  · have hz := mvPolynomialIdentity_352 P f
    rw [hf.2.2, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e

theorem localizationAwayInProof_3 (w : mvPolynomialInProof_835 A s.N) : matrixSubmoduleZMod P (localizationAwayInProof_6 P w) (localizationAwayInProof_4 P w) := by
  have hq : ∀ r ∈ idealMvPolynomial_53 P, mvPolynomialLocalizationAway P w r = 0 := fun r hr => by
    simp only [mvPolynomialLocalizationAway, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hunit : IsUnit (mvPolynomialLocalizationAway P w ((mvPolynomialInProof_1012 A s.N).det * w)) :=
    IsLocalization.Away.algebraMap_isUnit (S := localizationAwayInProof_12 P w) (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * w))
  refine continuousMatrix_5 ?_ (fun i => ?_) ?_
  · rw [isUnit_iff_isUnit_det, localizationAwayInProof_4, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [map_mul (mvPolynomialLocalizationAway P w)] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  · have e := mvPolynomialIdentity_479 P (mvPolynomialLocalizationAway P w) i
    have z : (mvPolynomialInProof_1012 A s.N * (P.c i).map (algebraMap A (mvPolynomialInProof_835 A s.N)) - ad s.L (mvPolynomialInProof_835 A s.N) (fun a => mvPolynomialInProof_1012 A s.N a i) * mvPolynomialInProof_1012 A s.N).map
        (mvPolynomialLocalizationAway P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm
  · have e := mvPolynomialIdentity_352 P (mvPolynomialLocalizationAway P w)
    have z : (mvPolynomialInProof_1012 A s.N * P.ad (algebraMap A (mvPolynomialInProof_835 A s.N)) (algebraMap A _ ∘ P.h) - matrixMembership s (mvPolynomialInProof_835 A s.N) * mvPolynomialInProof_1012 A s.N).map
        (mvPolynomialLocalizationAway P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inr ⟨a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm

theorem isLocalizationRingHomExtEq (w : mvPolynomialInProof_835 A s.N) (y₁ y₂ : localizationAwayInProof_12 P w →+* B) (h : y₁.comp (mvPolynomialLocalizationAway P w) = y₂.comp (mvPolynomialLocalizationAway P w)) : y₁ = y₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * w))) ?_
  refine Ideal.Quotient.ringHom_ext ?_
  simpa only [mvPolynomialLocalizationAway, RingHom.comp_assoc] using h

theorem mvPolynomialRingHomExtEq_3 (w : mvPolynomialInProof_835 A s.N) (y₁ y₂ : localizationAwayInProof_12 P w →+* B) (h1 : y₁.comp (localizationAwayInProof_6 P w) = y₂.comp (localizationAwayInProof_6 P w))
    (h2 : (localizationAwayInProof_4 P w).map y₁ = (localizationAwayInProof_4 P w).map y₂) : y₁ = y₂ := by
  refine isLocalizationRingHomExtEq P w y₁ y₂ (MvPolynomial.ringHom_ext (fun a => ?_) (fun ijImpl => ?_))
  · have := congrArg (fun f : A →+* B => f a) h1
    simpa [localizationAwayInProof_6, MvPolynomial.algebraMap_eq] using this
  · have := congrFun (congrFun h2 ijImpl.1) ijImpl.2
    simpa [localizationAwayInProof_4, mvPolynomialInProof_1012] using this

theorem localizationAwayIdentity (w : mvPolynomialInProof_835 A s.N) (φ : A →+* B) (g : FlipCondition s.N B) (hg : matrixSubmoduleZMod P φ g)
    (hw : IsUnit (MvPolynomial.eval₂Hom φ (fun ijImpl : Fin s.N × Fin s.N => g ijImpl.1 ijImpl.2) w)) :
    ∃! y : localizationAwayInProof_12 P w →+* B, y.comp (localizationAwayInProof_6 P w) = φ ∧ (localizationAwayInProof_4 P w).map y = g := by
  set ev := MvPolynomial.eval₂Hom φ (fun ijImpl : Fin s.N × Fin s.N => g ijImpl.1 ijImpl.2) with logHeightLeFinrank
  have hValuationEqBy_34 : (mvPolynomialInProof_1012 A s.N).map ev = g := by ext i j; simp [mvPolynomialInProof_1012, ev]
  have hCoeffBound_2 : ev.comp (algebraMap A (mvPolynomialInProof_835 A s.N)) = φ := by ext a; simp [ev, MvPolynomial.algebraMap_eq]
  have hgi : matrixSubmoduleZMod P (ev.comp (algebraMap A (mvPolynomialInProof_835 A s.N))) ((mvPolynomialInProof_1012 A s.N).map ev) := by rw [hValuationEqBy_34, hCoeffBound_2]; exact hg
  have hkerImpl := ringHomBound_16 P ev hgi
  set evalEqZero_5 := Ideal.Quotient.lift (idealMvPolynomial_53 P) ev (fun a ha => (RingHom.mem_ker).1 (hkerImpl ha)) with hMvPolynomialIdentity_3
  have hu : IsUnit (evalEqZero_5 (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * w))) := by
    rw [hMvPolynomialIdentity_3, Ideal.Quotient.lift_mk, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hValuationEqBy_34]
    exact ((isUnit_iff_isUnit_det _).mp hg.1).mul hw
  set y := IsLocalization.Away.lift (S := localizationAwayInProof_12 P w) (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * w)) hu with hy
  have hyqImpl : y.comp (mvPolynomialLocalizationAway P w) = ev := by
    ext r
    · simp [y, mvPolynomialLocalizationAway, evalEqZero_5, IsLocalization.Away.lift, IsLocalization.lift_eq]
    · simp [y, mvPolynomialLocalizationAway, evalEqZero_5, IsLocalization.Away.lift, IsLocalization.lift_eq]
  refine ⟨y, ⟨?_, ?_⟩, fun y' ⟨h1, h2⟩ => mvPolynomialRingHomExtEq_3 P w y' y ?_ ?_⟩
  · rw [localizationAwayInProof_6, ← RingHom.comp_assoc, hyqImpl, hCoeffBound_2]
  · rw [localizationAwayInProof_4, Matrix.map_map, ← RingHom.coe_comp, hyqImpl, hValuationEqBy_34]
  · rw [h1, localizationAwayInProof_6, ← RingHom.comp_assoc, hyqImpl, hCoeffBound_2]
  · rw [h2, localizationAwayInProof_4, Matrix.map_map, ← RingHom.coe_comp, hyqImpl, hValuationEqBy_34]

theorem continuousMatrixRingHom {φ : A →+* B} {g : FlipCondition s.N B} (h : matrixSubmoduleZMod P φ g) (ψ : B →+* B') :
    matrixSubmoduleZMod P (ψ.comp φ) (g.map ψ) := by
  refine continuousMatrix_5 (h.1.map (RingHom.mapMatrix ψ)) (fun i => ?_) ?_
  · have e := congrArg (fun M => M.map ψ) (mulIdentity_534 h i)
    simp only [Matrix.map_mul, matrixSumApplyEq_6, Matrix.map_map] at e
    exact e
  · have e := congrArg (fun M => M.map ψ) h.2.2
    simp only [Matrix.map_mul, continuousMatrixEq, matrixMembershipIdentity_4] at e
    simpa [Function.comp_def] using e

theorem mvPolynomialIdentity_502 (w : mvPolynomialInProof_835 A s.N) (y : localizationAwayInProof_12 P w →+* B) (r : mvPolynomialInProof_835 A s.N) :
    MvPolynomial.eval₂Hom (y.comp (localizationAwayInProof_6 P w)) (fun ijImpl : Fin s.N × Fin s.N => (localizationAwayInProof_4 P w).map y ijImpl.1 ijImpl.2) r =
      y (mvPolynomialLocalizationAway P w r) := by
  have : MvPolynomial.eval₂Hom (y.comp (localizationAwayInProof_6 P w)) (fun ijImpl : Fin s.N × Fin s.N => (localizationAwayInProof_4 P w).map y ijImpl.1 ijImpl.2) =
      y.comp (mvPolynomialLocalizationAway P w) := MvPolynomial.ringHom_ext (fun a => by simp [localizationAwayInProof_6, MvPolynomial.algebraMap_eq])
    (fun ijImpl => by simp [localizationAwayInProof_4, mvPolynomialInProof_1012])
  exact congrArg (fun f : mvPolynomialInProof_835 A s.N →+* B => f r) this

theorem isUnitInProof_51 (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) (h : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  obtain ⟨c', hc'⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hj : b * c - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hc', map_one]
  have hjj : (b * c - 1) * (b * c - 1) = 0 := by
    have : (b * c - 1) * (b * c - 1) ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hj hj
    rwa [hI, Ideal.mem_bot] at this
  have h1 : b * (c * (1 - (b * c - 1))) = 1 := by linear_combination -hjj
  exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩

theorem localizationAwayFormallySmooth (hW : IdealQuotientCondition_2) (P : RangeIsAlgClosedCondition A s.N s.m) (hok : P.SubringLamCondition) (w : mvPolynomialInProof_835 A s.N) (h2 : IsUnit (2 : localizationAwayInProof_12 P w))
    (hk : IsUnit (isKillingDistinct s.L (localizationAwayInProof_12 P w)).det) : (localizationAwayInProof_6 P w).FormallySmooth := by
  letI := (localizationAwayInProof_6 P w).toAlgebra
  show Algebra.FormallySmooth A (localizationAwayInProof_12 P w)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have hLocalizationAwayEqIdeal : (f : localizationAwayInProof_12 P w →+* B ⧸ I).comp (localizationAwayInProof_6 P w) = (Ideal.Quotient.mk I).comp (algebraMap A B) := by
    ext a
    have := f.commutes a
    simp only [RingHom.algebraMap_toAlgebra] at this
    simp [this, Ideal.Quotient.algebraMap_eq]
  set gb := (localizationAwayInProof_4 P w).map (f : localizationAwayInProof_12 P w →+* B ⧸ I) with hgb
  have hIdealEqBy_25 : matrixSubmoduleZMod P ((Ideal.Quotient.mk I).comp (algebraMap A B)) gb := by
    rw [← hLocalizationAwayEqIdeal]; exact continuousMatrixRingHom P (localizationAwayInProof_3 P w) _
  set g : FlipCondition s.N B := fun i j => (Ideal.Quotient.mk_surjective (gb i j)).choose with hg
  have hIdealIdentity_27 : g.map (Ideal.Quotient.mk I) = gb := by
    ext i j; exact (Ideal.Quotient.mk_surjective (gb i j)).choose_spec
  have hunImpl : subfieldInProof_2 s B := by
    constructor
    · refine isUnitInProof_51 I hI _ ?_
      have := h2.map (f : localizationAwayInProof_12 P w →+* B ⧸ I)
      have e : (f : localizationAwayInProof_12 P w →+* B ⧸ I) 2 = Ideal.Quotient.mk I 2 := by rw [map_ofNat, map_ofNat]
      rwa [e] at this
    · refine isUnitInProof_51 I hI _ ?_
      have := hk.map (f : localizationAwayInProof_12 P w →+* B ⧸ I)
      rw [RingHom.map_det] at this ⊢
      have e1 : (RingHom.mapMatrix (f : localizationAwayInProof_12 P w →+* B ⧸ I)) (isKillingDistinct s.L (localizationAwayInProof_12 P w)) = isKillingDistinct s.L (B ⧸ I) := by
        ext i j; simp [isKillingDistinct]
      have e2 : (RingHom.mapMatrix (Ideal.Quotient.mk I)) (isKillingDistinct s.L B) = isKillingDistinct s.L (B ⧸ I) := by
        ext i j; simp [isKillingDistinct]
      rwa [e1, ← e2] at this
  have hIooIdentity : I * I = ⊥ := by rw [← pow_two]; exact hI
  obtain ⟨g', hAlgebraMap_13, hConnectedComponentIn_7⟩ := hW s A B P (algebraMap A B) hok hunImpl I g hIooIdentity (by rw [hIdealIdentity_27]; exact hIdealEqBy_25)
  have hIdealIdentity_86 : g'.map (Ideal.Quotient.mk I) = gb := by
    rw [← hIdealIdentity_27]; ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (hConnectedComponentIn_7 i j)
  have hw : IsUnit (MvPolynomial.eval₂Hom (algebraMap A B) (fun ijImpl : Fin s.N × Fin s.N => g' ijImpl.1 ijImpl.2) w) := by
    refine isUnitInProof_51 I hI _ ?_
    have e : Ideal.Quotient.mk I (MvPolynomial.eval₂Hom (algebraMap A B) (fun ijImpl : Fin s.N × Fin s.N => g' ijImpl.1 ijImpl.2) w) =
        (f : localizationAwayInProof_12 P w →+* B ⧸ I) (mvPolynomialLocalizationAway P w w) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, ← mvPolynomialIdentity_502 P w (f : localizationAwayInProof_12 P w →+* B ⧸ I) w,
        MvPolynomial.coe_eval₂Hom, hLocalizationAwayEqIdeal]
      congr 1
      funext ijImpl
      simp only [Function.comp_apply]
      rw [← hgb, ← hIdealIdentity_86, Matrix.map_apply]
    rw [e]
    refine IsUnit.map _ ?_
    have hu := IsLocalization.Away.algebraMap_isUnit (S := localizationAwayInProof_12 P w)
      (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * w))
    have : mvPolynomialLocalizationAway P w ((mvPolynomialInProof_1012 A s.N).det * w) = mvPolynomialLocalizationAway P w (mvPolynomialInProof_1012 A s.N).det * mvPolynomialLocalizationAway P w w := map_mul _ _ _
    exact isUnit_of_mul_isUnit_right (this ▸ hu)
  obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := localizationAwayIdentity P w (algebraMap A B) g' hAlgebraMap_13 hw
  have hcomm : ∀ a, y (algebraMap A (localizationAwayInProof_12 P w) a) = algebraMap A B a := fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun h : A →+* B => h a) hy1
  let y' : localizationAwayInProof_12 P w →ₐ[A] B := { toRingHom := y, commutes' := hcomm }
  refine ⟨y', ?_⟩
  apply AlgHom.coe_ringHom_injective
  refine mvPolynomialRingHomExtEq_3 P w _ _ ?_ ?_
  · rw [hLocalizationAwayEqIdeal]; ext a
    have := congrArg (fun h : A →+* B => h a) hy1
    simp only [RingHom.comp_apply] at this
    show Ideal.Quotient.mk I (y (localizationAwayInProof_6 P w a)) = Ideal.Quotient.mk I (algebraMap A B a)
    rw [this]
  · rw [← hgb, ← hIdealIdentity_86, ← hy2, Matrix.map_map]
    rfl

theorem submoduleFgSpan_2 : (idealMvPolynomial_53 P).FG := by
  refine Submodule.fg_span (Set.Finite.union ?_ ?_)
  · have : {r | ∃ i a b, r = (mvPolynomialInProof_1012 A s.N * (P.c i).map (algebraMap A (mvPolynomialInProof_835 A s.N)) -
        ad s.L (mvPolynomialInProof_835 A s.N) (fun a => mvPolynomialInProof_1012 A s.N a i) * mvPolynomialInProof_1012 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N × Fin s.N => (mvPolynomialInProof_1012 A s.N * (P.c t.1).map (algebraMap A (mvPolynomialInProof_835 A s.N)) -
          ad s.L (mvPolynomialInProof_835 A s.N) (fun a => mvPolynomialInProof_1012 A s.N a t.1) * mvPolynomialInProof_1012 A s.N) t.2.1 t.2.2) := by
      ext r; constructor
      · rintro ⟨i, a, b, rfl⟩; exact ⟨(i, a, b), rfl⟩
      · rintro ⟨⟨i, a, b⟩, rfl⟩; exact ⟨i, a, b, rfl⟩
    rw [this]; exact Set.finite_range _
  · have : {r | ∃ a b, r = (mvPolynomialInProof_1012 A s.N * P.ad (algebraMap A (mvPolynomialInProof_835 A s.N)) (algebraMap A (mvPolynomialInProof_835 A s.N) ∘ P.h) -
        matrixMembership s (mvPolynomialInProof_835 A s.N) * mvPolynomialInProof_1012 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N => (mvPolynomialInProof_1012 A s.N * P.ad (algebraMap A (mvPolynomialInProof_835 A s.N))
          (algebraMap A (mvPolynomialInProof_835 A s.N) ∘ P.h) - matrixMembership s (mvPolynomialInProof_835 A s.N) * mvPolynomialInProof_1012 A s.N) t.1 t.2) := by
      ext r; constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    rw [this]; exact Set.finite_range _

theorem localizationAwayFinitePresentation (w : mvPolynomialInProof_835 A s.N) : (localizationAwayInProof_6 P w).FinitePresentation := by
  refine RingHom.FinitePresentation.comp ?_ (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine RingHom.FinitePresentation.comp ?_
    (RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact submoduleFgSpan_2 P))
  exact RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * w)))

theorem localizationAwaySmooth (hW : IdealQuotientCondition_2) (P : RangeIsAlgClosedCondition A s.N s.m) (hok : P.SubringLamCondition) (u : mvPolynomialInProof_835 A s.N) (N₀ : ℕ)
    (hN : (isKillingDistinct s.L ℤ).det ∣ (N₀ : ℤ)) (h2 : 2 ∣ N₀) : (localizationAwayInProof_6 P (C (N₀ : A) * u)).Smooth := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := localizationAwayInProof_12 P (C (N₀ : A) * u))
    (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * (C (N₀ : A) * u)))
  have e : algebraMap _ (localizationAwayInProof_12 P (C (N₀ : A) * u)) (Ideal.Quotient.mk (idealMvPolynomial_53 P) ((mvPolynomialInProof_1012 A s.N).det * (C (N₀ : A) * u)))
      = mvPolynomialLocalizationAway P _ (mvPolynomialInProof_1012 A s.N).det * ((N₀ : localizationAwayInProof_12 P (C (N₀ : A) * u)) * mvPolynomialLocalizationAway P _ u) := by
    rw [← RingHom.comp_apply, ← mvPolynomialLocalizationAway, map_mul (mvPolynomialLocalizationAway P _), map_mul (mvPolynomialLocalizationAway P _),
      map_natCast (C : A →+* mvPolynomialInProof_835 A s.N) N₀, map_natCast (mvPolynomialLocalizationAway P _) N₀]
  rw [e] at hu
  have hN' : IsUnit (N₀ : localizationAwayInProof_12 P (C (N₀ : A) * u)) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu)
  rw [RingHom.smooth_def]
  refine ⟨localizationAwayFormallySmooth hW P hok _ ?_ ?_, localizationAwayFinitePresentation P _⟩
  · refine isUnit_of_dvd_unit ?_ hN'
    have := Nat.cast_dvd_cast (α := localizationAwayInProof_12 P (C (N₀ : A) * u)) h2
    simpa using this
  · have algebraMapIdentity_6 : isKillingDistinct s.L (localizationAwayInProof_12 P (C (N₀ : A) * u)) = (Int.castRingHom _).mapMatrix (isKillingDistinct s.L ℤ) := by
      ext i j; simp [isKillingDistinct]
    rw [algebraMapIdentity_6, ← RingHom.map_det]
    refine isUnit_of_dvd_unit ?_ hN'
    have := map_dvd (Int.castRingHom (localizationAwayInProof_12 P (C (N₀ : A) * u))) hN
    simpa using this

end

theorem rEqZero_9 {R : Type} [CommRing R] [IsReduced R] [hft : Algebra.FiniteType ℤ R]
    (htf : ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0) (r : R) (h : ∀ y : R →+* ℂ, y r = 0) : r = 0 := by
  classical
  by_contra hr
  let M : Submonoid R := Submonoid.powers r ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom R)
  have h0 : (0 : R) ∉ M := by
    intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := Submonoid.mem_sup.mp hm
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨n, hn, rfl⟩ := hb
    have e : ((n : ℤ) : R) * r ^ k = 0 := by rw [mul_comm]; simpa using hab
    exact hr (IsNilpotent.eq_zero ⟨k, htf n _ (nonZeroDivisors.ne_zero hn) e⟩)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap R T 0 = algebraMap R T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : R →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap R T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap R T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : R) : R) ∈ M := fun n hn =>
    Submonoid.mem_sup_right ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hn0Impl
    have hu := hunit _ (hint n (by exact_mod_cast hn0Impl))
    have : y₀ ((n : ℤ) : R) = 0 := by simpa using hn
    exact hu.ne_zero this
  have hr' : IsUnit (y₀ r) := hunit r (Submonoid.mem_sup_left (Submonoid.mem_powers r))
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨insert (y₀ r)⁻¹ (s.image y₀), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(insert (y₀ r)⁻¹ (s.image y₀)) : Set (T ⧸ m))
    have hR : ∀ a : R, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    have hinv : (y₀ r)⁻¹ ∈ S := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨b, hb, c, hc, rfl⟩ := Submonoid.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := hb
    obtain ⟨n, hn, rfl⟩ := hc
    have hn0Impl : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have hynImpl : y₀ ((n : ℤ) : R) = ((n : ℚ) : T ⧸ m) := by simp
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) =
        y₀ a * ((y₀ r)⁻¹) ^ k * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      have hu2 : y₀ (r ^ k * Int.castRingHom R n) ≠ 0 := (hunit _ hx).ne_zero
      have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) *
          y₀ (r ^ k * Int.castRingHom R n) = y₀ a := by
        show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap R T _) = Ideal.Quotient.mk m (algebraMap R T a)
        rw [← map_mul]
        congr 1
        exact IsLocalization.mk'_spec T a ⟨_, hx⟩
      have hyr : y₀ r ≠ 0 := hr'.ne_zero
      have hNatDegreeNeCastNeZero : ((n : ℤ) : T ⧸ m) ≠ 0 := by
        have := (hunit _ (hint n hn0Impl)).ne_zero
        simpa using this
      rw [← key]
      simp only [map_mul, map_pow, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast]
      field_simp
      rw [map_intCast, one_div, inv_pow]
      field_simp
    rw [e]
    exact S.mul_mem (S.mul_mem (hR a) (S.pow_mem hinv k)) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have := h ((ι : T ⧸ m →+* ℂ).comp y₀)
  rw [RingHom.comp_apply] at this
  exact (hr'.map (ι : T ⧸ m →+* ℂ)).ne_zero this

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : DepTauCardDepData} {n N : ℕ}

def mvPolynomialInProof_824 (g : FlipCondition N B) : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B :=
  eval₂Hom (C : B →+* MvPolynomial (Fin N) B) (g.map C *ᵥ X)

theorem mvPolynomialIdentity_434 (a b : FlipCondition N B) (F : MvPolynomial (Fin N) B) :
    mvPolynomialInProof_824 b (mvPolynomialInProof_824 a F) = mvPolynomialInProof_824 (a * b) F := by
  have : (mvPolynomialInProof_824 b).comp (mvPolynomialInProof_824 a) = mvPolynomialInProof_824 (a * b) := by
    unfold mvPolynomialInProof_824
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact congrArg (fun f : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B => f F) this

theorem mvPolynomialEqF_5 (F : MvPolynomial (Fin N) B) : mvPolynomialInProof_824 (1 : FlipCondition N B) F = F := by
  unfold mvPolynomialInProof_824
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  have : eval₂Hom (C : B →+* MvPolynomial (Fin N) B) X = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  rw [this]; rfl

theorem castRingHomEqMvPolynomial (g : FlipCondition N B) (Q : MvPolynomial (Fin N) ℤ) :
    constantCoeffEqAdd (Int.castRingHom B) g Q = mvPolynomialInProof_824 g (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold constantCoeffEqAdd mvPolynomialInProof_824
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem mvPolynomialEqCastRingHom_3 (g : FlipCondition N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (constantCoeffEqAdd (Int.castRingHom B) g Q) = constantCoeffEqAdd (Int.castRingHom B') (g.map ψ) Q := by
  unfold constantCoeffEqAdd
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem mvPolynomialIdentity_683 (g : FlipCondition N B) (F : MvPolynomial (Fin N) B) (ψ : B →+* B') :
    MvPolynomial.map ψ (mvPolynomialInProof_824 g F) = mvPolynomialInProof_824 (g.map ψ) (MvPolynomial.map ψ F) := by
  unfold mvPolynomialInProof_824
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    MvPolynomial.map_comp_C]
  congr 1
  funext i; simp [mulVec, dotProduct, map_sum]

theorem isUnitDetEq_2 (g : FlipCondition N B) (hg : IsUnit g) (ψ : B →+* B') : (g⁻¹).map ψ = (g.map ψ)⁻¹ := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero ψ) (map_one ψ)]

variable (P : RangeIsAlgClosedCondition A s.N n)

def mvPolynomialInProof_467 (φ : A →+* B) (g : FlipCondition s.N B) (Q : MvPolynomial (Fin s.N) ℤ) : MvPolynomial (Fin s.N) B :=
  mvPolynomialInProof_824 g⁻¹ (MvPolynomial.map φ (P.τ Q)) - MvPolynomial.map (Int.castRingHom B) Q

theorem mvPolynomialIdentity_230 (φ : A →+* B) (g : FlipCondition s.N B) (hg : IsUnit g) (Q) (ψ : B →+* B') :
    MvPolynomial.map ψ (mvPolynomialInProof_467 P φ g Q) = mvPolynomialInProof_467 P (ψ.comp φ) (g.map ψ) Q := by
  rw [mvPolynomialInProof_467, mvPolynomialInProof_467, map_sub, mvPolynomialIdentity_683, isUnitDetEq_2 g hg, MvPolynomial.map_map, MvPolynomial.map_map,
    show ψ.comp (Int.castRingHom B) = Int.castRingHom B' from RingHom.ext_int _ _]

theorem mvPolynomialIffCastRingHom {φ : A →+* B} {g : FlipCondition s.N B} (hg : IsUnit g) {Q : MvPolynomial (Fin s.N) ℤ} :
    mvPolynomialInProof_467 P φ g Q = 0 ↔ constantCoeffEqAdd (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q) := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  rw [mvPolynomialInProof_467, sub_eq_zero, castRingHomEqMvPolynomial]
  constructor
  · intro h
    rw [← h, mvPolynomialIdentity_434, nonsing_inv_mul _ hd, mvPolynomialEqF_5]
  · intro h
    rw [← h, mvPolynomialIdentity_434, mul_nonsing_inv _ hd, mvPolynomialEqF_5]

theorem isUnitEqMul_6 {φ : A →+* B} {g g' : FlipCondition s.N B} (hg : matrixSubmoduleZMod P φ g) (hg' : matrixSubmoduleZMod P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_⟩
  set v := g'⁻¹ *ᵥ y with hvImpl
  have hy : y = g' *ᵥ v := by rw [hvImpl, mulVec_mulVec, e2, one_mulVec]
  have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
    rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
  rw [k', ← mulVec_mulVec, ← hvImpl]
  calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
    _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]

theorem castRingHomEqMvPolynomial_3 (a b : FlipCondition N B) (Q : MvPolynomial (Fin N) ℤ) :
    constantCoeffEqAdd (Int.castRingHom B) (a * b) Q = mvPolynomialInProof_824 b (constantCoeffEqAdd (Int.castRingHom B) a Q) := by
  rw [castRingHomEqMvPolynomial, castRingHomEqMvPolynomial, mvPolynomialIdentity_434]

def mvPolynomialInProof_482 (δ : FlipCondition N ℚ) (Q : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℚ :=
  constantCoeffEqAdd (Int.castRingHom ℚ) δ Q - MvPolynomial.map (Int.castRingHom ℚ) Q

theorem mvPolynomialIdentity_314 {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (hL : s.L = H.L)
    (hinv : IsAlgebraicInlIdentityCondition H 𝒬) (S : Finset (FlipCondition s.N ℚ))
    (hS : ∀ g, PureShimura.Lie.IsUnitCondition H.L g → ∃ δ ∈ S, ∃ k ∈ ChevalleyGroups.G H ⊤ ⊤, g = k * matrixInProof_3.idealEqFinrank δ)
    (ε : A →+* ℂ) (g : FlipCondition s.N ℂ) (hg : matrixSubmoduleZMod P ε g) (hε : ∃ g', subsemiringDep P 𝒬 ε g') :
    ∃ δ ∈ S, ∀ Q ∈ 𝒬, mvPolynomialInProof_467 P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (mvPolynomialInProof_482 δ Q) := by
  obtain ⟨g', hg'⟩ := hε
  obtain ⟨⟨c, hc⟩, -, -⟩ := hinv
  have hSubalgebraIdentity_58 : ChevalleyGroups.SubringLamCondition c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos c).ne')⟩
  obtain ⟨hu, ha⟩ := isUnitEqMul_6 P hg'.1 hg
  obtain ⟨δ, hδ, k, hk, hak⟩ := hS (g' * g⁻¹) ⟨hu, by rw [← hL]; exact ha⟩
  obtain ⟨-, hLogIdentity_18⟩ := (hc ℂ hSubalgebraIdentity_58 k).1.1 hk
  refine ⟨δ, hδ, fun Q hQ => ?_⟩
  rw [mvPolynomialInProof_467, ← hg'.2 Q hQ, castRingHomEqMvPolynomial, mvPolynomialIdentity_434, ← castRingHomEqMvPolynomial, hak, castRingHomEqMvPolynomial_3, hLogIdentity_18 Q hQ, ← castRingHomEqMvPolynomial,
    mvPolynomialInProof_482, map_sub, mvPolynomialEqCastRingHom_3, MvPolynomial.map_map,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  rfl

theorem imageEqZero {R₁ : Type} [CommRing R₁] [IsReduced R₁] [Algebra.FiniteType ℤ R₁]
    (htf : ∀ (m : ℤ) (r : R₁), m ≠ 0 → (m : R₁) * r = 0 → r = 0) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ))
    (ι : A →+* R₁) (g : FlipCondition s.N R₁) (hg : IsUnit g) (S : Finset (FlipCondition s.N ℚ))
    (hvalImpl : ∀ y : R₁ →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬, mvPolynomialInProof_467 P (y.comp ι) (g.map y) Q =
      MvPolynomial.map (Rat.castHom ℂ) (mvPolynomialInProof_482 δ Q))
    (Q : MvPolynomial (Fin s.N) ℤ) (hQ : Q ∈ 𝒬) (m : Fin s.N →₀ ℕ) :
    ∏ v ∈ S.image (fun δ => (mvPolynomialInProof_482 δ Q).coeff m),
      ((v.den : R₁) * (mvPolynomialInProof_467 P ι g Q).coeff m - (v.num : R₁)) = 0 := by
  refine rEqZero_9 htf _ fun y => ?_
  obtain ⟨δ, hδ, hy⟩ := hvalImpl y
  have hc : y ((mvPolynomialInProof_467 P ι g Q).coeff m) = (((mvPolynomialInProof_482 δ Q).coeff m : ℚ) : ℂ) := by
    have e1 := congrArg (fun p => p.coeff m) (mvPolynomialIdentity_230 P ι g hg Q y)
    simp only [MvPolynomial.coeff_map] at e1
    rw [e1, hy Q hQ, MvPolynomial.coeff_map]
    all_goals simp
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ hδ) ?_
  rw [map_sub, map_mul, map_natCast, map_intCast, hc]
  have hd : (((mvPolynomialInProof_482 δ Q).coeff m).den : ℂ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  rw [Rat.cast_def]
  have h3 : (((mvPolynomialInProof_482 δ Q).coeff m).den : ℂ) * ((((mvPolynomialInProof_482 δ Q).coeff m).num : ℂ) / (((mvPolynomialInProof_482 δ Q).coeff m).den : ℂ)) =
      (((mvPolynomialInProof_482 δ Q).coeff m).num : ℂ) := by field_simp
  rw [h3, sub_self]

end

section
variable {A : Type} [CommRing A] {s : DepTauCardDepData}

theorem isReducedInProof_2 (hR : BaseConditionContainsSpecialLinear) [IsDomain A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) : IsReduced R := by
  letI := ι.toAlgebra
  exact hR A R hs

theorem finiteTypeInProof_6 [Algebra.FiniteType ℤ A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.FinitePresentation) :
    Algebra.FiniteType ℤ R := by
  letI := ι.toAlgebra
  haveI : Algebra.FinitePresentation A R := hs
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem rEqZero_8 [IsDomain A] [CharZero A] [IsNoetherianRing A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) :
    ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0 := by
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hs
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  intro m r hm h
  have hmAImpl : (m : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) hmAImpl
  apply hreg
  simp only [Algebra.smul_def, map_intCast, smul_zero, mul_zero]
  exact h

theorem subsemiringDepIdentity_2 (hW : IdealQuotientCondition_2) (hR : BaseConditionContainsSpecialLinear) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
    (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : RangeIsAlgClosedCondition A s.N s.m) (sh : submoduleInProof_7 s H μ 𝒬) (ok : P.SubringLamCondition) (hC : ∀ ε : A →+* ℂ, ∃ g, subsemiringDep P 𝒬 ε g) :
    ∃ (N₁ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : FlipCondition s.N R), 0 < N₁ ∧ ι.Smooth ∧ subsemiringDep P 𝒬 ι g₀ ∧
      ∀ (k : Type) [Field k] (x : A →+* k), (N₁ : k) ≠ 0 → ∀ g, subsemiringDep P 𝒬 x g →
        ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨hL, hstdImpl, -⟩ := sh.hasFDerivAtIdentity
  have hinv := sh.inv
  obtain ⟨-, ⟨S, hS⟩, -⟩ := sh.inv
  have hdk : (isKillingDistinct s.L ℤ).det ≠ 0 := by
    have h := hstdImpl.isKillingDistinct
    rw [← hL] at h
    intro h0; apply h
    have : isKillingDistinct s.L ℚ = (Int.castRingHom ℚ).mapMatrix (isKillingDistinct s.L ℤ) := by ext i j; simp [isKillingDistinct]
    rw [this, ← RingHom.map_det, h0, map_zero]
  set W : Finset ℚ := (𝒬 ×ˢ S).biUnion (fun p => (mvPolynomialInProof_482 p.2 p.1).coeffs) with hWdef
  set N₁ : ℕ := 2 * (isKillingDistinct s.L ℤ).det.natAbs * ∏ v ∈ W, v.num.natAbs with hN₁
  have hWne : ∀ v ∈ W, v ≠ 0 := fun v hvImpl => by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hvImpl
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hp
    exact MvPolynomial.mem_support_iff.mp hm
  have hMulPosIdentity_12 : 0 < N₁ := Nat.mul_pos (Nat.mul_pos two_pos (Int.natAbs_pos.mpr hdk))
    (Finset.prod_pos fun v hvImpl => Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (hWne v hvImpl)))
  have hDetEqBy_2 : (isKillingDistinct s.L ℤ).det ∣ (N₁ : ℤ) := by
    rw [hN₁]; push_cast
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by simp : (isKillingDistinct s.L ℤ).det ∣ |(isKillingDistinct s.L ℤ).det|) _) _
  have coreInProof_93 : 2 ∣ N₁ := by rw [hN₁, mul_assoc]; exact Dvd.intro _ rfl
  have hAway := localizationAwaySmooth hW P ok 1 N₁ hDetEqBy_2 coreInProof_93
  haveI : IsReduced (localizationAwayInProof_12 P (C (N₁ : A) * 1)) := isReducedInProof_2 hR _ hAway
  have hValueEqZero_30 := finiteTypeInProof_6 _ (RingHom.smooth_def.mp hAway).2
  haveI : Algebra.FiniteType ℤ (localizationAwayInProof_12 P (C (N₁ : A) * 1)) := by
    convert hValueEqZero_30
    exact Subsingleton.elim _ _
  have htf := rEqZero_8 _ hAway
  have hg₁ : IsUnit (localizationAwayInProof_4 P (C (N₁ : A) * 1)) := (localizationAwayInProof_3 P _).1
  have hvalImpl : ∀ y : localizationAwayInProof_12 P (C (N₁ : A) * 1) →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬,
      mvPolynomialInProof_467 P (y.comp (localizationAwayInProof_6 P _)) ((localizationAwayInProof_4 P _).map y) Q = MvPolynomial.map (Rat.castHom ℂ) (mvPolynomialInProof_482 δ Q) :=
    fun y => mvPolynomialIdentity_314 P H 𝒬 hL hinv S hS _ _ (continuousMatrixRingHom P (localizationAwayInProof_3 P _) y) (hC _)
  have hF := imageEqZero P htf 𝒬 (localizationAwayInProof_6 P _) (localizationAwayInProof_4 P _) hg₁ S hvalImpl
  set R₁ := localizationAwayInProof_12 P (C (N₁ : A) * 1) with hR₁
  set ι₁ := localizationAwayInProof_6 P (C (N₁ : A) * 1) with hι₁
  set g₁ := localizationAwayInProof_4 P (C (N₁ : A) * 1) with hHgg_3
  set U : R₁ := ∏ Q ∈ 𝒬, ∏ m ∈ (mvPolynomialInProof_467 P ι₁ g₁ Q).support,
    ∏ v ∈ (S.image (fun δ => (mvPolynomialInProof_482 δ Q).coeff m)).erase 0, ((v.den : R₁) * (mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m - (v.num : R₁))
    with hUdef
  have hU : IsUnit (algebraMap R₁ (Localization.Away U) U) := IsLocalization.Away.algebraMap_isUnit U
  have hdivImpl : ∀ Q ∈ 𝒬, ∀ m ∈ (mvPolynomialInProof_467 P ι₁ g₁ Q).support, IsUnit (algebraMap R₁ (Localization.Away U)
      (∏ v ∈ (S.image (fun δ => (mvPolynomialInProof_482 δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m - (v.num : R₁)))) := fun Q hQ m hm =>
    isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem (fun m => ∏ v ∈ (S.image (fun δ => (mvPolynomialInProof_482 δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m - (v.num : R₁))) hm).trans
      (Finset.dvd_prod_of_mem (fun Q => ∏ m ∈ (mvPolynomialInProof_467 P ι₁ g₁ Q).support,
        ∏ v ∈ (S.image (fun δ => (mvPolynomialInProof_482 δ Q).coeff m)).erase 0,
          ((v.den : R₁) * (mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m - (v.num : R₁))) hQ))) hU
  have hc0 : ∀ Q ∈ 𝒬, ∀ m, algebraMap R₁ (Localization.Away U) ((mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    by_cases hm : m ∈ (mvPolynomialInProof_467 P ι₁ g₁ Q).support
    · have hAevalEqDerivation := hF Q hQ m
      have hu := hdivImpl Q hQ m hm
      by_cases h0 : (0 : ℚ) ∈ S.image (fun δ => (mvPolynomialInProof_482 δ Q).coeff m)
      · rw [← Finset.mul_prod_erase _ _ h0] at hAevalEqDerivation
        have e0 : (((0 : ℚ).den : R₁) * (mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m - ((0 : ℚ).num : R₁)) =
            (mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m := by simp
        rw [e0] at hAevalEqDerivation
        have := congrArg (algebraMap R₁ (Localization.Away U)) hAevalEqDerivation
        rw [map_mul (algebraMap R₁ (Localization.Away U)), map_zero (algebraMap R₁ (Localization.Away U))] at this
        exact hu.mul_left_eq_zero.mp this
      · rw [Finset.erase_eq_of_notMem h0] at hu
        have := congrArg (algebraMap R₁ (Localization.Away U)) hAevalEqDerivation
        rw [map_zero (algebraMap R₁ (Localization.Away U))] at this
        rw [this] at hu
        haveI : Subsingleton (Localization.Away U) := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
        exact Subsingleton.elim _ _
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero (algebraMap R₁ (Localization.Away U))]
  have hIsUnitEqRingHom : IsUnit (g₁.map (algebraMap R₁ (Localization.Away U))) := hg₁.map (RingHom.mapMatrix _)
  have hSubsemiringDepEqBy : subsemiringDep P 𝒬 ((algebraMap R₁ (Localization.Away U)).comp ι₁) (g₁.map (algebraMap R₁ (Localization.Away U))) := by
    refine ⟨continuousMatrixRingHom P (localizationAwayInProof_3 P _) _, fun Q hQ => ?_⟩
    rw [← mvPolynomialIffCastRingHom P hIsUnitEqRingHom, ← mvPolynomialIdentity_230 P ι₁ g₁ hg₁ Q]
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact hc0 Q hQ m
  have hAlgebraMapIdentity_258 : ((algebraMap R₁ (Localization.Away U)).comp ι₁).Smooth :=
    RingHom.Smooth.comp hAway ((RingHom.smooth_algebraMap (R := R₁) (S := Localization.Away U)).mpr
      (Algebra.Smooth.of_isLocalization_Away U))
  refine ⟨N₁, Localization.Away U, inferInstance, (algebraMap R₁ (Localization.Away U)).comp ι₁,
    g₁.map (algebraMap R₁ (Localization.Away U)), hMulPosIdentity_12, hAlgebraMapIdentity_258, hSubsemiringDepEqBy, ?_⟩
  intro k _ x hN g hg
  have hw : IsUnit (MvPolynomial.eval₂Hom x (fun ijImpl : Fin s.N × Fin s.N => g ijImpl.1 ijImpl.2) (C (N₁ : A) * 1)) := by
    have e : MvPolynomial.eval₂Hom x (fun ijImpl : Fin s.N × Fin s.N => g ijImpl.1 ijImpl.2) (C (N₁ : A) * 1) = (N₁ : k) := by
      simp
    rw [e]
    exact isUnit_iff_ne_zero.mpr hN
  obtain ⟨y₁, ⟨hy1, hy2⟩, hyuImpl⟩ := localizationAwayIdentity P _ x g hg.1 hw
  have hValueNonneg_26 : ∀ Q ∈ 𝒬, ∀ m, y₁ ((mvPolynomialInProof_467 P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    have e1 := congrArg (fun p => p.coeff m) (mvPolynomialIdentity_230 P ι₁ g₁ hg₁ Q y₁)
    simp only [MvPolynomial.coeff_map] at e1
    have e2 : y₁.comp ι₁ = x := hy1
    have e3Impl : g₁.map y₁ = g := hy2
    rw [e1, e2, e3Impl, (mvPolynomialIffCastRingHom P hg.1.1).mpr (hg.2 Q hQ)]
    all_goals simp
  have hyU : IsUnit (y₁ U) := by
    rw [isUnit_iff_ne_zero, hUdef, map_prod y₁, Finset.prod_ne_zero_iff]
    intro Q hQ
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro m hm
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro v hvImpl
    rw [map_sub y₁, map_mul y₁, map_natCast y₁, map_intCast y₁, hValueNonneg_26 Q hQ m, mul_zero, zero_sub, neg_ne_zero]
    obtain ⟨hv0Impl, submoduleMatrix_217⟩ := Finset.mem_erase.mp hvImpl
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp submoduleMatrix_217
    have hvW : (mvPolynomialInProof_482 δ Q).coeff m ∈ W :=
      Finset.mem_biUnion.mpr ⟨(Q, δ), Finset.mem_product.mpr ⟨hQ, hδ⟩, MvPolynomial.coeff_mem_coeffs _ hv0Impl⟩
    intro h0
    apply hN
    have hd : ((mvPolynomialInProof_482 δ Q).coeff m).num.natAbs ∣ N₁ := by
      rw [hN₁]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hvW) _
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul]
    have : ((((mvPolynomialInProof_482 δ Q).coeff m).num.natAbs : ℕ) : k) = 0 := by
      rw [← Int.cast_natCast]
      rcases Int.natAbs_eq ((mvPolynomialInProof_482 δ Q).coeff m).num with e | e
      · rw [← e]; exact h0
      · rw [show ((((mvPolynomialInProof_482 δ Q).coeff m).num.natAbs : ℕ) : ℤ) = -((mvPolynomialInProof_482 δ Q).coeff m).num by omega, Int.cast_neg, h0,
          neg_zero]
    rw [this, zero_mul]
  have hy₂ : (IsLocalization.Away.lift U hyU).comp (algebraMap R₁ (Localization.Away U)) = y₁ :=
    IsLocalization.Away.lift_comp U hyU
  refine ⟨IsLocalization.Away.lift U hyU, ⟨?_, ?_⟩, fun y ⟨h1, h2⟩ => ?_⟩
  · rw [← RingHom.comp_assoc, hy₂, hy1]
  · rw [Matrix.map_map, ← RingHom.coe_comp, hy₂, hy2]
  · apply IsLocalization.ringHom_ext (Submonoid.powers U)
    rw [hy₂]
    refine hyuImpl _ ⟨?_, ?_⟩
    · rw [RingHom.comp_assoc]; exact h1
    · rw [RingHom.coe_comp, ← Matrix.map_map]; exact h2

end

theorem subsemiringDep_22 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : DepTauCardDepData} {n : ℕ} {P : RangeIsAlgClosedCondition A s.N n}
    {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : FlipCondition s.N B}
    (h : subsemiringDep P 𝒬 φ g) (ψ : B →+* B') : subsemiringDep P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨continuousMatrixRingHom P h.1 ψ, fun Q hQ => ?_⟩
  rw [← mvPolynomialEqCastRingHom_3, h.2 Q hQ, MvPolynomial.map_map]

theorem jLeRingHom_3 {A : Type} [CommRing A] [IsDomain A] [CharZero A] [hft : Algebra.FiniteType ℤ A] (J : Ideal A)
    (hJImpl : ∀ n : ℤ, n ≠ 0 → (n : A) ∉ J) : ∃ ε : A →+* ℂ, J ≤ RingHom.ker ε := by
  classical
  let M : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  let T := Localization M
  have hprop : J.map (algebraMap A T) ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ J.map (algebraMap A T) := htop ▸ Submodule.mem_top
    obtain ⟨⟨j, t⟩, hjtImpl⟩ := (IsLocalization.mem_map_algebraMap_iff M T).mp h1
    rw [one_mul] at hjtImpl
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp hjtImpl
    obtain ⟨n, hn, hnt⟩ := Submonoid.mem_map.mp t.2
    obtain ⟨n', hn', hnc⟩ := Submonoid.mem_map.mp c.2
    have hc0 : (c : A) ≠ 0 := by
      rw [← hnc]; exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn')
    have htjImpl : (t : A) = j := mul_left_cancel₀ hc0 hc
    apply hJImpl n (nonZeroDivisors.ne_zero hn)
    have e : ((n : ℤ) : A) = j := by rw [← htjImpl, ← hnt]; rfl
    rw [e]; exact j.2
  obtain ⟨m, hm, hJLeIsLocalRing⟩ := Ideal.exists_le_maximal _ hprop
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : A →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap A T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap A T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : A) : A) ∈ M := fun n hn =>
    Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hn0Impl
    have hu := hunit _ (hint n (by exact_mod_cast hn0Impl))
    have : y₀ ((n : ℤ) : A) = 0 := by simpa using hn
    exact hu.ne_zero this
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨s.image y₀, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(s.image y₀) : Set (T ⧸ m))
    have hR : ∀ a : A, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set A) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hx
    have hn0Impl : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) *
        y₀ (Int.castRingHom A n) = y₀ a := by
      show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap A T _) = Ideal.Quotient.mk m (algebraMap A T a)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T a ⟨_, hx⟩
    have hNatDegreeNeCastNeZero : ((n : ℤ) : T ⧸ m) ≠ 0 := by
      have := (hunit _ (hint n hn0Impl)).ne_zero
      simpa using this
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) =
        y₀ a * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      rw [← key]
      simp only [map_mul, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast, map_intCast]
      field_simp
    rw [e]
    exact S.mul_mem (hR a) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ m →+* ℂ).comp y₀, fun j hj => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply]
  have : y₀ j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hJLeIsLocalRing (Ideal.mem_map_of_mem _ hj))
  rw [this, map_zero]

def IsAlgClosedFiniteTypeCondition : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] [IsAlgClosed k] [Algebra A R],
  Algebra.FiniteType A R → ∀ (x : A →+* k) (q : Ideal R), q.IsPrime → q.comap (algebraMap A R) = RingHom.ker x →
    ∃ y : R →+* k, y.comp (algebraMap A R) = x

theorem haveIIsNoetherianRing (hW : IdealQuotientCondition_2) (hR : BaseConditionContainsSpecialLinear) (hP : IsAlgClosedFiniteTypeCondition) : TorsionPointsIsOfFinAddOrder := by
  intro s l H μ 𝒬 A _ _ _ _ P sh ok hC
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N₁, R, _, ι, g₀, hN₁, hsmImpl, hiso, huniq⟩ := subsemiringDepIdentity_2 hW hR H μ 𝒬 P sh ok hC
  have hlift : ∀ ε : A →+* ℂ, ∃ y : R →+* ℂ, y.comp ι = ε := fun ε => by
    obtain ⟨g, hg⟩ := hC ε
    obtain ⟨y, ⟨h1, -⟩, -⟩ := huniq ℂ ε (by exact_mod_cast hN₁.ne') g hg
    exact ⟨y, h1⟩
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hsmImpl
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap A R)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  set Z := (Set.range (PrimeSpectrum.comap (algebraMap A R)))ᶜ with spaceInProof_38
  have hZImpl : IsClosed Z := hopen.isOpen_range.isClosed_compl
  set J := PrimeSpectrum.vanishingIdeal Z with hJdef
  have dependsOnInProof_16 : PrimeSpectrum.zeroLocus (J : Set A) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZImpl.closure_eq]
  have hJImpl : ∃ n : ℤ, n ≠ 0 ∧ (n : A) ∈ J := by
    by_contra hNeInProof
    push_neg at hNeInProof
    obtain ⟨ε, hε⟩ := jLeRingHom_3 J hNeInProof
    obtain ⟨y, hy⟩ := hlift ε
    have hmem : (⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩ : PrimeSpectrum A) ∈ Z := by
      rw [← dependsOnInProof_16, PrimeSpectrum.mem_zeroLocus]; exact hε
    apply hmem
    refine ⟨⟨RingHom.ker y, RingHom.ker_isPrime y⟩, ?_⟩
    ext a
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, RingHom.algebraMap_toAlgebra]
    rw [← hy, RingHom.comp_apply]
  obtain ⟨M₀, hOneBound_23, hAway_13⟩ := hJImpl
  refine ⟨N₁ * M₀.natAbs, R, inferInstance, ι, g₀, Nat.mul_pos hN₁ (Int.natAbs_pos.mpr hOneBound_23), hsmImpl, hiso, ?_⟩
  intro k _ x hN
  have hN1 : (N₁ : k) ≠ 0 := fun h => hN (by rw [Nat.cast_mul, h, zero_mul])
  have hM : (M₀ : k) ≠ 0 := by
    intro h
    apply hN
    rw [Nat.cast_mul, ← Int.cast_natCast (M₀.natAbs)]
    rcases Int.natAbs_eq M₀ with e | e
    · rw [← e, h, mul_zero]
    · rw [show ((M₀.natAbs : ℕ) : ℤ) = -M₀ by omega, Int.cast_neg, h, neg_zero, mul_zero]
  refine ⟨fun hac => ?_, fun g hg => huniq k x hN1 g hg⟩
  have hp : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A) ∉ Z := by
    rw [← dependsOnInProof_16, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    have := hsub hAway_13
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_intCast] at this
    exact hM this
  obtain ⟨q, hq⟩ := not_not.mp hp
  have hq' : q.asIdeal.comap (algebraMap A R) = RingHom.ker x := by
    have := congrArg PrimeSpectrum.asIdeal hq
    simpa using this
  obtain ⟨y, hy⟩ := hP A R k inferInstance x q.asIdeal q.2 hq'
  refine ⟨g₀.map y, ?_⟩
  have hy' : y.comp ι = x := hy
  rw [← hy']
  exact subsemiringDep_22 hiso y

theorem haveIRingHom : IsAlgClosedFiniteTypeCondition := by
  intro A R k _ _ _ _ _ hft x q hq evalDerivative_2
  classical
  haveI := hq
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  let π : A →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap A R)
  have hπ : ∀ a, π a = 0 ↔ x a = 0 := fun a => by
    rw [← RingHom.mem_ker (f := x), ← evalDerivative_2, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  let M : Submonoid (R ⧸ q) := (RingHom.ker x).primeCompl.map π
  have h0 : (0 : R ⧸ q) ∉ M := by
    intro hm
    obtain ⟨a, ha, h⟩ := Submonoid.mem_map.mp hm
    exact ha ((hπ a).mp h)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap (R ⧸ q) T 0 = algebraMap (R ⧸ q) T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨n, hn⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ n) := Ideal.Quotient.field n
  let y₀ : R ⧸ q →+* T ⧸ n := (Ideal.Quotient.mk n).comp (algebraMap (R ⧸ q) T)
  have hunit : ∀ z ∈ M, IsUnit (y₀ z) := fun z hz => by
    show IsUnit ((Ideal.Quotient.mk n) (algebraMap (R ⧸ q) T z))
    exact (IsLocalization.map_units T (⟨z, hz⟩ : M)).map (Ideal.Quotient.mk n)
  let e : A ⧸ RingHom.ker x →+* T ⧸ n := Ideal.Quotient.lift (RingHom.ker x) (y₀.comp π) (fun a ha => by
    have : π a = 0 := (hπ a).mpr (RingHom.mem_ker.mp ha)
    simp [this])
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    by_contra hNeInProof
    have ha : a ∉ RingHom.ker x := fun h => hNeInProof (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hu := hunit (π a) (Submonoid.mem_map.mpr ⟨a, ha, rfl⟩)
    exact hu.ne_zero hz
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := (IsFractionRing.lift he).toAlgebra
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) k := (IsFractionRing.lift (RingHom.kerLift_injective x)).toAlgebra
  have hE0 : ∀ a, y₀ (π a) = algebraMap (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
      (algebraMap (A ⧸ RingHom.ker x) (FractionRing (A ⧸ RingHom.ker x)) (Ideal.Quotient.mk _ a)) := fun a => by
    rw [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    refine ⟨⟨s.image (y₀.comp (Ideal.Quotient.mk q)), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin (FractionRing (A ⧸ RingHom.ker x))
      (↑(s.image (y₀.comp (Ideal.Quotient.mk q))) : Set (T ⧸ n))
    have hE : ∀ a : A, y₀ (π a) ∈ S := fun a => by rw [hE0]; exact S.algebraMap_mem _
    have hR : ∀ r : R, y₀ (Ideal.Quotient.mk q r) ∈ S := by
      intro r
      have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
      induction hr using Algebra.adjoin_induction with
      | mem r hr => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
      | algebraMap a => exact hE a
      | add r t _ _ hr ht => simpa using S.add_mem hr ht
      | mul r t _ _ hr ht => simpa using S.mul_mem hr ht
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨d, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hu := hunit m hm
    have key : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) * y₀ m =
        y₀ (Ideal.Quotient.mk q r) := by
      show Ideal.Quotient.mk n _ * Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _) =
        Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T _ ⟨m, hm⟩
    have hinv : (y₀ m)⁻¹ ∈ S := by
      obtain ⟨a, -, rfl⟩ := Submonoid.mem_map.mp hm
      rw [hE0, ← map_inv₀]
      exact S.algebraMap_mem _
    have e2 : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) =
        y₀ (Ideal.Quotient.mk q r) * (y₀ m)⁻¹ := by
      rw [← key, mul_assoc, mul_inv_cancel₀ hu.ne_zero, mul_one]
    rw [e2]
    exact S.mul_mem (hR r) hinv
  haveI : Module.Finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Algebra.IsAlgebraic (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    Algebra.IsAlgebraic.of_finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Module.IsTorsionFree (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    first
      | exact DivisionSemiring.to_moduleIsTorsionFree
      | exact Module.DivisionSemiring.to_moduleIsTorsionFree
      | exact (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
      | exact (Algebra.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
  let ι : T ⧸ n →ₐ[FractionRing (A ⧸ RingHom.ker x)] k := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ n →+* k).comp (y₀.comp (Ideal.Quotient.mk q)), ?_⟩
  ext a
  show ι (y₀ (π a)) = x a
  rw [hE0, ι.commutes, RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
  rfl

theorem subringInProof_243 (hW : IdealQuotientCondition_2) (hR : BaseConditionContainsSpecialLinear) : TorsionPointsIsOfFinAddOrder := haveIIsNoetherianRing hW hR haveIRingHom

end PureShimura.IntegralLieConnections
