module
public import P.ThetaIntegralModels.ThetaFunctionCharts.IdealEqTop
public import P.ThetaIntegralModels.GenericSmoothness.ExistsIsUnitAlgebraMap
public import Mathlib.RingTheory.Smooth.Basic
import P.ThetaIntegralModels.ThetaFunctionCharts.DerivationFractionRing

@[expose] public section

noncomputable section

namespace Arithmetic.CharZeroOpensCondition

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {B' : Type} [CommRing B'] [Algebra B B'] [Algebra B' K] [IsScalarTower B B' K]

theorem tMemChart (y : ι → K) (c : ι) {t : K} (ht : t ∈ chartImpl B y c) : t ∈ chartImpl B' y c := by
  unfold chartImpl at ht ⊢
  have h : Algebra.adjoin B (Set.range fun a => y a / y c) ≤
      (Algebra.adjoin B' (Set.range fun a => y a / y c)).restrictScalars B :=
    Algebra.adjoin_le (by rw [Subalgebra.coe_restrictScalars]; exact Algebra.subset_adjoin)
  exact h ht

theorem tMemIteratedPreimage (y : ι → K) (m : ℕ) {t : K} (ht : t ∈ iteratedPreimage B y m) : t ∈ iteratedPreimage B' y m := by
  unfold iteratedPreimage at ht ⊢
  rw [Submodule.span_pow] at ht ⊢
  exact Submodule.span_le_restrictScalars B B' _ ht

theorem chartMembership_13 (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι) {t : K}
    (ht : t ∈ chartImpl B' y c) : ∃ s ∈ S, s • t ∈ chartImpl B y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, S.one_mem, by rw [one_smul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj S r
    refine ⟨s, s.2, ?_⟩
    have e : (s : B) • algebraMap B' K r = algebraMap B K a := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply B B' K, IsScalarTower.algebraMap_apply B B' K a,
        ← map_mul, ← h, mul_comm]
    rw [e]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨s', hs', hy⟩ := hy
    refine ⟨s * s', S.mul_mem hs hs', ?_⟩
    have e1 : (s * s') • x = s' • (s • x) := by rw [mul_comm, mul_smul]
    have e2 : (s * s') • y = s • (s' • y) := by rw [mul_smul]
    rw [smul_add, e1, e2]
    exact add_mem (Subalgebra.smul_mem _ hx _) (Subalgebra.smul_mem _ hy _)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨s', hs', hy⟩ := hy
    refine ⟨s * s', S.mul_mem hs hs', ?_⟩
    have e : (s * s') • (x * y) = (s • x) * (s' • y) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [e]
    exact mul_mem hx hy

theorem iteratedPreimageMembership (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (m : ℕ) {t : K}
    (ht : t ∈ iteratedPreimage B' y m) : ∃ s ∈ S, s • t ∈ iteratedPreimage B y m := by
  unfold iteratedPreimage at ht ⊢
  rw [Submodule.span_pow] at ht ⊢
  induction ht using Submodule.span_induction with
  | mem x hx => exact ⟨1, S.one_mem, by rw [one_smul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨1, S.one_mem, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨s', hs', hy⟩ := hy
    refine ⟨s * s', S.mul_mem hs hs', ?_⟩
    have e1 : (s * s') • x = s' • (s • x) := by rw [mul_comm, mul_smul]
    have e2 : (s * s') • y = s • (s' • y) := by rw [mul_smul]
    rw [smul_add, e1, e2]
    exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
  | smul r x _ hx =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨⟨a, u⟩, h⟩ := IsLocalization.surj S r
    refine ⟨u * s, S.mul_mem u.2 hs, ?_⟩
    have e : ((u : B) * s) • (r • x) = a • (s • x) := by
      simp only [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply B B' K]
      rw [← h, map_mul]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ hx

def toFunMapOne_17 (A : Subalgebra B K) (A' : Subalgebra B' K) (h : ∀ t ∈ A, t ∈ A') : A →ₐ[B] A' where
  toFun t := ⟨t, h t t.2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' r := Subtype.ext (by simp [IsScalarTower.algebraMap_apply B B' K])

@[simp]
theorem tIdentity_31 (A : Subalgebra B K) (A' : Subalgebra B' K) (h : ∀ t ∈ A, t ∈ A') (t : A) :
    (toFunMapOne_17 A A' h t : K) = t :=
  rfl

variable (B B') in
def chartInProof (y : ι → K) (c : ι) : chartImpl B y c →ₐ[B] chartImpl B' y c :=
  toFunMapOne_17 _ _ fun _ => tMemChart y c

@[simp]
theorem chartEqT (y : ι → K) (c : ι) (t : chartImpl B y c) : (chartInProof B B' y c t : K) = t :=
  tIdentity_31 _ _ _ t

theorem isLocalizationAlgebraMapSubmonoid_2 (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι)
    [Algebra (chartImpl B y c) (chartImpl B' y c)] (hmapImpl : ∀ t, (algebraMap (chartImpl B y c) (chartImpl B' y c) t : K) = t) :
    IsLocalization (Algebra.algebraMapSubmonoid (chartImpl B y c) S) (chartImpl B' y c) := by
  refine (isLocalization_iff _ _).2 ⟨?_, fun t => ?_, fun {a b} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, s, hs, rfl⟩
    have e : algebraMap (chartImpl B y c) (chartImpl B' y c) (algebraMap B (chartImpl B y c) s) =
        algebraMap B' (chartImpl B' y c) (algebraMap B B' s) := by
      apply Subtype.ext
      rw [hmapImpl]
      exact IsScalarTower.algebraMap_apply B B' K s
    rw [e]
    exact (IsLocalization.map_units B' (⟨s, hs⟩ : S)).map _
  · obtain ⟨s, hs, hst⟩ := chartMembership_13 S y c t.2
    refine ⟨(⟨s • (t : K), hst⟩, ⟨algebraMap B _ s, s, hs, rfl⟩), Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, hmapImpl, Algebra.smul_def]
    rw [mul_comm]
    rfl
  · have e : (a : K) = b := by rw [← hmapImpl a, ← hmapImpl b, h]
    rw [Subtype.ext e]

theorem chartEqT_2 (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι) :
    ∃ e : TensorProduct B B' (chartImpl B y c) ≃ₐ[B'] chartImpl B' y c,
      ∀ t : chartImpl B y c, (e ((1 : B') ⊗ₜ[B] t) : K) = t := by
  let f := AlgHom.liftEquiv B B' (chartImpl B y c) (chartImpl B' y c) (chartInProof B B' y c)
  have hf : ∀ (b : B') (t : chartImpl B y c), (f (b ⊗ₜ[B] t) : K) = algebraMap B' K b * t := fun b t => by
    rw [AlgHom.liftEquiv_tmul, Subalgebra.coe_smul, chartEqT, Algebra.smul_def]
  have key : ∀ x : TensorProduct B B' (chartImpl B y c), ∃ s ∈ S, ∃ a, s • x = (1 : B') ⊗ₜ[B] a := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b a =>
      obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj S b
      refine ⟨s, s.2, r • a, ?_⟩
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, h, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add x x' hx hx' =>
      obtain ⟨s, hs, a, hx⟩ := hx
      obtain ⟨s', hs', a', hx'⟩ := hx'
      refine ⟨s * s', S.mul_mem hs hs', s' • a + s • a', ?_⟩
      rw [smul_add, mul_comm s s', mul_smul, hx, mul_comm s' s, mul_smul, hx', TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨s, hs, a, hsx⟩ := key x
    have ha : a = 0 := by
      have h1 : f (s • x) = 0 := by rw [← algebraMap_smul B', map_smul, hx, smul_zero]
      rw [hsx] at h1
      apply Subtype.ext
      have h2 := congrArg (fun z : chartImpl B' y c => (z : K)) h1
      simpa [hf] using h2
    have h3 : algebraMap B B' s • x = 0 := by rw [algebraMap_smul, hsx, ha, TensorProduct.tmul_zero]
    have hu : IsUnit (algebraMap B B' s) := IsLocalization.map_units B' (⟨s, hs⟩ : S)
    exact hu.smul_eq_zero.1 h3
  have surj : Function.Surjective f := by
    intro t
    obtain ⟨s, hs, hst⟩ := chartMembership_13 S y c t.2
    refine ⟨IsLocalization.mk' B' (1 : B) (⟨s, hs⟩ : S) ⊗ₜ[B] ⟨s • (t : K), hst⟩, Subtype.ext ?_⟩
    rw [hf]
    change algebraMap B' K _ * (s • (t : K)) = t
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply B B' K, ← mul_assoc, ← map_mul,
      IsLocalization.mk'_spec, map_one, map_one, one_mul]
  have bij : Function.Bijective f := ⟨inj, surj⟩
  refine ⟨AlgEquiv.ofBijective f bij, fun t => ?_⟩
  rw [AlgEquiv.ofBijective_apply, hf, map_one, one_mul]

theorem smoothChart (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι)
    (h : Algebra.Smooth B (chartImpl B y c)) : Algebra.Smooth B' (chartImpl B' y c) := by
  obtain ⟨e, -⟩ := chartEqT_2 (B' := B') S y c
  exact Algebra.Smooth.of_equiv e

theorem existsSSubmonoid [IsNoetherianRing B] [Finite ι] (S : Submonoid B) [IsLocalization S B']
    (y : ι → K) (c : ι) (h : Algebra.Smooth B' (chartImpl B' y c)) :
    ∃ a ∈ S, ∀ (S'' : Submonoid B) (B'' : Type) [CommRing B''] [Algebra B B''] [Algebra B'' K]
      [IsScalarTower B B'' K] [IsLocalization S'' B''], IsUnit (algebraMap B B'' a) →
        Algebra.Smooth B'' (chartImpl B'' y c) := by
  let _ : Algebra (chartImpl B y c) (chartImpl B' y c) := (chartInProof B B' y c).toRingHom.toAlgebra
  have := isLocalizationAlgebraMapSubmonoid_2 (B' := B') S y c fun t => chartEqT y c t
  have : IsScalarTower B (chartImpl B y c) (chartImpl B' y c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((chartInProof B B' y c).commutes r).symm
  have : Algebra.FinitePresentation B (chartImpl B y c) :=
    Algebra.FinitePresentation.of_finiteType.1 (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  obtain ⟨a, ha, H⟩ := AwayLocalizationTheory.existsIsUnitAlgebraMap (P := B) (C := chartImpl B y c) S B'
    (chartImpl B' y c)
  refine ⟨a, ha, fun S'' B'' _ _ _ _ _ hu => ?_⟩
  have := H B'' hu
  obtain ⟨e, -⟩ := chartEqT_2 (B' := B'') S'' y c
  exact Algebra.Smooth.of_equiv e

theorem DerivDerivationVolumeMinorData.chartToRingHom (S : Submonoid B) [IsLocalization S B'] {y : ι → K}
    (P : DerivDerivationVolumeMinorData B ν g y) (P' : DerivDerivationVolumeMinorData B' ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (chartImpl B y c)) (h : P'.ChartDerivCondition c) : P.ChartDerivCondition c := by
  intro m u v hz
  let _ : Algebra (chartImpl B y c) (chartImpl B' y c) := (chartInProof B B' y c).toRingHom.toAlgebra
  have hmapImpl : ∀ t, (algebraMap (chartImpl B y c) (chartImpl B' y c) t : K) = t := fun t => chartEqT y c t
  have := isLocalizationAlgebraMapSubmonoid_2 (B' := B') S y c hmapImpl
  have : IsScalarTower B (chartImpl B y c) (chartImpl B' y c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((chartInProof B B' y c).commutes r).symm
  have hinj : Function.Injective (algebraMap (chartImpl B y c) (chartImpl B' y c)) := fun a b hab =>
    Subtype.ext (by rw [← hmapImpl a, ← hmapImpl b, hab])
  obtain ⟨σ, hσ⟩ := Module.projective_def'.1
    (inferInstance : Module.Projective (chartImpl B y c) Ω[chartImpl B y c⁄B])
  suffices kaehlerDifferentialChart : σ (∑ i, u i • KaehlerDifferential.D B (chartImpl B y c) (v i)) = 0 by
    have h1 := LinearMap.congr_fun hσ (∑ i, u i • KaehlerDifferential.D B (chartImpl B y c) (v i))
    rw [LinearMap.comp_apply, kaehlerDifferentialChart, map_zero, LinearMap.id_apply] at h1
    exact h1.symm
  refine Finsupp.ext fun x => ?_
  let φ : Ω[chartImpl B y c⁄B] →ₗ[chartImpl B y c] chartImpl B y c := Finsupp.lapply x ∘ₗ σ
  obtain ⟨E, hE⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.algebraMapIdentity_106 (L := chartImpl B' y c)
    (Algebra.algebraMapSubmonoid (chartImpl B y c) S) (φ.compDer (KaehlerDifferential.D B (chartImpl B y c)))
  have hE0 : ∀ b : B', E (algebraMap B' (chartImpl B' y c) b) = 0 := by
    intro b
    obtain ⟨⟨r, s⟩, hb⟩ := IsLocalization.surj S b
    have h1 := congrArg (fun z => E (algebraMap B' (chartImpl B' y c) z)) hb
    simp only [map_mul, Derivation.leibniz, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap,
      smul_zero, zero_add] at h1
    have hu : IsUnit (algebraMap B (chartImpl B' y c) s) := by
      rw [IsScalarTower.algebraMap_apply B B' (chartImpl B' y c)]
      exact (IsLocalization.map_units B' s).map _
    exact hu.smul_eq_zero.1 h1
  let E' : Derivation B' (chartImpl B' y c) (chartImpl B' y c) :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun b t => by
        show E (b • t) = b • E t
        rw [Algebra.smul_def b t, Derivation.leibniz, hE0, smul_zero, add_zero, smul_eq_mul, ← Algebra.smul_def]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  have h1 := h m (fun i => chartInProof B B' y c (u i)) (fun i => chartInProof B B' y c (v i)) fun j => by
    simp only [chartEqT, hd]
    exact hz j
  have h2 := congrArg E'.liftKaehlerDifferential h1
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at h2
  rw [Finsupp.coe_zero, Pi.zero_apply]
  apply hinj
  rw [map_zero, ← h2]
  change algebraMap _ _ (φ _) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, smul_eq_mul]
  change _ = algebraMap _ _ (u i) * E (algebraMap _ _ (v i))
  rw [hE]
  rfl

end Arithmetic.CharZeroOpensCondition
