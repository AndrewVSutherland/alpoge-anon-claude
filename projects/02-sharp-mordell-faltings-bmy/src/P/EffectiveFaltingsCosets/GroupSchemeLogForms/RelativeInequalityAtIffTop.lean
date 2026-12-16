module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.LiftPairCondition
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace MvPolynomialGroupMapIdDualNumberData
variable (T : MvPolynomialGroupMapIdDualNumberData ρ)

private theorem xEqY_19 {R : Type} [CommRing R] [Algebra k R] {P : T.Pt R} {j : Fin (r + 1)}
    {x y : Fin (r + 1) → R} (hx : T.RelativeInequalityAt P j x) (hy : T.RelativeInequalityAt P j y) : x = y := by
  have h := T.hXIdentity hx hy
  rwa [(T.relativeInequalityAtIff hx).1, one_smul] at h

private theorem relativeInequalityAtGt_2 {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) (g : S →ₐ[k] S') {P : T.Pt R} {j : Fin (r + 1)}
    {x : Fin (r + 1) → S} (h : T.RelativeInequalityAt (T.map f P) j x) : T.RelativeInequalityAt (T.map (g.comp f) P) j fun l => g (x l) := by
  rw [← T.map_map]
  exact T.relativeInequalityAtIff_2 g h

private def RelativeInequalityAtIsUnitCondition {R : Type} [CommRing R] [Algebra k R] (P : T.Pt R) (b : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1)) k) {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Prop :=
  ∃ x, T.RelativeInequalityAt (T.map f P) b x ∧ IsUnit (aeval x q)

end MvPolynomialGroupMapIdDualNumberData

private theorem isUnitIff_13 {S : Type} [CommRing S] [Algebra k S] (m : Ideal S) [m.IsMaximal] (s : S) :
    IsUnit (IsScalarTower.toAlgHom k S (Localization.AtPrime m) s) ↔ s ∉ m := by
  rw [IsScalarTower.coe_toAlgHom', IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s]
  rfl

private theorem toAlgHomNeTop {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (m : Ideal S) [m.IsMaximal] (f : R →ₐ[k] S) (J : Ideal R) (hJImpl : ∀ a ∈ J, f a ∈ m) :
    J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≠ ⊤ := by
  intro h
  have hle : J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, AlgHom.comp_apply,
      isUnitIff_13 (k := k) m]
    exact not_not.2 (hJImpl a ha)
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle

private theorem toAlgHomEqF {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (a : R)
    (f : R →ₐ[k] S) (ha : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[k] S, g.comp (IsScalarTower.toAlgHom k R (Localization.Away a)) = f := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := f) ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    simpa using ha.pow n
  · refine AlgHom.ext fun x => ?_
    simp [IsLocalization.lift_eq]

private theorem isUnitIff_21 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {a : R}
    {z : Localization.Away a} {d r' : R} (hd : d ∈ Submonoid.powers a)
    (hz : z * algebraMap R (Localization.Away a) d = algebraMap R (Localization.Away a) r')
    (g : Localization.Away a →ₐ[k] S) :
    IsUnit (g z) ↔ IsUnit (g (algebraMap R (Localization.Away a) r')) := by
  have hu : IsUnit (g (algebraMap R (Localization.Away a) d)) :=
    (IsLocalization.map_units (Localization.Away a) (⟨d, hd⟩ : Submonoid.powers a)).map g
  rw [← hz, map_mul, IsUnit.mul_iff]
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

theorem MvPolynomialGroupMapIdDualNumberData.relativeInequalityAtIffTop (T : MvPolynomialGroupMapIdDualNumberData ρ) {R : Type} [CommRing R] [Algebra k R]
    (P : T.Pt R) (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (∃ x, T.RelativeInequalityAt (T.map f P) b x ∧ IsUnit (aeval x q)) ↔ I.map f = ⊤ := by
  obtain ⟨submoduleHb, hIntegrableGt_2⟩ := T.isOpen P b
  refine ⟨Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
    T.RelativeInequalityAtIsUnitCondition P b q f}, fun S _ _ f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hxq⟩
    by_contra hNeInProof
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    have hTopIdentity_24 : submoduleHb.map f = ⊤ := (hIntegrableGt_2 S f).1 ⟨x, hx⟩
    obtain ⟨a₀, ha₀, hMeasurableEqDivConst⟩ : ∃ a₀ ∈ submoduleHb, f a₀ ∉ m := by
      by_contra! H
      have hIdealIdentity_94 : submoduleHb.map f ≤ m := Ideal.map_le_iff_le_comap.2 fun a ha => H a ha
      rw [hTopIdentity_24, top_le_iff] at hIdealIdentity_94
      exact hm.ne_top hIdealIdentity_94
    have hf₀ : IsUnit (IsScalarTower.toAlgHom k R (Localization.Away a₀) a₀) :=
      IsLocalization.Away.algebraMap_isUnit a₀
    obtain ⟨x₀, hx₀⟩ := (hIntegrableGt_2 _ (IsScalarTower.toAlgHom k R (Localization.Away a₀))).2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha₀) hf₀)
    obtain ⟨⟨r₀, d, hd⟩, hz⟩ := IsLocalization.surj (Submonoid.powers a₀) (aeval x₀ q)
    have key : ∀ (S' : Type) [CommRing S'] [Algebra k S'] (f' : R →ₐ[k] S')
        (h : Localization.Away a₀ →ₐ[k] S'), h.comp (IsScalarTower.toAlgHom k R (Localization.Away a₀)) = f' →
        T.RelativeInequalityAt (T.map f' P) b (fun l => h (x₀ l)) ∧
          (IsUnit (aeval (fun l => h (x₀ l)) q) ↔ IsUnit (f' r₀)) := by
      intro S' _ _ f' h hh
      subst hh
      refine ⟨T.relativeInequalityAtGt_2 _ h hx₀, ?_⟩
      rw [← comp_aeval_apply]
      exact isUnitIff_21 hd hz h
    have hgood : a₀ * r₀ ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
        T.RelativeInequalityAtIsUnitCondition P b q f} := by
      intro S' _ _ f' hu
      rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨h, hh⟩ := toAlgHomEqF a₀ f' hu.1
      exact ⟨_, (key S' f' h hh).1, (key S' f' h hh).2.2 hu.2⟩
    haveI := hm
    obtain ⟨h, hh⟩ := toAlgHomEqF a₀ ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f)
      ((isUnitIff_13 (k := k) m _).2 hMeasurableEqDivConst)
    obtain ⟨hat, hiff⟩ := key _ _ h hh
    have hXEqDivMulCancel := T.xEqY_19 hat (T.relativeInequalityAtGt_2 f _ hx)
    have hr₀ := hiff.1 (by rw [hXEqDivMulCancel, ← comp_aeval_apply]; exact hxq.map _)
    have hmem : f (a₀ * r₀) ∈ m := hle (Ideal.mem_map_of_mem f (Ideal.subset_span hgood))
    rw [map_mul] at hmem
    exact (hm.isPrime.mem_or_mem hmem).elim hMeasurableEqDivConst ((isUnitIff_13 (k := k) m _).1 hr₀)
  · have loc : ∀ (m : Ideal S) [m.IsMaximal],
        T.RelativeInequalityAtIsUnitCondition P b q ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) := by
      intro m hm
      obtain ⟨a, ha, ham⟩ : ∃ a ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
          IsUnit (f a) → T.RelativeInequalityAtIsUnitCondition P b q f}, f a ∉ m := by
        by_contra! H
        have hle : (Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
            IsUnit (f a) → T.RelativeInequalityAtIsUnitCondition P b q f}).map f ≤ m :=
          Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => H a ha)
        rw [h, top_le_iff] at hle
        exact hm.ne_top hle
      exact ha _ _ ((isUnitIff_13 (k := k) m _).2 ham)
    obtain ⟨x, hx⟩ : ∃ x, T.RelativeInequalityAt (T.map f P) b x := by
      refine (hIntegrableGt_2 S f).2 (by_contra fun hNeInProof => ?_)
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
      haveI := hm
      obtain ⟨y, hy, -⟩ := loc m
      exact toAlgHomNeTop m f submoduleHb (fun a ha => hle (Ideal.mem_map_of_mem f ha)) ((hIntegrableGt_2 _ _).1 ⟨y, hy⟩)
    refine ⟨x, hx, by_contra fun hnuImpl => ?_⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits hnuImpl
    haveI := hm
    obtain ⟨y, hy, hyqImpl⟩ := loc m
    rw [T.xEqY_19 hy (T.relativeInequalityAtGt_2 f _ hx), ← comp_aeval_apply] at hyqImpl
    exact (isUnitIff_13 (k := k) m _).1 hyqImpl hqm

end Corollaries.LogCotangent
