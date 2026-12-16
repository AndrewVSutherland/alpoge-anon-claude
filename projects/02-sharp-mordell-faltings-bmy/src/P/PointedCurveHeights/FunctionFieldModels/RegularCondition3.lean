import P.PointedCurveHeights.FunctionFieldModels.AnalyticOnNhdLeDeriv
import P.PointedCurveHeights.FunctionFieldModels.AlgebraMapDistinct
import P.PointedCurveHeights.FunctionFieldModels.ClearOrder

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms
open HahnSeries (single)

theorem singleEqY {R : Type} [CommRing R] (d : ℕ) (y : R⸨X⸩) :
    single (-1 : ℤ) (1 : R) ^ d * (single (1 : ℤ) (1 : R) ^ d * y) = y := by
  rw [← mul_assoc, ← mul_pow, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
    one_pow, one_mul]

theorem singleIdentity_169 {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (n : ℤ) (a : R) :
    toFunMapOne τ (single n a) = single n (τ a) := HahnSeries.map_single τ.toAddMonoidHom.toZeroHom

theorem regularCondition_5 : RegularCondition_6 := by
  intro c cl pl coeffIffRange on pa F K _ _ _ _ g D j hj
  obtain ⟨s, u, hSMemR, hSpecEqFromSpec, hs1, -, hu1, hR⟩ := pa F K g D j hj
  have hlowImpl : ∀ n < 1, (j s).coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hs1 ▸ hn)
  have hμ : (j s).coeff 1 ≠ 0 := hs1 ▸ HahnSeries.coeff_order_eq_zero.not.2 fun h => by simp [h] at hs1
  obtain ⟨Ψ, ⟨hΨ, hImageEqBy⟩, -⟩ := c.rootIff.extensionsInProof_5 F (Units.mk0 _ hμ) (j s) rfl hlowImpl
  have hΦ := (((c.rootIff.genusInProof_2 F).2 _).2 Ψ hΨ).1
  have hΦs : Ψ.symm (j s) = single 1 1 := by rw [← hImageEqBy, Ψ.symm_apply_apply]
  generalize Ψ.symm = Φ at hΦ hΦs
  have hconst : ∀ a : F, Φ (j (algebraMap F K a)) = single 0 a := fun a => by
    rw [j.commutes, Φ.commutes, algebraMapEqHahnSeries]
  have hvalImpl : ∀ f ∈ D.ring D.φ.1, (Φ (j f)).coeff 0 = (j f).coeff 0 := fun f hf => coeffIdentity_196 hΦ (hR f hf).1
  have hunit : IsUnit (⟨_, (hR u hSpecEqFromSpec).2.1⟩ : D.O) := (D.isUnitIffAlgebraMap _).2 hu1
  obtain ⟨e, he⟩ := hunit.exists_left_inv
  obtain ⟨E, hE⟩ := analyticOnNhdLeDeriv ((Φ : F⸨X⸩ →+* F⸨X⸩).comp (j : K →+* F⸨X⸩)) D.O (D.ring D.φ.1) hΦs hSpecEqFromSpec
    ⟨e, e.2, (congrArg (e.1 * ·) (hvalImpl u hSpecEqFromSpec)).trans (congrArg Subtype.val he)⟩
    (fun f hf => ⟨(orderIdentity_10 hΦ _).symm ▸ (hR f hf).1, (hvalImpl f hf).symm ▸ (hR f hf).2.1⟩)
    (fun a ha => ⟨_, (D.algebraMapMembership_12 _).2 ⟨a, ha⟩, hconst a⟩)
    (fun f hf h => (hR f hf).2.2 ((hvalImpl f hf).symm.trans h))
  replace hE : ∀ f, toFunMapOne D.O.subtype (E f) = Φ (j f) := hE
  have hcoImpl : ∀ f n, ((E f).coeff n : F) = (Φ (j f)).coeff n := fun f n => congrArg (·.coeff n) (hE f)
  have hinj : Function.Injective (toFunMapOne D.O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have submoduleSpanInProof_53 : E ⟨s, hSMemR⟩ = single 1 1 := hinj (by rw [hE, singleIdentity_169]; exact hΦs)
  have hEcImpl : ∀ a : D.O, E ⟨_, (D.algebraMapMembership_12 _).2 a⟩ = single 0 a := fun a =>
    hinj (by rw [hE, singleIdentity_169]; exact hconst a)
  have hordImpl : ∀ f, 0 ≤ (toFunMapOne D.τ (E f)).order := fun f => by
    by_contra h
    have h0 : (E f).coeff (toFunMapOne D.τ (E f)).order = 0 := Subtype.ext <| (hcoImpl f _).trans <|
      HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le ((orderIdentity_10 hΦ _).symm ▸ (hR f f.2).1))
    have h1 : (toFunMapOne D.τ (E f)).coeff (toFunMapOne D.τ (E f)).order = 0 := (congrArg D.τ h0).trans (map_zero _)
    simp [HahnSeries.coeff_order_eq_zero.1 h1] at h
  have hs' : toFunMapOne D.τ (E ⟨s, hSMemR⟩) = single 1 1 := by rw [submoduleSpanInProof_53, singleIdentity_169, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  obtain ⟨hD, hValuationIdentity⟩ := D.isDedekindDomainNePolynomial cl coeffIffRange on
  obtain ⟨j₀, hMulLeAdd⟩ := algebraMapDistinct D.polynomialIdentity hValuationIdentity ((toFunMapOne D.τ).comp E) (fun f hf => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (D.ringHomEqIdeal coeffIffRange hπ ▸ RingHom.mem_ker.2 hf)
      have hτ : D.τ π = 0 := not_not.1 fun h => hπ.not_isUnit ((isUnitIff_3 D.surjectiveInProof_18 π).1 h)
      rw [RingHom.comp_apply, map_mul, map_mul, hEcImpl, singleIdentity_169, hτ, map_zero, zero_mul])
    ⟨s, hSMemR⟩ (by rw [RingHom.comp_apply, hs']; simp) fun r h => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hs'] at h
      have h1 := congrArg HahnSeries.order h
      rw [HahnSeries.order_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_one] at h1
      linarith [hordImpl r]
  replace hMulLeAdd : ∀ f, j₀ (D.polynomialIdentity f) = toFunMapOne D.τ (E f) := hMulLeAdd
  let j' : D.L →ₐ[D.κ] D.κ⸨X⸩ := ⟨j₀, fun a => by
    obtain ⟨a, rfl⟩ := D.surjectiveInProof_18 a
    rw [algebraMapEqHahnSeries, ← singleIdentity_169, ← hEcImpl, ← hMulLeAdd, D.algebraMapEqConst]
    rfl⟩
  have hj' : ∀ f, j' (D.polynomialIdentity f) = toFunMapOne D.τ (E f) := hMulLeAdd
  have hs'' : (j' (D.polynomialIdentity ⟨s, hSMemR⟩)).order = 1 := by rw [hj', hs', HahnSeries.order_single one_ne_zero]
  refine ⟨_, Φ, D.τ, j', hΦ, D.surjectiveInProof_18, ⟨_, hs''⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine D.clearOrder cl pl coeffIffRange on j hj j' ⟨s, hSMemR⟩ ⟨u, hSpecEqFromSpec⟩
      (fun f => hj' f ▸ ⟨hordImpl f, (E f).coeff 0, ((hcoImpl f 0).trans (hvalImpl f f.2)).symm, rfl⟩) (hs'' ▸ one_pos) ?_
      (fun f hf => (hR f hf).2.2) f hf
    have h0 : (E ⟨u, hSpecEqFromSpec⟩).coeff 0 = ⟨_, (hR u hSpecEqFromSpec).2.1⟩ := Subtype.ext ((hcoImpl _ 0).trans (hvalImpl u hSpecEqFromSpec))
    rw [hj']
    exact (isUnitIff_3 D.surjectiveInProof_18 _).2 (h0 ▸ hunit)
  · obtain ⟨d, hd⟩ := D.castRingHomMemIdeal pl coeffIffRange j hj.1 (Or.inl rfl) hSMemR (fun _ => hlowImpl 0 one_pos) f.2 hf
    have hred : D.polynomialIdentity ⟨_, hd⟩ = D.polynomialIdentity ⟨s, hSMemR⟩ ^ d * D.ρ f := by
      rw [NumberFieldFinrankCondition.polynomialIdentity, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      rfl
    refine ⟨single (-1) 1 ^ d * E ⟨_, hd⟩, ?_, ?_⟩
    · rw [← arithmeticGenusEq_5, map_mul, map_pow, singleIdentity_169, map_one, hE, map_mul, map_mul, map_pow, map_pow, hΦs,
        singleEqY]
    · rw [← arithmeticGenusEq_5, map_mul, map_pow, singleIdentity_169, map_one, ← hj', hred, map_mul, map_pow, hj', hs',
        singleEqY]

end Arithmetic.MilnorWood.Field
