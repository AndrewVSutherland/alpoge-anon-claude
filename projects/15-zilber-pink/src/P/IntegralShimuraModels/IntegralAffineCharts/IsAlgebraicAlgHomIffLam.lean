import P.IntegralShimuraModels.IntegralAffineCharts.RegSubMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.submoduleZMod_5
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open Subring (inclusion closure)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y y' : MatrixMvPolynomialCondition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : FlipCondition D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : valuationSubringInProof p} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l}
variable {R Q : Type} [CommRing R] [CommRing Q] (δ : W.CardSubMembershipCondition v M R)
theorem mapDomainEqDegree (r : W.subringInProof_54 v.V M δ.j (δ.S.map Ψ.toRingHom)) (fx : ∀ a ∈ W.S δ.j, Ψ a = a) {x₀ : R →+* v.V}
    (h : ∀ a : δ.S, W.subringInProof_10 y (Ψ a) (x₀ (δ.lam a))) : ∃ δ' : W.CardSubMembershipCondition v M R, δ.subringInProof_5 δ' (.id R) ∧
      ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.subringInProof_10 y (Ψ a) (x (δ.lam a))) → δ'.PointOfChartSpecialization x y := by
  have e : (δ.lam.comp (auxData δ.S Ψ.toRingHom).symm.toRingHom).comp (inclusion r.le) = δ.φ := RingHom.ext fun a =>
    congrArg δ.lam (Subtype.ext (Ψ.injective ((aIdentity_63 (f := Ψ.toRingHom) _).trans (fx a a.2).symm)))
  have q : ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.subringInProof_10 y (Ψ a) (x (δ.lam a))) →
      W.Pt y ((comapIffValuation_3 v x).comp (δ.lam.comp (auxData δ.S Ψ.toRingHom).symm.toRingHom)) := fun x y h a => by
    rw [← aIdentity_63 a]; exact h _
  exact ⟨⟨δ.j, _, r, δ.isRelPrimeBind, _, δ.g, e.symm ▸ δ.grImpl, e.symm ▸ δ.iso, x₀, y, q _ _ h⟩, ⟨rfl, rfl, fun a => DFunLike.congr_fun e a⟩, q⟩
theorem isAlgebraicInProof_23 (μ : S →+* R) {b : S} {c : AlgebraicNumbersImpl} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ (μ b) :=
  ((isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (e.symm ▸ ((isAlgebraic_algHom_iff (algebraMap AlgebraicNumbersImpl ℂ).toIntAlgHom
    (algebraMap AlgebraicNumbersImpl ℂ).injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isAlgebraicInProof_61 c))).algHom (algebraMap AlgebraicNumbersImpl W.F).toIntAlgHom :
      IsAlgebraic ℤ b.1)).algHom μ.toIntAlgHom
theorem oneDivisibility {n : ℕ} {t : Fin n → R} (g : submoduleCompletion p t) : ¬ (p : R) ∣ 1 := fun h =>
  ((Ideal.Quotient.isDomain_iff_prime _).1 g.2.2).ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h))
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem cIdentity_73 {ε : S →+* ℂ} (h : W.Pt y ε) {b : S} {c : AlgebraicNumbersImpl} (e : b.1 = algebraMap _ _ c) : ε b = c := (h b).toPIdentity (e ▸ A.algebraMapMemSubring h.zModIff c)
variable (P : W.PrimeSubgroupEquivEtaleLamToData N v) (isRegularPos : SubmoduleConditionIdealCondition)
include P isRegularPos
theorem sig (tendstoGtCompletion : AddSubmonoidProjCondition) (x : R →+* v.V) : ∃ σ, commuteInProof v.V σ ∧ ∀ (b : δ.S) (c : AlgebraicNumbersImpl), b.1 = algebraMap _ _ c → (x (δ.lam b) : ℂ) = σ c := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨⟨R', _, ι, cp⟩, q⟩ := tendstoGtCompletion p _ R _ P.pr.1 δ.grImpl
  obtain ⟨x₁, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x₀ P.pr.2.2.1).exists
  obtain ⟨x₂, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x P.pr.2.2.1).exists
  obtain ⟨σ, c, e⟩ := (isRegularPos p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.grImpl (x₁.comp ι)).2 R' ι x₁ x₂ cp
  exact ⟨σ, c, fun b c f => (e _ (isAlgebraicInProof_23 (ι.comp δ.lam) f)).trans (congrArg σ (cIdentity_73 A h f))⟩
variable (pt : SubmoduleCondition_6)
include pt
theorem up (η : R →+* Q) (g : submoduleCompletion p (η.comp δ.φ ∘ (W.P δ.j).t)) (r : Q) (n : ¬ (p : Q) ∣ r) :
    ∃ (x : Q →+* v.V) (y : _), δ.PointOfChartSpecialization (x.comp η) y ∧ IsUnit (x r) ∧ ∀ a, IsAlgebraic ℚ (x a : ℂ) := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨x, a, b, c⟩ := (isRegularPos p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.grImpl x₀).1 Q η r g n
  obtain ⟨y, e⟩ := ((pt D C s K W l H N A δ.j).2.2 _ _ _ ((comapIffValuation_3 v (x.comp η)).comp δ.lam) δ.mulMemToSubmodule).1 fun b c' f =>
    (congrArg Subtype.val (c _ (isAlgebraicInProof_23 δ.lam f))).trans (cIdentity_73 A h f)
  exact ⟨x, y, e, a, b⟩
omit A P in
theorem primeCoprimeIffNotDvd (tendstoGtCompletion : AddSubmonoidProjCondition) : StdHomogeneousCondition := fun D C s K W l H N A p _ v P M R _ δ => by
  obtain ⟨x₀, y₀, h₀⟩ := δ.pt
  have L := δ.mulMemToSubmodule.idealMembership_2.1
  have q := pt D C s K W l H N A δ.j
  refine ⟨⟨⟨δ.j, _, subringInProof_155 A P, ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_right N)).symm, δ.φ, δ.g, δ.grImpl, δ.iso,
    x₀, y₀, h₀.finrankBound δ.mulMemToSubmodule.le⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ _ => Iff.rfl⟩, fun x => ?_, fun σ z z' u h k => ?_,
    fun Q _ η g r n => let ⟨x, y, a, b, _⟩ := up δ A P isRegularPos pt η g r n; ⟨x, y, a, b⟩⟩
  · obtain ⟨σ, h, e⟩ := sig δ A P isRegularPos tendstoGtCompletion x
    obtain ⟨y', u, k, c⟩ := existsIsIntegralCoreCondition A (submoduleMatrix_103 A P h) h₀.zModIff
    refine ⟨?_, fun y f => ⟨A.subMemSubmodule (ε := x.comp δ.φ) f, ?_⟩⟩
    · rintro rfl
      exact (q.2.2 _ _ _ _ δ.mulMemToSubmodule).1 fun b c' f => (e b c' f).trans (((δ.mulMemToSubmodule.distIdentity_6 σ).2 (.inr h) b b.2 _ _ _ _ k c
        (f ▸ A.algebraMapMemSubring h₀.zModIff c')).toPIdentity (f ▸ A.algebraMapMemSubring (C.wf _ _ _ _ k).2.1 c'))
    obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (submoduleMatrix_103 A P h) k
    have r := subringToRingHom A P δ.mulMemToSubmodule h k t
    have fx : ∀ a ∈ W.S δ.j, Ψ a = a := toRingHomBound A (submoduleMatrix_103 A P h) t
    obtain ⟨y₁, g⟩ := (q.2.2 _ _ _ ((comapIffValuation_3 v x).comp (δ.lam.comp (auxData δ.S Ψ.toRingHom).symm.toRingHom)) r).1 fun b c' f =>
      (e _ (sNeMass σ.symm c') (Ψ.injective ((aIdentity_63 b).trans (f.trans (t.cs _ c' (σ.apply_symm_apply _).symm).symm)))).trans
        (σ.apply_symm_apply _)
    have g' : ∀ a : δ.S, W.subringInProof_10 y₁ (Ψ a) (x (δ.lam a)) := fun a => by
      have : W.subringInProof_10 y₁ (Ψ a) (x (δ.lam ((auxData δ.S Ψ.toRingHom).symm (auxData δ.S _ a)))) := g (auxData δ.S Ψ.toRingHom a)
      rwa [RingEquiv.symm_apply_apply] at this
    obtain ⟨γ, m, rfl⟩ := ((q.2.1 _).2 y y₁ f).1 fun a => fx a a.2 ▸ g' (inclusion δ.mulMemToSubmodule.le a)
    have g2 := fun a => (A.subringIff_8 m f.zModIff).2 (g' a)
    obtain ⟨δ', a, b⟩ := mapDomainEqDegree δ (Ψ := Ψ.trans (W.π (isAlgebraicIff γ.1)).toRingEquiv) (by
      have := subringInProof_298 A P r m
      rwa [pS, Subring.map_map] at this) (fun a n => (congrArg (W.π _) (fx a n)).trans (A.aIdentity_43 m n)) g2
    exact ⟨δ', a, b x y g2⟩
  · obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (submoduleMatrix_103 A P h) k
    have c : ∀ (x x' : R →+* v.V) y y' w, δ.PointOfChartSpecialization x y → (∀ r, (x' r : ℂ) = σ (x r)) → C.SrcTgtCoreConditionToRData σ y y' w → expSym M (w M) (u M) →
        ∀ a : δ.S, W.subringInProof_10 y' (Ψ a) (x' (δ.lam a)) := fun x x' y y' w e f k c a =>
      (f _).symm ▸ (t.lv M L a).2 (δ.mulMemToSubmodule.idealMembership_2.2.1 a.2) _ _ _ _ k c (e a)
    obtain ⟨x, y, e, -, f⟩ := up δ A P isRegularPos pt (.id R) δ.grImpl 1 (oneDivisibility δ.grImpl)
    obtain ⟨y', w, k', c'⟩ := existsExpSym k L.1 L.2 e.zModIff
    obtain ⟨δ', a, b⟩ := mapDomainEqDegree δ (subringToRingHom A P δ.mulMemToSubmodule h k t) (toRingHomBound A (submoduleMatrix_103 A P h) t) (c x ((σ.toRingHom.comp (comapIffValuation_3 v x)).codRestrict v.V
      fun r => (h _ (f r)).2 (x r).2) y y' w e (fun _ => rfl) k' c')
    exact ⟨δ', a, fun x x' y y' w e f k c' => b _ _ (c x x' y y' w e f k c')⟩
end PureShimura.IntegralAffineCharts.submoduleZMod_5
