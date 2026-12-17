import P.IntegralShimuraModels.IntegralAffineCharts.Push

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.addSubgroupToAffine
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData IsLocalRing
open Subring (inclusion)
open IntegralLieConnections (subsemiringDep addSubgroupLam)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : valuationSubringInProof p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.CardSubMembershipCondition v M R} {δ' : W.CardSubMembershipCondition v M' R'} {a : EtaleCoordinates v C s M} {b : EtaleCoordinates v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem existsDetNatAbs (A : W.FinFiniteDimensionalAlgebraicData H N) (P : W.PrimeSubgroupEquivEtaleLamToData N v) (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (logGt_4 : DimEvalCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (regSubMembership : SubringSubMembershipCondition) (fib : IdealMvPolynomialCondition_3) (new : SubringCoprimeCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition)
    (elimBound_3 : EtaleCoordinatesOverCondition) {𝒢} (ok : W.IsAlgClosedSubringCondition_2 N 𝒢) (h' : SrcCompatAevalIffTgtData b δ' ι') (hα : DenEqvCondition D D d α) (ddImpl : M' * d ^ 2 ∣ M) (cp : M.Coprime p) (m : y ∈ D.X) {x'}
    (t : b.subringInProof_3 x' (algebraicIndependentEqZero α y) E) : ∃ a ∈ W.etaleCoordinates_2 v M, ∃ x η c, (∃ E, a.subringInProof_3 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c α := by
  have integrableGt := P.valuationLePow d α⁻¹ _ (addIff hα) (b.fr _ _ _ t).1
  rw [← mulIdentity_6, mulEqOne_2 hα, adjoinIff] at integrableGt
  obtain ⟨n1, n2Impl, -⟩ := new _ _ _ _ W _ H _ A p v P
  obtain ⟨j, ε₀, t₀⟩ := n1 y integrableGt
  obtain ⟨S, mulMemToSubmodule, cs, le⟩ := ((regSubMembership _ _ _ _ W _ H _ A p v P j).2.2 δ'.j d α M hα cp).1 ((mul_dvd_mul_right δ'.mulMemToSubmodule.idealMembership_2.1.2 _).trans ddImpl)
  have t' := relativeInequalityAt h' t
  have pl : ∀ a : W.S δ'.j, W.subringInProof_10 y (W.π α a) (x' (ι' (δ'.φ a))) := fun a => (A.pull d α hα y m _ _).2 (t'.finrankBound δ'.mulMemToSubmodule.le a)
  obtain ⟨ε, gamSubring⟩ := existsOneMemInclusion v fun s u => (subringIff_4 m).1 (sLeT_3 mulMemToSubmodule.idealMembership_2 (toSubringLeSubring A (A.subMemSubmodule t₀)) (le.trans (sBoundIsIntegralLe (sup_le (sup_le (sLeSubring_2 t₀)
    fun _ ⟨a, u, e⟩ => (subringIff_4 m).2 ⟨_, (x' _).2, e ▸ pl ⟨a, u⟩⟩) (subringBound_13 A m)))) u)
  obtain ⟨R₀, _, φ, g, x₀, etaleLam, is, e₀⟩ := vEqZero residueEqZero_2 ok (ε.comp (inclusion mulMemToSubmodule.le))
  obtain ⟨Q₀, _, δ₀, -, x₁, rfl, rfl, -, -, -, t₁, -⟩ := n2Impl M j S mulMemToSubmodule ε y R₀ φ g x₀ cp gamSubring etaleLam is e₀
  obtain ⟨Q, _, η, η', ζ, grImpl, cm, rfl, e, -⟩ := logGt_4 _ Q₀ _ δ₀.grImpl.1 p _ R' v.V (δ₀.lam.comp
    (((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ₀.S fun a => cs.1 ⟨a, a.2, rfl⟩)) δ'.φ (maximalIdeal v.V) x₁ (x'.comp ι')
    hp.out (etaleInProof_6 A mvPolynomialEval_4 δ') inferInstance (zModMembership v) isUnitInProof_50 (RingHom.ext fun a => Subtype.ext ((t₁ ⟨W.π α a, _⟩).toPIdentity (pl a)))
  obtain ⟨δ₁, finsuppAntidiagIffDegree, t₂, -⟩ := (fib _ _ _ _ W _ H _ A p v P M Q (push δ₀ η grImpl ζ t₁) M' R' δ').2 d α η' ζ y hα ddImpl cs
    (fun a c u => (RingHom.congr_fun cm a).symm.trans (congrArg (η.comp δ₀.lam) (Subtype.ext u))) t₁ (e ▸ t')
  obtain ⟨a, ι, h⟩ := mk A P tendstoGtCompletion isAdicCompleteInProof δ₁
  obtain ⟨x, rfl, o⟩ := on tendstoGtCompletion P h t₂
  obtain ⟨θ, c, k⟩ := overIdentity_2 A P tendstoGtCompletion elimBound_3 h h' finsuppAntidiagIffDegree e
  exact ⟨a, zModIff h, x, θ, c, o, k⟩

theorem c3Impl (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (logGt_4 : DimEvalCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (reg : IsOfFinAddOrderLinearIndependent) (regSubMembership : SubringSubMembershipCondition) (fib : IdealMvPolynomialCondition_3) (new : SubringCoprimeCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition) (elimBound_3 : EtaleCoordinatesOverCondition) : fEqFinrank := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  have fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ W.etaleCoordinates_2 v (3 * M), 𝓕.Finite ∧ ∀ y, MvPolynomialIsHomogeneousCondition_4 v C y → ∃ a ∈ 𝓕, ∃ x E, a.subringInProof_3 x y E := fun M c => by
    obtain ⟨n, R, _, δ, k, -⟩ := (new _ _ _ _ W _ H _ A p v P).2.2 𝒢 ok _ (isRelPrimeBind P c).1 (isRelPrimeBind P c).2
    choose a ι h using fun i => mk A P tendstoGtCompletion isAdicCompleteInProof (δ i)
    refine ⟨Set.range a, Set.range_subset_iff.2 fun i => zModIff (h i), Set.finite_range a, fun y u => ?_⟩
    obtain ⟨i, x, t⟩ := k y u
    obtain ⟨x, -, o⟩ := on tendstoGtCompletion P (h i) t
    exact ⟨_, ⟨i, rfl⟩, x, o⟩
  refine ⟨fun M y c u => ?_, fin, ?_, ?_, ?_⟩
  · obtain ⟨𝓕, w, -, k⟩ := fin M c
    exact (k y u).imp fun a h => ⟨w h.1, h.2⟩
  · rintro M d α y b ⟨R, _, δ, ι, h⟩ x' E c c' hα m t
    exact existsDetNatAbs A P mvPolynomialEval_4 logGt_4 tendstoGtCompletion residueEqZero_2 regSubMembership fib new isAdicCompleteInProof elimBound_3 ok h hα dvd_rfl ((isRelPrimeBind P c).2.mul_left (c'.pow_left 2)) m t
  · rintro L M u c b ⟨R, _, δ, ι, h⟩ x' y E t
    exact existsDetNatAbs A P mvPolynomialEval_4 logGt_4 tendstoGtCompletion residueEqZero_2 regSubMembership fib new isAdicCompleteInProof elimBound_3 ok h botLtIdentity (by simpa using u) (isRelPrimeBind P c).2 (relativeInequalityAt h t).zModIff ((adjoinIff y).symm ▸ t)
  · rintro M a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x x' y E E' t t'
    have F := fib _ _ _ _ W _ H _ A p v P M
    have t := relativeInequalityAt h t
    have t' := relativeInequalityAt h' t'
    obtain ⟨Q, _, δ₁, η, η', ζ, finsuppAntidiagIffDegree, argInProof, eSImpl, cm, e, e'⟩ := (F R δ M R' δ').1 v.V (maximalIdeal v.V) (x.comp ι) (x'.comp ι') inferInstance
      (zModMembership v) isUnitInProof_50 P.pr.2.2.1.toIsHausdorff fun l l' a b a' b' h1 h2 h3 h4 => Subtype.ext <|
        (congrArg₂ (· * ·) (toPIdentitySubringEq A (t.finrankBound δ.mulMemToSubmodule.le) h1) (toPIdentitySubringEq A (t'.finrankBound δ'.mulMemToSubmodule.le) h4)).trans
          (Eq.trans (by ring) (congrArg₂ (· * ·) (toPIdentitySubringEq A (t.finrankBound δ.mulMemToSubmodule.le) h2) (toPIdentitySubringEq A (t'.finrankBound δ'.mulMemToSubmodule.le) h3)).symm)
    have l2Impl : W.S δ'.j ≤ δ₁.S := eSImpl ▸ le_sup_right
    have t₁ : δ₁.PointOfChartSpecialization ζ y := Pt.finrankBound (ε := ((comapIffValuation_3 v ζ).comp δ₁.lam).comp (inclusion eSImpl.ge)) (Pt.submoduleEqTop (fun r => by
      obtain ⟨u, w⟩ := finsuppAntidiagIffDegree.2.1 r
      have := t r
      rw [← e] at this
      exact (congrArg (fun z => W.subringInProof_10 y r (ζ z : ℂ)) (w.trans (congrArg δ₁.lam (Subtype.ext (A.aIdentity_42 _))))).mp this) fun r => by
      have := t'.finrankBound δ'.mulMemToSubmodule.le r
      rw [← e'] at this
      exact (congrArg (fun z => W.subringInProof_10 y r (ζ z : ℂ)) (cm r ⟨r.1, l2Impl r.2⟩ rfl)).mp this) eSImpl.le
    obtain ⟨δ₂, modelInProof_6, t₂, k⟩ := (F Q δ₁ M R' δ').2 1 1 η' ζ y botLtIdentity (by simp) ⟨A.sIdentity_18.le.trans l2Impl, fun r r' => by
      have := (reg _ _ _ _ W _ H _ A δ₁.j δ'.j).2.1 1 (one_mem _) r r'
      rw [Units.val_one, matrixEqOne_5] at this
      exact this.imp (sup_le δ₁.mulMemToSubmodule.le l2Impl ·) (sup_le δ₁.mulMemToSubmodule.le l2Impl ·)⟩ (fun r r' u => cm r r' ((A.aIdentity_42 _).symm.trans u)) t₁
      (by rw [adjoinIff, e']; exact t')
    obtain ⟨c, ι₂, h₂⟩ := mk A P tendstoGtCompletion isAdicCompleteInProof δ₂
    obtain ⟨z, rfl, o⟩ := on tendstoGtCompletion P h₂ t₂
    obtain ⟨θ, g, k1Impl, k2Impl⟩ := overIdentity_2 A P tendstoGtCompletion elimBound_3 h₂ h (k _ _ δ _ _ finsuppAntidiagIffDegree) e
    obtain ⟨θ', g', k3, k4⟩ := overIdentity_2 A P tendstoGtCompletion elimBound_3 h₂ h' modelInProof_6 e'
    exact ⟨c, zModIff h₂, θ, θ', g, g', z, k2Impl, k4, k1Impl, k3, o⟩

end PureShimura.IntegralAffineCharts.addSubgroupToAffine
