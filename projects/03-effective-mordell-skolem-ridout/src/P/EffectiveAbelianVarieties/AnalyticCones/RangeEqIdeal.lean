import P.EffectiveAbelianVarieties.AnalyticCones.ValuationLePow
import P.EffectiveAbelianVarieties.AnalyticCones.HasMapMapTarget
import P.EffectiveAbelianVarieties.AnalyticCones.PIdentity

namespace AlgebraicNumberSetting.OpenPartialHomeomorphClosedPointTheory

open CategoryTheory AlgebraicGeometry MonObj MulLeProductMapTheory Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem oneIdentity_204 (A : OverSpecGrpGaloisData F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : overSpec_2 F S ⟶ A.X)
    (_ : IsOpenImmersion (natDegreeEqQ θ)) (o : S →ₐ[F] ℂ), 1 = algebraicIndependentEqZero o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := pIdentity_12 (1 : overSpec_2 F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : natDegreeEqQ θ ≫ A.X.hom = aevalIdentity_2 (algebraMap F R) := Over.w θ
  have h1 : Smooth (aevalIdentity_2 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, algebraicIndependentEqZero (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (aevalIdentity_2 (algebraMap R (Localization.Away f)) ≫ natDegreeEqQ θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← computableGt_17]
  congr 2
  ext a
  simp

theorem rangeEqIdeal (A : OverSpecGrpGaloisData F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (overSpec_2 F ℂ ⟶ A.X) (Fin g → ℂ)),
    CommGroupTopologicalSpaceOpenData e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : overSpec_2 F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (overSpec_2 F ℂ ⟶ A.X) → (overSpec_2 F ℂ ⟶ A.X), (∀ P, aevalIdentity_2 (starRingEnd ℂ) ≫ natDegreeEqQ P = natDegreeEqQ (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := oneIdentity_204 A
  obtain ⟨t, e₀, a1, a2, a3, a4Impl⟩ := aIdentity_15 (n := n) o
  have b0Impl : e₀ o = 0 := funext fun l => by simp [a2]
  have b1Impl : e₀.symm 0 = o := by rw [← b0Impl, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3Impl⟩ : ∃ e : OpenPartialHomeomorph (overSpec_2 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (algebraicIndependentEqZero w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = algebraicIndependentEqZero (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (isOpenEmbeddingGt θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (isOpenEmbeddingGt θ), fun _ => rfl⟩
  have analyticAtGtPolynomial : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : overSpec_2 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      algebraicIndependentEqZero (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (algebraicIndependentEqZero (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZImpl h1
    obtain ⟨f, g, k, h0, -, h2⟩ := detLog θ h (congrArg natDegreeEqQ (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZImpl (g (t l))).div ((hZImpl f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
    filter_upwards [(hZImpl f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : CommGroupTopologicalSpaceOpenData e := ⟨e1, by rw [ho, e2, b0Impl], by
    simp only [e3Impl, mulEqProductMap]
    refine analyticAtGtPolynomial _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mulEqProductMap, Prod.fst_zero, Prod.snd_zero, b1Impl, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : overSpec_2 F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨aevalIdentity_2 o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (natDegreeEqQ θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (natDegreeEqQ θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := qMemV_3 (h2.preimage (natDegreeEqQ θ).continuous) h3
      refine h4 (a4Impl hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(continuousGt_13 θ).continuousAt.preimage_mem_nhds (ho ▸ rangeMembership_19 hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra h6Impl
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit h6Impl))
        ⟨natDegreeEqQ Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => natDegreeEqQ P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := pIdentity_23 φ.left (natDegreeEqQ P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [e3Impl, Category.assoc]
    exact (analyticAtGtPolynomial _ _ a3 (by rw [b1Impl, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : overSpec_2 F ℂ ⟶ A.X, natDegreeEqQ P ≫ A.X.hom = aevalIdentity_2 (algebraMap F ℂ) := fun P => Over.w P
    have h1 : aevalIdentity_2 ((starRingEnd ℂ).comp (algebraMap F ℂ)) = aevalIdentity_2 (algebraMap F ℂ) := by
      rw [aevalIdentityIdentity_19, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (fEqG_5 h1)⟩
    have h2 : ∀ P, c P = algebraicIndependentEqZero s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (isOpenEmbeddingGt θ).injective (by
      simp only [computableGt_17, Category.assoc, ← ho, comp_one])
    constructor
    · refine continuousInProof_28 fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← computableGt_17]
      exact (continuousGt_13 h).comp (supIdentity.continuous_iff.2 (continuous_pi fun a => (continuousGt_8 a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [b0Impl ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [e3Impl, h2, ← Category.assoc, ← computableGt_17, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end AlgebraicNumberSetting.OpenPartialHomeomorphClosedPointTheory
