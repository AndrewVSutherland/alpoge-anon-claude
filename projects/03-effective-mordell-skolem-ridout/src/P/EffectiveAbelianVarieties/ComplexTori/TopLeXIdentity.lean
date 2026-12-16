import P.EffectiveAbelianVarieties.AnalyticCones.RangeEqIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace AllData.hSubmoduleZModEqLeAddLeft

open AlgebraicNumberSetting Filter Topology CategoryTheory AlgebraicGeometry MulLeProductMapTheory OpenPartialHomeomorphClosedPointTheory MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem topLeXIdentity_2 {F : Type} [Field F] {n : ℕ} {A : OverSpecGrpGaloisData F} (C : Et A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ Pt A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).xIdentity_2 ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).xIdentity_2 W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, zMod_11⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = algebraicIndependentEqZero o ≫ C.θ := by rw [zMod_11, computableGt_17, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := sourceMembership_2 (n := n) o
  have b0Impl : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1Impl : e₀.symm 0 = o := by rw [← b0Impl, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3Impl⟩ : ∃ e : OpenPartialHomeomorph (overSpec_2 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (algebraicIndependentEqZero w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = algebraicIndependentEqZero (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (isOpenEmbeddingGt C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (isOpenEmbeddingGt C.θ), fun _ => rfl⟩
  have analyticAtGtPolynomial : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : overSpec_2 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      algebraicIndependentEqZero (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (algebraicIndependentEqZero (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZImpl h1
    obtain ⟨f, g, k, h0, -, h2⟩ := detLog C.θ h (congrArg natDegreeEqQ (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZImpl (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((hZImpl f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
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
  have := existsValuationSubringAlgebraMap_2 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := OpenPartialHomeomorphClosedPointTheory.rangeEqIdeal A
  obtain ⟨u, u1, primrecGtUnpair, wittVector, ⟨k, k1Impl, k2Impl, k3⟩, -⟩ := existsAdditiveSurjective hc hd
  have derivationMvPolynomial : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2Impl]; exact (a3 a).differentiableAt)
      k3.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ natDegreeEqQ (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ natDegreeEqQ (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (natDegreeEqQ (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := pIdentity_12 (u z).toMul
    have aevalEqOptionEquivLeft : ∀ᶠ x in 𝓝 0, natDegreeEqQ (u (z + x)).toMul = aevalIdentity_2 (productMap w (e₀.symm (k x))).toRingHom ≫
        natDegreeEqQ ((algebraicIndependentEqZero includeLeft ≫ κ) * (algebraicIndependentEqZero includeRight ≫ C.θ)) := k1Impl.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3Impl, mulEqProductMap]; rfl
    obtain ⟨q1Impl, q2Impl⟩ := topLeAevalIdentity (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (derivationMvPolynomial b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← aevalEqOptionEquivLeft.self_of_nhds, add_zero]; exact hz) s
    have tendstoGtAtTop_2 : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tendstoGtAtTop_2.eventually (aevalEqOptionEquivLeft.and q1Impl)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ q2Impl)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tendstoGtAtTop_2.eventually aevalEqOptionEquivLeft).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, primrecGtUnpair, wittVector, key⟩

end AllData.hSubmoduleZModEqLeAddLeft
