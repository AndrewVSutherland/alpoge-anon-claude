import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ComplexityPropagation.Subgroup

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.BasIsIntegrallyClosedDvdTheory
open PureShimura PureShimura.LT.A Matrix PureShimuraBounds.AckLeAckLtAckRightTheory
variable {F G : Sc} {R : ℕ} {σ τ ι : Type} [Fintype σ] {M : ι → Matrix τ σ ℂ} {x : σ → ℂ}
theorem cardEqLinearMap (lin : CardCondition_2 F) (b : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R) (m : ∀ a, subringInProof_5 R (M a)) (e : ∀ a, M a *ᵥ x = 0) :
    x ∈ Submodule.span ℂ {y | (∀ a, M a *ᵥ y = 0) ∧ submoduleInProof_32 (F R) y} := by
  refine Submodule.span_mono ?_ (((lin R σ (ι × τ) (of fun p => M p.1 p.2) 0 ⊤ b c
    (fun p => m p.1 p.2) fun _ => subringCard (b2Impl b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1 x (funext fun p => congrFun (e p.1) p.2))
  exact fun _ h => ⟨fun a => funext fun i => congrFun h.1 (a, i), h.2.1⟩
theorem submoduleEqM (lin : CardCondition_2 F) (b : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R) (m : ∀ a, subringInProof_5 R (M a)) (v : ∀ a, submoduleInProof_32 R (M a *ᵥ x))
    (u : ∀ y, (∀ a, M a *ᵥ y = 0) → y = 0) : submoduleInProof_32 (F R) x := by
  obtain ⟨y, e, s, -⟩ := ((lin R σ (ι × τ) (of fun p => M p.1 p.2) (fun p => (M p.1 *ᵥ x) p.2) ⊤ b c
    (fun p => m p.1 p.2) fun p => v p.1 p.2).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  rwa [sub_eq_zero.1 (u (x - y) fun a => (mulVec_sub _ _ _).trans (sub_eq_zero.2 (funext fun i => (congrFun e (a, i)).symm)))]
theorem ext (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (h : WithTopCondition F G) (lin : CardCondition_2 F) (bas : NumberFieldMulVecCondition F) (evalEqPow : ProConditionCharPCondition F) : PtsMatrixCondition G := fun D E' r A P R s _ sp E cm le sf => by
  obtain ⟨s, subIsSymm⟩ := submoduleIff_6.1 s
  have g := h.1
  have b := containsSpecialLinear_2 g s.1
  have u : ∀ k, R ≤ F^[k] R := fun k => up g R 0 k
  have c : ∀ k, Fintype.card (Fin D.n) ≤ F^[k] R := fun k => (Fintype.card_fin _).trans_le (s.2.1.trans (u k))
  have t : ConstVarSaturationData D.L E A P.e P.f P.c := { triImpl P with toSubmoduleInProof_2 := fun i k => le ((triImpl P).toSubmoduleInProof_2 i k), memSupportIffCoeffSum := fun i k => le ((triImpl P).memSupportIffCoeffSum i k) }
  obtain ⟨π, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := continuousLinearMapProj D.mem P t cm
  obtain ⟨θ, hEMembership_2, ⟨Q, q0, q1Impl, q⟩, valueNeZero_6, hStarIdentity, valuationSubringInProof_117, T, -, T1, T2Impl⟩ := ((evalEqPow R E s.1 sf).2.2.2.2 cm).2.2
  obtain ⟨a, a'⟩ := elimIff D.mem p1 p2 p3Impl
  have efImpl : ∀ i, submoduleInProof_32 R (Sum.elim P.e P.f i) ∧ π (Sum.elim P.e P.f i) = Sum.elim P.e P.f i :=
    Sum.forall.2 ⟨fun i => ⟨(sp.2 i).1, p2 _ (submoduleMembership_5 i)⟩, fun i => ⟨(sp.2 i).2, p2 _ (submoduleMembership_9 i)⟩⟩
  have hMulBound_43 : ∀ x, submoduleInProof_32 R x → submoduleInProof_32 (F^[5] R) (π x) := fun x v =>
    submoduleEqM (F := F) (M := fun v : {v // submoduleInProof_32 (F^[2] R) v ∧ submoduleInProof_32 (F^[2] R) (π v)} => ad D.L ℂ v.1) lin (b 4) (c 4)
      (fun w => (subringInProof_73 g (s.mono (u 2)) w.2.1).mono (up g R 3 4))
      (fun w => (congrArg (submoduleInProof_32 _) (a w.1 x)).mpr (submoduleInProof_215 (F := F) g (s.mono (u 2)) w.2.2 (v.mono (u 2)))) fun y k => xEqZero_20 D.mem fun z => by
        have y0Impl : π y = 0 := (a' y).1 fun i => k ⟨_, (efImpl i).1.mono (u 2), (efImpl i).2.symm ▸ (efImpl i).1.mono (u 2)⟩
        have w1Impl : z - π z ∈ Submodule.span ℂ {y | (∀ i, ad D.L ℂ (Sum.elim P.e P.f i) *ᵥ y = 0) ∧ submoduleInProof_32 (F^[2] R) y} :=
          cardEqLinearMap (F := F) lin (b 1) (c 1) (fun i => subringInProof_73 (F := F) g s (efImpl i).1) ((a' _).2 (by rw [map_sub, p2 _ (p1 z), sub_self]))
        have w2Impl : B D.L y (z - π z) = 0 := (Submodule.span_le (p := LinearMap.ker (B D.L y))).2 (fun w m => (evalEqCoeff_2 _ _).trans (neg_eq_zero.2
          (k ⟨w, m.2, by rw [(a' w).1 m.1]; exact fun _ => subringCard (b2Impl (b 2))⟩))) w1Impl
        rwa [map_sub, a, y0Impl, map_zero, LinearMap.zero_apply, sub_zero] at w2Impl
  obtain ⟨n, hMulEqLeTrans, β, sβ⟩ := bas _ _ (LT.A.subgroupInProof_3 π θ (F R)) (b 7) (c 7) (by
    rintro _ ⟨k, l, j, rfl⟩ i
    refine subringMonoSubringCard (F := F) g (b 6) ?_ (subringMono (hMulBound_43 _ (submoduleSingle s.1 j) i) (up g R 5 6))
    have := prodMembership_2 (s := Finset.range k) (f := fun _ => θ) g (b 1) ((Finset.card_range k).trans_le l) fun _ _ => ⟨Q, q0, q1Impl, q⟩
    rw [Finset.prod_const, Finset.card_range] at this
    exact subringMono this (up g R 2 6))
  obtain ⟨L, φ, Θ, ι, ⟨e1, e2, e3Impl, e4, e5⟩, em, pt, isUnitEqMul, P', f1, f2, f3Impl, f4⟩ := existsMatrixMatrix_2 a2 D.mem P cm t p1 p2 p3Impl primrecGtPair primrecGt hEMembership_2 valueNeZero_6 hStarIdentity valuationSubringInProof_117 T1 T2Impl
    ((Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd valueNeZero_6 q.2) q0).trans q1Impl) β
  have hSubringIdentity_50 : subringInProof_5 (F^[8] R) Θ := fun i j => e1 i j ▸ sβ j i
  have smImpl : ∀ v, (∀ ρ, submoduleInProof_32 (F^[10] R) (Θ *ᵥ S ρ v)) → submoduleInProof_32 (F^[11] R) v := fun v k =>
    submoduleEqM (F := F) (M := fun ρ : valuationSubringArithmeticAction => Θ.map ρ.symm) lin (b 10) ((Fintype.card_fin _).trans_le (hMulEqLeTrans.trans (up g R 8 10)))
      (fun ρ => (hSubringIdentity_50.map ρ.symm.toRingHom).mono (up g R 8 10))
      (fun ρ i => by rw [← xIdentity_12 ρ v, ← mulVecDotProductEq_5]; exact algebraMapIff_2 ρ.symm.toRingHom (k ρ i))
      fun y k => e2 y fun ρ => by_contra fun d => valueNeZero_22 (σ := ρ.symm) d (by rw [mulVecDotProductEq_5, xIdentity_12, k])
  have s1 : ∀ {k} (ρ : valuationSubringArithmeticAction) (j : Fin k), S ρ (Pi.single j 1) = Pi.single j 1 := fun ρ j => singleIdentity_12 j ▸ mapIntCastMapRatCastEq ρ _
  have existsEqNegOfNatSmul := (Int.castRingHom ℂ).injective_int
  have subalgebraInProof_272 : subringInProof_5 (F^[11] R) φ := fun i j => memLiftsLiftsIffCoeffLifts (Int.castRingHom ℂ) existsEqNegOfNatSmul (by
    have := smImpl (matrixInProof_49 φ *ᵥ Pi.single j 1) (fun ρ => by rw [e4, s1]; exact (hMulBound_43 _ (submoduleSingle s.1 j)).mono (up g R 5 10)) i
    rwa [mulVec_single_one] at this)
  have sι : ∀ x, submoduleInProof_32 R x → submoduleInProof_32 (G R) (ι x) := fun x v => (smImpl _ fun ρ => by
    rw [e5]
    split_ifs
    exacts [(hMulBound_43 _ fun i => algebraMapIff_2 ρ.toRingHom (v i)).mono (up g R 5 10), fun _ => subringCard (b2Impl (b 10))]).mono (h.valuationBound_10 R 11)
  have sc : ∀ i k j, IsAlgebraicSubringCondition (F^[11] R) (L.c i k j : ℂ) := fun i k j => by
    have := smImpl (B L (Pi.single i 1) (Pi.single j 1)) (fun ρ => by
      rw [e3Impl, s1, s1, mulVec_single_one, mulVec_single_one]
      exact submoduleInProof_215 (F := F) g (s.mono (u 8)) (hSubringIdentity_50 · i) (hSubringIdentity_50 · j)) k
    simpa [fderivIdentityEvalEq, ad, Pi.single_apply] using this
  refine ⟨⟨n, L, _, pt⟩, φ, submoduleIff_6.2 ⟨submoduleInProof_25.mono (h.valuationBound_10 R 11) ⟨b 11, hMulEqLeTrans.trans (up g R 8 11), fun i k j => rBound_9 (memLiftsLiftsIffCoeffLifts (Int.castRingHom ℂ) existsEqNegOfNatSmul (sc i k j))⟩,
    (submoduleInProof_157 g (b 11) (c 11) (subalgebraInProof_272.map (Int.castRingHom ℝ)) (subIsSymm.mono (u 11))).mono (h.valuationBound_10 R 12)⟩, subalgebraInProof_272.mono (h.valuationBound_10 R 11), em, rfl,
    isUnitEqMul.trans (Submodule.span_mono ?_), P', f1, f2, sf.mono (h.valuationBound_10 R 0), fun i => ?_⟩
  · exact fun _ ⟨ω, x, p, q⟩ => ⟨ω, p, x, q⟩
  rw [f3Impl, f4]
  exact (sp.2 i).imp (sι _) (sι _)
end PureShimuraBounds.ComplexityBounds.BasIsIntegrallyClosedDvdTheory
