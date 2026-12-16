import P.FunctionFieldValuations.GaussValuationExtensions.Approx

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V Polynomial IntermediateField IsLocalRing Module AboveAdjoinSimpleTheory

theorem pairIdentityIsAlgebraicZero (h : LiftLiftContractData) : OrderCoeffCondition := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have pairIdentity : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, hHcell, hClosure_2, hClosure, -, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, -, hcoordEach_2, -, subgroupInProof_18, -, -⟩ := h.closure K L ⊤ (fun _ => trivial) f⁻¹ (AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory.submonoidEnd.mk hf).fderivIdentity.tr
  have hSubringSubring : ∀ x ∈ subringInProof_23 (⊤ : Subring K) f⁻¹, ∃ q : K[X], TraceAevalCondition f⁻¹ x q := fun x hx =>
    (subgroupInProof_18 x hx).imp fun _ hp => hp.1
  obtain ⟨-, -, β, p, i, hβ, hp, hunit, -⟩ := h.frame K L W hW f hf
  have hb := h.basic K L W hW
  have hfc : ∀ V ∈ isReducedCompleteOrthogonal W f, f ∈ V.V := fun V hV => hV.1
  have hred : ∀ V ∈ isReducedCompleteOrthogonal W f, Transcendental (ResidueField W) (V.polynomialIdentity f) := fun V hV =>
    ((hb.2.2.1 V).2.2.1 f).1 hV
  have hSubringIdentity_30 : ∀ m, ∀ x ∈ submoduleInProof_106 W f m, x ∈ subringInProof_23 W.toSubring f := fun m x hx => by
    refine (hClosure_2 x).2 ⟨(hHcell x).2 fun Q hQ => ?_, hx.2⟩
    have e := withZeroEqMax pairIdentity Q
    rw [max_eq_left hQ, WithZero.exp_eq_one] at e
    have := (withZeroIff.1 hx.1) Q
    rwa [Finsupp.smul_apply, e, smul_zero, WithZero.exp_zero] at this
  have faceInProof_4 : ∀ x ∈ subringInProof_23 W.toSubring f, ∀ a, ∃ P : W[X], TraceAevalCondition f (x * β a) (P.map (algebraMap W K)) :=
    fun x hx a => by
      obtain ⟨q, hq, hqW⟩ := hClosure _ (mul_mem hx (hβ a))
      obtain ⟨P, rfl⟩ := algebraMapEqQ hqW
      exact ⟨P, hq⟩
  have elimEqAeval : ∀ a a', ∃ P : W[X], P.map (algebraMap W K) = p a a' := fun a a' => by
    obtain ⟨q, hq, hqW⟩ := hClosure _ (mul_mem (hβ a) (hβ a'))
    obtain ⟨P, rfl⟩ := algebraMapEqQ hqW
    exact ⟨P, pEqQ_15 f hf hq (hp a a')⟩
  choose p' hp' using elimEqAeval
  have hpmImpl : ∀ a a', TraceAevalCondition f (β a * β a') ((p' a a').map (algebraMap W K)) := fun a a' => (hp' a a').symm ▸ hp a a'
  have hdetImpl : (Matrix.of p').det.map (algebraMap W K) = p.det := by
    have := RingHom.map_det (mapRingHom (algebraMap W K)) (Matrix.of p')
    rw [coe_mapRingHom] at this
    rw [this]; congr 1; exact Matrix.ext fun a a' => hp' a a'
  have hD : (Matrix.of p').det.map (residue W) ≠ 0 := by
    obtain ⟨c0, -, continuousAtGtOfReal⟩ := hunit
    intro e
    have e1 := congrArg (fun q => q.coeff i) e
    simp only [coeff_map, coeff_zero] at e1
    have e2 : (((Matrix.of p').det.coeff i : W) : K) = p.det.coeff i := by
      rw [← hdetImpl, coeff_map]; rfl
    have hu : IsUnit ((Matrix.of p').det.coeff i) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, continuousAtGtOfReal⟩, Subtype.ext ?_⟩
      change ((Matrix.of p').det.coeff i : K) * (p.det.coeff i)⁻¹ = 1
      rw [e2, mul_inv_cancel₀ c0]
    exact (IsLocalRing.notMem_maximalIdeal.2 hu) ((IsLocalRing.residue_eq_zero_iff _).1 e1)
  have hExpEqOne : ∀ a, ∃ c : ℕ, β a ∈ pImpl (c • (natDegreeBound K f)⁻) := fun a =>
    xMembership_35 pairIdentity ((hHcell _).1 ((hClosure_2 _).1 (hβ a)).1)
  choose c hc using hExpEqOne
  set C := Finset.univ.sup c
  have hC : ∀ a, β a ∈ pImpl (C • (natDegreeBound K f)⁻) := fun a => withZeroExpLeExpLe (fun P => by
    have h0 := (subtypeIdentity_3 (k := K) pairIdentity).valueNonneg_3 P
    have h1 : c a ≤ C := Finset.le_sup (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0) (hc a)
  obtain ⟨n₀, hn₀⟩ := submoduleIdentity (C := C) (T W f β) (fun n v hvImpl a => natDegreeLeAdd W f β hf hcoordEach_2 hSubringSubring hC hvImpl a)
    (fun n => unfoldContainsSpecialLinearLe W f β pairIdentity) (fun n v hvImpl => residueFieldMemAdd W f β pairIdentity hfc hvImpl)
  have weierstrassPIdentity : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → L),
      LinearIndependent (ResidueField W) (fun i (V : isReducedCompleteOrthogonal W f) => V.1.polynomialIdentity (e i)) ∧
        ∀ x, OfEquivEquivCondition W.toSubring e x ↔ x ∈ submoduleInProof_106 W f n := fun n => by
    obtain ⟨e, -, -, h1, h2⟩ := h.lattice K L W hW f hf (pImpl (n • (natDegreeBound K f)⁻)) inferInstance
    exact ⟨_, e, h1, fun x => (h2 x).trans (submoduleIff_35 W f).symm⟩
  have step : ∀ n, n₀ ≤ n → submoduleInProof_106 W f (n + 1) ≤ submoduleInProof_106 W f n ⊔ (submoduleInProof_106 W f n).map (toFunMapAdd_11 W f) := fun n hn => by
    obtain ⟨r, e, h1, h2⟩ := weierstrassPIdentity (n + 1)
    refine sLeN h2 (fun x hx => ((submoduleIff_35 W f).1 hx).2) h1 fun x hx => ?_
    refine approx β pairIdentity hfc (fun w hw q hq hq0Impl V hV => ?_) (hn₀ n hn) hx (faceInProof_4 x (hSubringIdentity_30 _ x hx))
    exact polynomialIdentityEqZero_7 β (Matrix.of p') hpmImpl V (hfc V hV) (hred V hV) hD
      (fun a => ((hClosure_2 _).1 (hβ a)).2 V hV) (hw V hV) q hq hq0Impl
  obtain ⟨r, e₀, -, he₀⟩ := weierstrassPIdentity n₀
  refine ⟨Finset.univ.image e₀, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, argInProof⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← argInProof]
    exact hSubringIdentity_30 n₀ _ ((he₀ (e₀ j)).1 (toSubringInProof_3 W e₀ j))
  · obtain ⟨m, hm⟩ := xMembership_35 pairIdentity ((hHcell x).1 ((hClosure_2 x).1 hx).1)
    refine hmonoMonotoneNatOfLeSuccMem (submoduleInProof_106 W f) (fun n => submoduleBound_39 W f pairIdentity) step (fun x hx => (he₀ x).2 hx) _ (fun j => ?_) m x
      ((submoduleIff_35 W f).2 ⟨hm, ((hClosure_2 x).1 hx).2⟩)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e₀ (Finset.mem_univ j)))

end Arithmetic.FunctionFieldValuations
