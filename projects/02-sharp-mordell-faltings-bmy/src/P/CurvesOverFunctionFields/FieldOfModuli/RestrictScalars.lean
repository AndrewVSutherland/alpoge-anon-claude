import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.OfRingEquivApplyProdNbijTheory

open IntermediateField Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem uniqueEq (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) {σ : Ω → Ω} {j j' : F ≃+* F}
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hj' : ∀ c, j' (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j = j' := by
  have h := hA (AlgEquiv.ofRingEquiv (f := j.trans j'.symm) fun c => by
    rw [RingEquiv.trans_apply, hj, RingEquiv.symm_apply_eq, hj'])
  ext f
  have hf := DFunLike.congr_fun h f
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.one_apply] at hf
  exact (RingEquiv.symm_apply_eq _).mp hf

variable (F) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (N : GenElimCondition L t)

def specCoordBlowupChartRing (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, AbsoluteValueCastCondition F γ) (γ : Ω ≃ₐ[N.1] Ω) : F ≃+* F := (hL γ).choose

theorem algebraMapIdentity_630 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, AbsoluteValueCastCondition F γ) (γ : Ω ≃ₐ[N.1] Ω) (c : Ω) :
    specCoordBlowupChartRing F N hL γ (algebraMap Ω F c) = algebraMap Ω F (γ c) :=
  (hL γ).choose_spec c

def toFunMapOne_10 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, AbsoluteValueCastCondition F γ) :
    (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F) where
  toFun := specCoordBlowupChartRing F N hL
  map_one' := uniqueEq hA (algebraMapIdentity_630 F N hL 1) fun c => rfl
  map_mul' γ δ := uniqueEq hA (algebraMapIdentity_630 F N hL (γ * δ)) fun c => by
    show specCoordBlowupChartRing F N hL γ (specCoordBlowupChartRing F N hL δ _) = _
    rw [algebraMapIdentity_630, algebraMapIdentity_630]
    rfl

variable {F N}
variable (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, AbsoluteValueCastCondition F γ)

theorem mulIdentity_1073 (γ δ : Ω ≃ₐ[N.1] Ω) (y : F) :
    toFunMapOne_10 F N hA hL γ (toFunMapOne_10 F N hA hL δ y) = toFunMapOne_10 F N hA hL (γ * δ) y := by
  rw [map_mul]
  rfl

theorem yIdentity_72 (γ : Ω ≃ₐ[N.1] Ω) (y : F) :
    toFunMapOne_10 F N hA hL γ⁻¹ (toFunMapOne_10 F N hA hL γ y) = y := by
  rw [mulIdentity_1073, inv_mul_cancel, map_one]
  rfl

theorem continuousInProof_28 [IrreducibleSubmoduleCondition Ω F] (hB : ElimInrCondition L t) (hD : TendstoHeightPushCondition) (f : F) :
    ∃ N' : GenElimCondition L t, ∀ γ : Ω ≃ₐ[N.1] Ω, (∀ a ∈ N'.1, γ a = a) → toFunMapOne_10 F N hA hL γ f = f := by
  obtain ⟨s, hs⟩ := hD Ω F f
  have := hB.alg
  refine ⟨⟨adjoin L⟮t⟯ (s : Set Ω), finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, fun γ hγ => ?_⟩
  obtain ⟨j, hj, castGt_2⟩ := hs γ.toRingEquiv fun c hc => hγ c (subset_adjoin _ _ hc)
  have he : toFunMapOne_10 F N hA hL γ = j := uniqueEq hA (σ := γ) (algebraMapIdentity_630 F N hL γ) fun c => hj c
  rw [he, castGt_2]

def restrictScalarsInProof_2 (N' : GenElimCondition L t) (γ : Ω ≃ₐ[N.1] Ω) : N'.1 →ₐ[L⟮t⟯] Ω :=
  ((γ.restrictScalars L⟮t⟯ : Ω ≃ₐ[L⟮t⟯] Ω) : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val

theorem rangeGt_6 [IrreducibleSubmoduleCondition Ω F] (hB : ElimInrCondition L t) (hD : TendstoHeightPushCondition) (x : F) :
    (Set.range fun γ : Ω ≃ₐ[N.1] Ω => toFunMapOne_10 F N hA hL γ x).Finite := by
  obtain ⟨N', hN'⟩ := continuousInProof_28 hA hL hB hD x
  have := N'.2
  have key : ∀ γ δ, restrictScalarsInProof_2 N' γ = restrictScalarsInProof_2 N' δ →
      toFunMapOne_10 F N hA hL γ x = toFunMapOne_10 F N hA hL δ x := by
    intro γ δ h
    have h1 : ∀ a ∈ N'.1, (δ⁻¹ * γ) a = a := by
      intro a ha
      have hMulEqOne_6 : γ a = δ a := DFunLike.congr_fun h ⟨a, ha⟩
      show δ.symm (γ a) = a
      rw [hMulEqOne_6, AlgEquiv.symm_apply_apply]
    have e : γ = δ * (δ⁻¹ * γ) := (mul_inv_cancel_left δ γ).symm
    rw [e, ← mulIdentity_1073, hN' _ h1]
  let φ : (N'.1 →ₐ[L⟮t⟯] Ω) → F := fun ψ =>
    toFunMapOne_10 F N hA hL (Classical.epsilon fun γ => restrictScalarsInProof_2 N' γ = ψ) x
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨restrictScalarsInProof_2 N' γ, key _ _ (Classical.epsilon_spec (p := fun δ => restrictScalarsInProof_2 N' δ = restrictScalarsInProof_2 N' γ) ⟨γ, rfl⟩)⟩

theorem algebraMapEqY_8 [IrreducibleSubmoduleCondition Ω F] (hB : ElimInrCondition L t) (hD : TendstoHeightPushCondition) :
    ∃ y : F, (∀ c : Ω, y ≠ algebraMap Ω F c) ∧ ∀ γ, toFunMapOne_10 F N hA hL γ y = y := by
  obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := Ω) (F := F)
  set O := (rangeGt_6 hA hL hB hD x).toFinset with hO
  have hmem : ∀ y, y ∈ O ↔ ∃ γ, toFunMapOne_10 F N hA hL γ x = y := fun y => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  set P : F[X] := ∏ y ∈ O, (X - C y) with hP
  have hmonImpl : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have oneLeExpExp : P.eval x = 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_eq_zero ((hmem x).2 ⟨1, by rw [map_one]; rfl⟩) ?_
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hfix : ∀ γ n, toFunMapOne_10 F N hA hL γ (P.coeff n) = P.coeff n := by
    intro γ n
    have hmapImpl : P.map (toFunMapOne_10 F N hA hL γ).toRingHom = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_nbij' (toFunMapOne_10 F N hA hL γ) (toFunMapOne_10 F N hA hL γ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ * δ, (mulIdentity_1073 hA hL γ δ x).symm⟩
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ⁻¹ * δ, (mulIdentity_1073 hA hL γ⁻¹ δ x).symm⟩
      · intro y _
        exact yIdentity_72 hA hL γ y
      · intro y _
        have hi := yIdentity_72 hA hL γ⁻¹ y
        rwa [inv_inv] at hi
      · intro y _
        rfl
    have hc := congrArg (fun p : F[X] => p.coeff n) hmapImpl
    rw [coeff_map] at hc
    exact hc
  by_cases hc : ∀ n, P.coeff n ∈ Set.range (algebraMap Ω F)
  · exfalso
    obtain ⟨Q, hQ, -, isMaximalInProof_12⟩ :=
      lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap Ω F) P).2 hc) hmonImpl
    apply hx
    refine ⟨Q, isMaximalInProof_12.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hQ, oneLeExpExp]
  · simp only [not_forall] at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨P.coeff n, fun c h => hn ⟨c, h.symm⟩, fun γ => hfix γ n⟩

end OfRingEquivApplyProdNbijTheory

open OfRingEquivApplyProdNbijTheory in
theorem coreCondition_15 : CoreCondition_4 := by
  intro extInProof_5 hD L Ω F _ _ _ _ _ _ t hB N hA hL
  obtain ⟨y, hy, hfix⟩ := algebraMapEqY_8 hA hL hB hD
  obtain ⟨D, hD1⟩ := extInProof_5.frameCondition Ω F y hy
  exact ⟨⟨N, ⟨y, D, hD1⟩, toFunMapOne_10 F N hA hL, algebraMapIdentity_630 F N hL, hfix, continuousInProof_28 hA hL hB hD⟩, rfl⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli
