import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer2

set_option autoImplicit false

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl

theorem ProjectiveVarieties.E.PolynomialIsAlgebraicCondition.projectiveVarietiesIdentity_2 {s N : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A)
    (F : ProjectiveVarieties.LieSubmoduleSubmoduleCondition_2 s N A) : ProjectiveVarieties.aevalInProof (g.map ψ) (map ψ F) = map ψ (ProjectiveVarieties.aevalInProof g F) := by
  unfold ProjectiveVarieties.aevalInProof
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp only [map_mul, map_X, aeval_X, map_sum, map_C, Matrix.map_apply]

theorem ProjectiveVarieties.E.projectiveVarieties_40 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → ProjectiveVarieties.E.SizedSizedTransferSearchData → ProjectiveVarieties.E.FinrankCondition_2 := by
  intro _ e
  obtain ⟨ofNatCond, h4, CharZeroIsAlgClosedCondition_2⟩ := e.searchInProof_9
  have matrixInProof_23 := e.searchInProof
  have fromBlocksIdentity := e.searchInProof_2
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((matrixInProof_23 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((matrixInProof_23 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have toXInProof : Computable fun σ => (σ + 1) ^ (σ * σ) := ((matrixInProof_23 _ _).2 (ad i0 (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → CardNatAbsCondition H x → CardNatAbsCondition H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => ofNatCond σ * ((σ + 1) ^ (σ * σ) + 1) + 0 + 1 + (σ + 1) ^ (σ * σ),
    ad (ad (ad (mu h4 (ad toXInProof (cs 1))) (cs 0)) (cs 1)) toXInProof, ?_⟩
  intro σ s N n d a b K _ _ F hσ _ _ k T p φ y τ H hKeyIdentity_3 hPowEqMapPow_2 H0 ⟨g, g', gg, elimMono, ac⟩ sz
  beta_reduce
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := finiteDimensionalIdentity φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := elimMono i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k =>
      (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have hComputable_15 : N ≤ σ := by omega
  have continuousLinearMapProj_2 : finrank ℚ L ≤ (σ + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hKeyIdentity_3) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul hComputable_15 hComputable_15))))
  generalize (σ + 1) ^ (σ * σ) = m at continuousLinearMapProj_2 ⊢
  have analyticAtInProof := (fromBlocksIdentity 0 0 _ 0 0 H H r1 H0).1
  have s2 : ∀ i, CardNatAbsCondition (valuationLePow 0 (finrank ℚ K) H) ((algebraMap K L ∘ τ) i) := fun i => mono analyticAtInProof
    ⟨(sz i).1.imp fun c q => ⟨q.1, q.2.1, by
      have := q.2.2.algebraMap (B := L)
      rwa [map_mul, map_natCast] at this⟩, fun j => (sz i).2 (j.comp (algebraMap K L))⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, continuousLinearMapProj_2.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((fromBlocksIdentity (ofNatCond σ) _ _ _ m H H r1 H0).2.2.2.2.2.2.1 continuousLinearMapProj_2).1.trans
      ((fromBlocksIdentity _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (CharZeroIsAlgClosedCondition_2 σ k hKeyIdentity_3 p hPowEqMapPow_2 L _ _ _ (H0.trans analyticAtInProof) s2 (((e.transfer _ L ℂ ψ 0 k 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [← map_map, ProjectiveVarieties.E.PolynomialIsAlgebraicCondition.projectiveVarietiesIdentity_2, coeff_map] at q
  exact q
