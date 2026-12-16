import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.DerivationsAtValuations.Mono
import P.ShafarevichVarieties.ComputableHeightBounds.SmoothHypersurfaces
import P.ShafarevichVarieties.DerivationsAtValuations.Tower

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces (DerivationMvPolynomialCondition CardNatAbsCondition)
open SmoothHypersurfaces.EffectiveFormImpl (valuationLePow)
open SmoothHypersurfaces.MatrixNatCastNatAbsTheory (comapEqOne_2 valuationIdentity_30)


theorem elimIdentityAevalMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CoeffAevalCondition → CoeffFinrankCondition_4 → MatrixCoeffCondition → FinrankDiscrCondition_4 := by
  intro o elimIdentity_3 ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₆, hJumpEqJumpLift, h6Impl⟩
  obtain ⟨diagonalInProof_6, hCBound_3, h5⟩ := elimIdentity_3.searchInProof_12
  have submoduleInProof_8 := o.aevalInProof
  have sh := o.smoothHypersurfaces_3
  have existsCastSubmatrix := o.globalInProof
  have fromBlocksIdentity := elimIdentity_3.searchInProof_2
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((elimIdentity_3.searchInProof f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((elimIdentity_3.searchInProof f g).2 a b).2.1
  refine ⟨fun σ => c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + diagonalInProof_6 σ + (σ + σ + 4)) +
      ((8 + 2 * (σ * (σ * σ))) * c₆ σ + 1),
    A (A (A (P k₃ (A (P .id .id) (.const 1))) (P k₄ (A .id (.const 1)))) (A (A (A hJumpEqJumpLift hJumpEqJumpLift) hCBound_3) (A (A .id .id) (.const 4))))
      (A (P (A (.const 8) (P (.const 2) (P .id (P .id .id)))) hJumpEqJumpLift) (.const 1)), ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF M H hM H1 hG ⟨L, _, _, _, g, hL, hS⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hY := one_le_mul_of_one_le_of_one_le a1 a2
  have hX := one_le_mul_of_one_le_of_one_le hY H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hY
  have l2Impl : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hY) H1
  beta_reduce
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X₀ at hX l1 l2Impl ⊢
  generalize hC : c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + diagonalInProof_6 σ + (σ + σ + 4)) = addSubgroupLam
  have finsuppAntidiagIffDegree := fun {c : ℕ} (l : c ≤ addSubgroupLam) {x : ℝ} (p : 1 ≤ x) (q : x ≤ X₀) => (fromBlocksIdentity c _ _ _ 0 x _ r1 p).2.2.1 l le_rfl q
  have oneLtValuation := fun {c : ℕ} (l : c ≤ addSubgroupLam) => (fromBlocksIdentity 0 0 _ 0 c _ 0 r1 hX).2.1.trans (finsuppAntidiagIffDegree l hX le_rfl)
  have x2Impl : (2 : ℝ) ≤ valuationLePow addSubgroupLam (finrank ℚ K) X₀ := Nat.cast_ofNat.symm.trans_le (oneLtValuation (c := 2) (by omega))
  have x1 := one_le_two.trans x2Impl
  have H2 : (1 : ℝ) ≤ valuationLePow (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ := hX.trans (fromBlocksIdentity _ 0 _ 0 0 _ 0 r1 hX).1
  have expLeNorm : c₆ σ * H ^ c₆ σ ≤ valuationLePow (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ :=
    (mul_le_mul (fromBlocksIdentity 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1 ((pow_le_pow_left₀ (zero_le_one.trans H1) (l1.trans (fromBlocksIdentity 0 0 _ 0 0 _ 0 r1 hX).1) _).trans
      (fromBlocksIdentity 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.2.2.2.1) (pow_nonneg (zero_le_one.trans H1) _)
      ((Nat.cast_nonneg _).trans (fromBlocksIdentity 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1)).trans (fromBlocksIdentity _ _ _ 0 0 _ 0 r1 hX).2.2.2.1
  have hSubmoduleLeM : ArithmeticActionMvPolynomial n d a b (map (algebraMap K L) F) := ((existsCastSubmatrix s N n d a b K F).2 L _).2 hF
  have idealIdentity := fun w => (((existsCastSubmatrix s N n d a b L _).1 hSubmoduleLeM).1 w).1
  obtain ⟨t, ht, -, hT⟩ := (h6Impl σ s N n d a b L _ hσ ha (idealIdentity g) H H1).2 hS
  have hb' : (t : L) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  rw [← ((submoduleInProof_8 s N L _).2.2.2.1 d hSubmoduleLeM.valueEqZero_17).2.1] at hT
  obtain ⟨h, submoduleGt_4⟩ : ∃ h : GL (Fin N) L, h.val = (t : L) • g.val := ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩, rfl⟩
  rw [← submoduleGt_4] at hT
  replace hT := fun α => NsmulGeneralLinearGroupTheory.mono (hT α) expLeNorm
  obtain ⟨D, hD, realInProof_52, hW⟩ := h4 σ s N n d a b L _ hσ ha (idealIdentity h) _ H2 hT
  obtain ⟨L', _, _, _, schemeInProof_20, hL'⟩ := SmoothHypersurfaces.UnitMulMemIffMemInvEqOneTheory.totalDegreeEqAeval _ L le_rfl
  let _ : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have := Fintype.ofFinite (L →ₐ[K] L')
  obtain ⟨d1, d2⟩ := CardAlgHomLeFinrankOfInjectiveTheory.card (L' := L') (N := N) hL (by omega)
  let ι := IsScalarTower.toAlgHom K L L'
  have z : ∀ p : (L →ₐ[K] L') × Fin N × Fin N,
      CardNatAbsCondition (valuationLePow addSubgroupLam (finrank ℚ K) X₀) (∑ k, ι ((h⁻¹).val p.2.1 k) * p.1 (h.val k p.2.2)) := by
    rintro ⟨τ, i, j⟩
    obtain ⟨E, _, _, _, _, ι', τ', e1, e2, hE⟩ := CardAlgHomLeFinrankOfInjectiveTheory.starIdentity ι τ
    have q := ((sh E _).2.2 L' _).1.2 (CardAlgHomLeFinrankOfInjectiveTheory.cardIdentityEqZero submoduleInProof_8 ι' τ' h F H2 hT (fun w => h3 σ s N n d a b E _ hσ ha
      (((existsCastSubmatrix s N n d a b L _).2 E _).2 (idealIdentity h)) w _ H2) i j)
    simp only [map_sum, map_mul, e1, e2] at q
    have le := ((fromBlocksIdentity (c₃ σ) (c₆ σ + (0 + c₆ σ) + 1) _ (finrank ℚ E) (σ * σ) _ 0 r1 hX).2.2.2.2.2.2.1 (by
      rw [← CardAlgHomLeFinrankOfInjectiveTheory.towerImpl K E, mul_comm]
      exact Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul d1 d1)))).1.trans (finsuppAntidiagIffDegree (by omega) hX le_rfl)
    exact ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩, fun e => (q.2 e).trans le⟩
  obtain ⟨u, u0, u1, primrecGtUnpair⟩ := NsmulGeneralLinearGroupTheory.den d2 (zero_le_one.trans x1) z
  have hF' : ArithmeticActionMvPolynomial n d a b (map (algebraMap K L') F) := ((existsCastSubmatrix s N n d a b K F).2 L' _).2 hF
  let h' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (ι : L →+* L') h
  have e3Impl : map (algebraMap L L') (aevalInProof h.val (map (algebraMap K L) F)) = aevalInProof h'.val (map (algebraMap K L') F) :=
    CardAlgHomLeFinrankOfInjectiveTheory.aevalEquivEqMinpoly submoduleInProof_8 ι h.val F
  obtain ⟨γ, hγ⟩ := h5 σ N (by omega) K L' h' u (M * D) _ u0 (Nat.mul_pos hM hD)
    (fun w i j => ⟨primrecGtUnpair ((w : L' →ₐ[K] L').comp ι, i, j), (z ((w : L' →ₐ[K] L').comp ι, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuationIdentity_30 O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := o.hGGIndep.1 L' O
    exact (o.globalInProof_7 s N n d a b L' O _ 1 h' ha hF.pos hF'.valueEqZero_17 (((o.globalInProof_2 s N n d a b K _ F hF.valueEqZero_17).2.2
      (hG _ (comapEqOne_2 O _ _ (by rw [map_natCast]; exact v1)))).2.2 L' O rfl)
      (by rw [Units.val_one, C_1, one_mul, ← e3Impl]; exact hW L' O v2)).2 rfl)
  obtain ⟨b1Impl, b2Impl⟩ := (fromBlocksIdentity (c₄ σ) (c₆ σ + (0 + c₆ σ) + 1) _ _ _ _ 0 r1 hX).2.2.2.2.2.2.1 hL
  have w1Impl := CardAlgHomLeFinrankOfInjectiveTheory.ackBound x2Impl (abs_nonneg (discr K : ℝ)) (finsuppAntidiagIffDegree (c := diagonalInProof_6 σ) (by omega) le_rfl hX)
    ((Nat.cast_le.2 hL').trans (b2Impl.trans (finsuppAntidiagIffDegree (by omega) hX le_rfl))) u1 (realInProof_52.trans (b1Impl.trans (finsuppAntidiagIffDegree (by omega) hX le_rfl)))
    (l2Impl.trans (fromBlocksIdentity addSubgroupLam 0 _ 0 0 _ 0 r1 hX).1)
  have w2Impl : valuationLePow addSubgroupLam (finrank ℚ K) X₀ ≤ valuationLePow addSubgroupLam (finrank ℚ K) X₀ ^ (8 + 2 * (σ * (σ * σ))) := le_self_pow₀ x1 (by omega)
  refine ⟨γ, fun α => ((sh K _).2.2 L' _).2.1 ?_⟩
  rw [← coeff_map, ((submoduleInProof_8 s N K F).2.2.2.2.2.1 L' (algebraMap K L')).1, ← NsmulGeneralLinearGroupTheory.aevalIdentity_201 submoduleInProof_8 h']
  refine NsmulGeneralLinearGroupTheory.mono ((h6Impl σ s N n d a b L' _ hσ ha (((existsCastSubmatrix s N n d a b L' _).1 hF').1 h').1 _ (x1.trans w2Impl)).1 _ (fun β => ?_)
    (fun i j => NsmulGeneralLinearGroupTheory.mono (hγ i j) w1Impl) α) (le_trans ?_ (fromBlocksIdentity addSubgroupLam 0 _ 0 _ _ 0 r1 hX).2.2.2.2.1)
  · rw [← e3Impl, coeff_map]
    exact NsmulGeneralLinearGroupTheory.mono (CardAlgHomLeFinrankOfInjectiveTheory.up (hT β) _) ((finsuppAntidiagIffDegree (by omega) hX le_rfl).trans w2Impl)
  · rw [← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (oneLtValuation (by omega)) (pow_nonneg (zero_le_one.trans x1) _)

end ProjectiveVarieties.E
