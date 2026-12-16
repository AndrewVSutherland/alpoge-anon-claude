import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open NodalFamilyLemmas

namespace ValuationSubringSubfieldDerivation
open NumberField Module Height

theorem infinitePlaceLeLogHeight_3 {E : Type} [Field E] [NumberField E] (g : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v g)⁻¹) ≤ logHeight₁ g := by
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [map_inv₀, Real.posLog_eq_log_max_one (x := (v g)⁻¹) (inv_nonneg.2 (v.1.nonneg g))]

theorem logIdentity_21 {ι : Type} (Z : Finset ι) (x : ι → ℝ) (c δ : ℝ) (hc : 1 ≤ c) :
    Real.log (2 * (c * ∏ z ∈ Z, (max 1 (x z)⁻¹) ^ δ)) =
      Real.log 2 + Real.log c + δ * ∑ z ∈ Z, Real.log (max 1 (x z)⁻¹) := by
  have hp : ∀ z ∈ Z, (max 1 (x z)⁻¹) ^ δ ≠ 0 := fun z _ =>
    (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) δ).ne'
  rw [Real.log_mul two_ne_zero (mul_ne_zero (by linarith) (Finset.prod_ne_zero_iff.2 hp)),
    Real.log_mul (by linarith) (Finset.prod_ne_zero_iff.2 hp), Real.log_prod hp, Finset.mul_sum]
  simp only [Real.log_rpow (lt_max_of_lt_left one_pos)]
  ring

theorem smoothCurveIdentity {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : power F m (a • ω) = a ^ m • power F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, power] using h

theorem valueEqZero_275 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    power F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

theorem aevalInProof_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (H : ℝ) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K × F, CardCondition_8 τ M H z ∧ ArithmeticSmoothCurveCondition_8 {x | (N : K) * x ∈ W} m s z) :
    IsLogarithmic (((N : K) * s) • power F m (KaehlerDifferential.D F K τ)) v := by
  intro W hvImpl
  obtain ⟨⟨u, d, g⟩, ⟨hD, hd, -⟩, hf⟩ := hW W hvImpl
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.elim (·.2.1) (·.2.1), u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, valueEqZero_275]
  · rw [hD, smul_smul, smoothCurveIdentity, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem rangeEqIdeal : OpensConditionArithmeticCondition_3 := by
  intro G mass logInProof m k M N hm
  have gauge := G.restrictInProof_21
  have compare := G.restrictInProof_12
  have param := G.restrictInProof_110
  have scale := G.tNeAlgebraMap_2
  have hδ : (0 : ℝ) < 1 := one_pos
  obtain ⟨δ', liftDerivationOfKerEqSpanCoord⟩ : ∃ δ' : ℝ, δ' = 1 / (k * m * M + 1) := ⟨_, rfl⟩
  have injRingHom : (0 : ℝ) ≤ k * m * M := by positivity
  have hLe_2 : 0 < δ' := liftDerivationOfKerEqSpanCoord ▸ div_pos hδ (by linarith)
  have hUnivIdentity_4 : (k * m * M : ℝ) * δ' ≤ 1 := by
    rw [liftDerivationOfKerEqSpanCoord, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c₀, hc₀, hENNRealGt⟩ := mass m M N δ' hm hLe_2
  refine ⟨k * m * (Real.log 2 + Real.log c₀) + (k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b H h ha hb hdescInProof_4 hcan
  obtain ⟨τ, l, Y, Z, R, hτ, hl, hY, hYLeS, hZImpl, hZc, hR, nhdsInProof, elimSym_2⟩ := hdescInProof_4
  have hH : 0 ≤ H := (Finset.sum_nonneg fun x _ => zero_le_logHeight₁ x).trans nhdsInProof
  have logHeightInProof_9 : IsFunctionFieldImpl E C.field := (G.words' E C).1
  have htrImpl : Transcendental E τ := (param E C x τ hτ).1
  choose y hYEqSingle hyjImpl infinitePlaceInProof_48 using fun v : InfinitePlace E =>
    elimSym_2 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' hMemUnionLeftIdentity_4 finitePlace_26 finitePlace_27 using fun v : FinitePlace E =>
    elimSym_2 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  choose ρ hρ hyjImpl using hyjImpl
  choose ρ' hLamBound_4 finitePlace_26 using finitePlace_26
  obtain ⟨A, hA⟩ : ∃ A : InfinitePlace E → ℝ, ∀ v, A v = c₀ * ∏ z ∈ Z, (max 1 (v z.2.2)⁻¹) ^ δ' :=
    ⟨_, fun _ => rfl⟩
  have hA1 : ∀ v, 1 ≤ A v := fun v => by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hc₀
      (Finset.one_le_prod₀ fun z _ => Real.one_le_rpow (le_max_left _ _) hLe_2.le)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, hMemUnionLeftIdentity_4 v, rfl⟩)
  have hInfinitePlaceIdentity_12 : ∀ v : InfinitePlace E, ∀ σ, InfinitePlace.mk σ = v →
      embeddingInProof σ m (y v).1 τ ≤ ENNReal.ofReal (A v) := by
    intro v σ hσ
    have key := hENNRealGt E C.field logHeightInProof_9 σ τ (y v).1 H Z htrImpl hZImpl hZc fun χ =>
      infinitePlaceInProof_48 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have heImpl : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact heImpl
    subst hσ
    rw [hA]
    simpa only [InfinitePlace.apply] using key
  have hscImpl := scale E C x T m N h τ (fun v => (y v).1) (fun v => (y v).2) (fun v => (y' v).1)
    (fun v => (y' v).2) A hm N.pos hcan hτ hfin (fun v => ⟨hYLeS _ (hYEqSingle v), hA1 v, hInfinitePlaceIdentity_12 v⟩)
    fun v => ⟨hYLeS _ (hMemUnionLeftIdentity_4 v), aevalInProof_2 v.1 m M N τ (y' v).1 H fun W hW => by
      obtain ⟨z, hz, hfz⟩ := finitePlace_27 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
        ((gauge C.field).1 W) fun M' e he => by
          have := (hW (((M' : ℕ) : E) * e)).2 he
          show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
          simpa only [map_mul, map_natCast] using this
      exact ⟨z, hZc z hz, hfz⟩⟩
  have hcmp := compare E n n' m k N a b l (fun v => (y v).2 / ρ v) (fun v => (y' v).2 / ρ' v) hm N.pos ha hb hl
    ((hfin.image2 (· / ·) R.finite_toSet).subset (Set.range_subset_iff.2 fun v => ⟨_, ⟨v, rfl⟩, _, hLamBound_4 v, rfl⟩))
    (fun v => ⟨div_ne_zero (hYLeS _ (hYEqSingle v)).2.2 (ne_of_mem_of_not_mem (hρ v) hR), by
      obtain ⟨j, hj⟩ := hyjImpl v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨div_ne_zero (hYLeS _ (hMemUnionLeftIdentity_4 v)).2.2 (ne_of_mem_of_not_mem (hLamBound_4 v) hR), finitePlace_26 v⟩
  have s0 := mul_le_mul_of_nonneg_left ((logInProof E R _ ρ _ ρ' hR (fun v => ⟨(hYLeS _ (hYEqSingle v)).2.2, hρ v⟩)
    (fun v => ⟨(hYLeS _ (hMemUnionLeftIdentity_4 v)).2.2, hLamBound_4 v⟩) hfin).trans (add_le_add le_rfl nhdsInProof)) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hT : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) ≤
      finrank ℚ E * (Real.log 2 + Real.log c₀) + δ' * (M * H) := by
    have e1 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) = v.mult *
        (Real.log 2 + Real.log c₀) + δ' * ∑ z ∈ Z, v.mult * Real.log (max 1 (v z.2.2)⁻¹) := by
      intro v
      rw [hA, logIdentity_21 Z (fun z => v z.2.2) c₀ δ' hc₀, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hsmImpl : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.sum_mul, hsmImpl,
      ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hLe_2.le)
    calc ∑ z ∈ Z, ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v z.2.2)⁻¹)
        ≤ ∑ _z ∈ Z, H := Finset.sum_le_sum fun z hz => (infinitePlaceLeLogHeight_3 z.2.2).trans (hZc z hz).2.2.2.2
      _ = Z.card * H := by simp
      _ ≤ M * H := by gcongr
  have s1 := mul_le_mul_of_nonneg_left hscImpl (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have s2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ k * m)
  have s3Impl := mul_le_mul_of_nonneg_right hUnivIdentity_4 hH
  linarith

end ValuationSubringSubfieldDerivation

theorem gaugeInProof : OpensConditionArithmeticCondition_3 := ValuationSubringSubfieldDerivation.rangeEqIdeal

end Arithmetic.SmoothCurve.FamilyHeightBounds
