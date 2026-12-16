module

public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition7
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CastToBlocks

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex Filter Topology

variable {g : ℕ}

private def expInProof_75 (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem addEqExp_9 {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 M τ (w + (M : ℂ) • toAffinePoint_3 τ a b) c =
      expInProof_75 M a τ w * expInProof_2 M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • toAffinePoint_3 τ a b = toAffinePoint_3 τ (M • a) (M • b) := by
    simp only [toAffinePoint_3, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, cexpIdentityTsumMulLeft g M τ w _ _ c hτ, expInProof_75, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem continuousAtInProof {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    ContinuousAt (matrixInProof_64 γ) τ := by
  have hden : Continuous (matrixInProof_87 γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (matrixInProof_87 γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (castToBlocks_3 g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (matrixInProof_87 γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem expGt_14 (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      expInProof_75 M a x.1 x.2 := by
  unfold expInProof_75
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem haffineLeRfl : ArithmeticAbelianHeightsCondition_343 := by
  intro hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl hX hC g
  obtain ⟨K, hK, hExpSymNonneg⟩ := matrixIdentity_375 hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hdivImpl τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨matrixInProof_967, logDetEqMax, s, r⟩ := p
  change SiegelImpl matrixInProof_967 at hp
  have hMBound_9 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ hdivImpl
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ hdivImpl
  have hDvdTransIdentity_4 : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ hdivImpl
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM hMBound_9
  have hM0Impl : M ≠ 0 := hM.ne'
  have hOneBound_24 : ∀ c, s * expInProof_2 M matrixInProof_967 0 c = expInProof_2 M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [elimInProof_13, elimInProof_14, expInProof_4, expInProof] using this
  have hOneBound_31 : ∀ c, r * expInProof_2 M matrixInProof_967 logDetEqMax c = expInProof_2 M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [elimInProof_13, elimInProof_14] using this
  let c₀ : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM hMBound_9 hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [expInProof]
    rw [← hOneBound_24 c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← hOneBound_31 c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, inrInrInl⟩ := hExpSymNonneg M hM hKM matrixInProof_967 τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, expInProof]
      rw [hOneBound_24 c]⟩
  obtain ⟨hCenEqLinearMap, A, h, hInfinitePlace, hA, hh, hθ⟩ := hT M hM hDvdTransIdentity_4 hMBound_9 γ hγ hcong
  have hAevalDistinct_3 : ∀ τ', SiegelImpl τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (matrixInProof_967, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (hAevalDistinct_3 matrixInProof_967 hp 0)
  have key : ∀ c, hCenEqLinearMap c = e := by
    intro c
    obtain ⟨c', hValuationIff, hNeInProof⟩ := hC g 2 M matrixInProof_967 c le_rfl hM hMBound_9 hp
    rw [hInfinitePlace c c' hValuationIff, he, eq_div_iff (hAevalDistinct_3 matrixInProof_967 hp 0)]
    simp only [expInProof] at hNeInProof
    apply mul_right_cancel₀ hNeInProof
    have := (hθ matrixInProof_967 hp 0).2 c'
    rw [mulVec_zero, ← inrInrInl] at this
    rw [hOneBound_24 c', this]
    ring
  have hθs : ∀ c, expInProof_2 M τ (A matrixInProof_967 *ᵥ logDetEqMax) c =
      h (matrixInProof_967, logDetEqMax) * e / r * expInProof_2 M τ z₀ c := by
    intro c
    have := (hθ matrixInProof_967 hp logDetEqMax).2 c
    rw [← inrInrInl, key c] at this
    rw [this, ← hOneBound_31 c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A matrixInProof_967 *ᵥ logDetEqMax) hM2 hτ
    ⟨h (matrixInProof_967, logDetEqMax) * e / r, div_ne_zero (mul_ne_zero (hAevalDistinct_3 matrixInProof_967 hp logDetEqMax) he0) hr,
      funext fun c => by
        simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have hRangeFilter : expInProof_75 M a τ z₀ = h (matrixInProof_967, logDetEqMax) * e / r := by
    have h₁ := hθs c₂
    rw [hab, addEqExp_9 hM0Impl hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨hMatrix_30, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => matrixInProof_64 γ q.1 := ⟨_, rfl⟩
  obtain ⟨subringInProof_8, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • toAffinePoint_3 (hMatrix_30 q) a b := ⟨_, rfl⟩
  obtain ⟨fs, hfsImpl⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * expInProof_75 M a (hMatrix_30 q) (subringInProof_8 q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | SiegelImpl q.1} with hSdef
  have hpS : (matrixInProof_967, logDetEqMax, s, r) ∈ S := hp
  have hValuationEqBy_16 : hMatrix_30 (matrixInProof_967, logDetEqMax, s, r) = τ := by rw [hfτ, inrInrInl]
  have evalIff_4 : subringInProof_8 (matrixInProof_967, logDetEqMax, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← inrInrInl, hab, add_sub_cancel_right]
  have sumLeIsNonarchimedean : fs (matrixInProof_967, logDetEqMax, s, r) = 1 := by
    rw [hfsImpl]
    simp only
    rw [he]
    field_simp [hAevalDistinct_3 matrixInProof_967 hp 0]
  have vr : fr (matrixInProof_967, logDetEqMax, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [hValuationEqBy_16, evalIff_4, hRangeFilter]
    field_simp [hAevalDistinct_3 matrixInProof_967 hp logDetEqMax]
  have cardEqD : ContinuousWithinAt hMatrix_30 S (matrixInProof_967, logDetEqMax, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (matrixInProof_967, logDetEqMax, s, r)) (continuousAtInProof hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have isAdicCompleteIdeal_2 : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (matrixInProof_967, logDetEqMax, s, r) :=
    (hA matrixInProof_967 hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have zeroLocusGt : ContinuousWithinAt subringInProof_8 S (matrixInProof_967, logDetEqMax, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (matrixInProof_967, logDetEqMax, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (isAdicCompleteIdeal_2.prodMk continuous_snd.fst.continuousWithinAt)
    have submoduleSpanInProof_52 : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => toAffinePoint_3 σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have hContinuousWithinAtIdentity_2 : ContinuousWithinAt (fun q => toAffinePoint_3 (hMatrix_30 q) a b) S (matrixInProof_967, logDetEqMax, s, r) :=
      submoduleSpanInProof_52.continuousAt.comp_continuousWithinAt cardEqD
    exact hmul.sub (hContinuousWithinAtIdentity_2.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (matrixInProof_967, logDetEqMax, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (matrixInProof_967, logDetEqMax, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (matrixInProof_967, logDetEqMax, s, r))
      (hh (matrixInProof_967, w (matrixInProof_967, logDetEqMax, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (matrixInProof_967, logDetEqMax, s, r) := by
    rw [hfsImpl]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (hAevalDistinct_3 matrixInProof_967 hp 0) he0)
  have cr : ContinuousWithinAt fr S (matrixInProof_967, logDetEqMax, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((expGt_14 M a).continuousAt.comp_continuousWithinAt
        (cardEqD.prodMk zeroLocusGt))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (hAevalDistinct_3 matrixInProof_967 hp logDetEqMax) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (matrixInProof_967, logDetEqMax, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (matrixInProof_967, logDetEqMax, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have logHeightLeFinrank : ∀ᶠ q in 𝓝[S] (matrixInProof_967, logDetEqMax, s, r), (∀ i j, ‖hMatrix_30 q i j - τ i j‖ < ε) ∧
      (∀ j, ‖subringInProof_8 q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs sumLeIsNonarchimedean).and (hball cr vr)))
    · have t₁ : Tendsto hMatrix_30 (𝓝[S] (matrixInProof_967, logDetEqMax, s, r)) (𝓝 τ) := hValuationEqBy_16 ▸ cardEqD.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp zeroLocusGt) (by rw [evalIff_4])
  rw [eventually_nhdsWithin_iff] at logHeightLeFinrank
  filter_upwards [logHeightLeFinrank] with q hq hqS
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq hqS
  have hsq := castToBlocks_3 g γ q.1 hγ hqS
  have hAevalEqMapSub : hMatrix_30 q = matrixInProof_64 γ q.1 := by rw [hfτ]
  refine ⟨hMatrix_30 q, subringInProof_8 q, fs q, fr q, hAevalEqMapSub ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 hqS 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [elimInProof_13, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, expInProof_4,
      expInProof]
    rw [hAevalEqMapSub, hc, hfsImpl]
    field_simp [hAevalDistinct_3 q.1 hqS 0]
  · have hc := (hθ q.1 hqS q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = subringInProof_8 q + (M : ℂ) • toAffinePoint_3 (hMatrix_30 q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← hAevalEqMapSub, addEqExp_9 hM0Impl (hAevalEqMapSub ▸ hsq.2).1] at hc
    simp only [elimInProof_13, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * expInProof_2 M (hMatrix_30 q) (subringInProof_8 q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (expInProof_75 M a (hMatrix_30 q) (subringInProof_8 q) * expInProof_2 M (hMatrix_30 q) (subringInProof_8 q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * expInProof_2 M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * expInProof_2 M q.1 q.2.1 c := by
          field_simp [hAevalDistinct_3 q.1 hqS q.2.1]

end Arithmetic.AbelianHeights

