module
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroSubmodule2
public import P.BoxTileEstimates.TiledBoxFamilies.InjectiveBoxLe
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.TargetDecideEqFalseIffNotTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

section targetInProof_2

theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun o ho => h o ho)

theorem addBound_71 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  have : {o | A o ∨ B o} = {o | A o} ∪ {o | B o} := by ext; simp
  rw [this]
  exact measureReal_union_le _ _

theorem sumBound_32 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i ∈ s, A i o) ≤ ∑ i ∈ s, eventProbability (A i) := by
  unfold eventProbability
  have : {o | ∃ i ∈ s, A i o} = ⋃ i ∈ s, {o | A i o} := by ext; simp
  rw [this]
  exact measureReal_biUnion_finset_le _ _

end targetInProof_2

section RedData

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem zModIdentity_276 {n : ℕ} [NeZero n] (s : ℤ) (h0 : 0 ≤ s) (h1 : s < n) (q : ℕ) :
    ((((s : ZMod n)).val : ℕ) : ZMod q) = ((s : ℤ) : ZMod q) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < n := by exact_mod_cast h1
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hk, Int.cast_natCast]

theorem zModIdentity_254 {N : σ → ℕ} [∀ α, NeZero (N α)] (v : ℤ) (z : Box N) (π : Pl)
    (h : artinLSeries_24 e v z π = false) (q : ℕ) :
    ((((e.mvPolynomialDvdAeval v z (e.up π)).val : ℕ) : ZMod q)) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod q) := by
  rw [InjectiveElimCondition.zModIdentity_23]
  have hw : 0 ≤ ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) ∧
      ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) < (N (e.up π) : ℤ) := by
    simp only [artinLSeries_24, decide_eq_false_iff_not, not_or, not_lt, not_le] at h
    exact h
  have hcast : z (e.up π) + (((v * ((z (e.lo π)).val : ℤ) : ℤ)) : ZMod (N (e.up π))) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod (N (e.up π))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, zModIdentity_276 _ hw.1 hw.2]

theorem injectiveInProof_8 : Function.Injective e.up := by
  intro a b h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem injectiveNe (π π' : Pl) : e.up π ≠ e.lo π' := by
  intro h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact absurd this.2 (by decide)

theorem zModGtAdd_5 [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (m : ℕ) [NeZero m]
    (s : ZMod m) : SubmoduleCondition_3 (fun E : σ → ZMod m => fun π => E (e.up π) + s * E (e.lo π)) := by
  classical
  let f : (σ → ZMod m) →+ (Pl → ZMod m) :=
    { toFun := fun E π => E (e.up π) + s * E (e.lo π)
      map_zero' := by funext π; simp
      map_add' := by intro E E'; funext π; simp only [Pi.add_apply]; ring }
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨fun α => if h : ∃ π, e.up π = α then t h.choose else 0, ?_⟩
    funext π
    have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
    have hch : hex.choose = π := injectiveInProof_8 e hex.choose_spec
    have hlo : ¬ ∃ π', e.up π' = e.lo π := fun ⟨π', h⟩ => injectiveNe e π' π h
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dif_pos hex, dif_neg hlo, mul_zero, add_zero, hch]
  exact cardEqFintypeCardCardSubtype f hsurj

end RedData


section SubmoduleCondition_2

variable {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)

open Classical in
theorem submoduleZModLeCard_2 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (B : MixedSampleSpace → Box Q) (hB : IsUniformLocal B) (v : ℤ) {realInProof_100 : ℝ}
    (hValuePos_35 : 0 < realInProof_100) (hMatrixBound : ArtinLSeriesCondition_2 e Q (|v| * realInProof_100) 1) {m : ℕ} [NeZero m] (E : σ → MixedSampleSpace → ZMod m) {τ : ℝ}
    (hE : SubmoduleCondition_2 τ E (fun α => lieLeNorm fun o => B o α)) :
    eventProbability (fun o => (fun π => ((((submoduleZMod_36 e v B o π)).val : ℕ) : ZMod m)) ≠
             fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) ≤ Fintype.card Pl * (1 / realInProof_100 + 2 * τ) := by
  have hsub : ∀ o, (fun π => ((((submoduleZMod_36 e v B o π)).val : ℕ) : ZMod m)) ≠
      (fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) →
      ∃ π ∈ Finset.univ, (artinLSeries_24 e v (B o) π = true ∨
        (E (e.up π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.lo π)) o)) := by
    intro o hNeInProof
    by_contra hallImpl
    push_neg at hallImpl
    apply hNeInProof
    funext π
    obtain ⟨hw, hu, hl⟩ := hallImpl π (Finset.mem_univ _)
    have hw' : artinLSeries_24 e v (B o) π = false := by simpa using hw
    show ((((e.mvPolynomialDvdAeval v (B o) (e.up π))).val : ℕ) : ZMod m) = _
    rw [zModIdentity_254 e v (B o) π hw' m, hu, hl]
    simp only [submoduleInProof_2, lieLeNorm]
    push_cast
    ring
  have hπ : ∀ π : Pl, eventProbability (fun o => artinLSeries_24 e v (B o) π = true ∨
      (E (e.up π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.lo π)) o)) ≤
        1 / realInProof_100 + 2 * τ := by
    intro π
    have h1 := injectiveBoxLe e v hB hValuePos_35 hMatrixBound π
    have h2 := hE.2 (e.up π)
    have h3 := hE.2 (e.lo π)
    have h4 := addBound_71 (fun o => E (e.up π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.up π)) o)
      (fun o => E (e.lo π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.lo π)) o)
    have h5 := addBound_71 (fun o => artinLSeries_24 e v (B o) π = true)
      (fun o => E (e.up π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.lo π)) o)
    linarith
  calc _ ≤ _ := unfoldMeasureRealMonoLe_2 hsub
    _ ≤ _ := sumBound_32 _ _
    _ ≤ ∑ hMap_292 : Pl, (1 / realInProof_100 + 2 * τ) := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end SubmoduleCondition_2

section Target

theorem coreEqRes_4 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    (E₁ E₂ : MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (h₂ : IsUniformLocal E₂) (s : ZMod (P : ℕ))
    (hL : IsUniformLocal fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) :
    (w.core P).evalEqZero_2 (labSpanRange (w.sys P naturalInProof_35) n (coneInProof_2 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ))))) =
      entropyFiltration (w.A.res P) fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := by
  have hlab : labSpanRange (w.sys P naturalInProof_35) n (coneInProof_2 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ)))) =
      spanRange (w.sys P naturalInProof_35) n (coneInProof_2 n 1) (fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) ⊞₂
        spanRange (w.sys P naturalInProof_35) n 0 E₂ := rfl
  rw [hlab, valueEqZero_37 (w.sys P naturalInProof_35) h₂, boxEqTop, tendstoGtSingle (w.sys P naturalInProof_35) w.fueterPolyaConjectureStatement le_rfl hL]
  have hred : (lowDigits (P : ℕ) n ∘ fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) =
      fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := funext fun o => polynomialIdentityEqX _
  rw [hred, (w.core P).rangeStepEq hL.1]

theorem coreEqRes_3 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    {Pl rInProof_4 σ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o α => E α o) (s : ZMod (P : ℕ)) {Γ : Type} (R : MixedSampleSpace → Γ)
    (hR : Loc R) :
    (w.core P).evalEqZero_2 (boxSum Finset.univ (fun π => labSpanRange (w.sys P naturalInProof_35) n (coneInProof_2 n fun _ => 1) 0 (E (e.up π))
        (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ))))) ⊞₂ entropyFiltration (w.core P).W' R) =
      entropyFiltration (w.A.res P) (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) ⊞₂
        entropyFiltration (w.A.res P) R := by
  classical
  have hΛ : IsUniformLocal (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    hE.comp (zModGtAdd_5 e _ _)
  have tableInProof_19 : ∀ π, IsUniformLocal (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    fun π => evalAddMonoidHomZMod (E := fun π o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) hΛ π
  rw [(w.core P).coneIdentityMatrixEq, (w.core P).rangeStepEq hR, ZeroFreeHalfPlane.Core.spanIdentity_10]
  congr 1
  have hfunImpl : (fun π => (w.core P).evalEqZero_2 (labSpanRange (w.sys P naturalInProof_35) n (coneInProof_2 n fun _ => 1) 0 (E (e.up π))
      (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ)))))) =
      fun π => entropyFiltration (w.A.res P) (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    funext fun π => coreEqRes_4 w P naturalInProof_35 n _ _ (evalAddMonoidHomZMod hE (e.lo π)) s (tableInProof_19 π)
  rw [hfunImpl]
  have h1 := ZeroFreeHalfPlane.yIdentity (w.A.res P) (cardZModGt hΛ) (fun π => (tableInProof_19 π).1)
  simpa [ZeroFreeHalfPlane.normLeBoundedContinuousFunction] using h1

end Target


section targetInProof_3

variable {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem existsBox {q : σ → ℕ} [∀ α, NeZero (q α)] (t : ∀ π, ZMod (q (e.up π))) : ∃ b : Box q, ∀ π, b (e.up π) = t π := by
  classical
  refine ⟨fun α => if h : ∃ π, e.up π = α then ((t h.choose).val : ZMod (q α)) else 0, fun π => ?_⟩
  have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
  have key : ∀ π' : Pl, π' = π → ((t π').val : ZMod (q (e.up π))) = t π := by
    rintro π' rfl
    exact ZMod.natCast_zmod_val _
  simp only
  rw [dif_pos hex]
  exact key _ (injectiveInProof_8 e hex.choose_spec)

theorem boxGtZMod_2 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    SubmoduleCondition_3 (fun p : Box Q × Box N => ((fun π => p.1 (e.up π) : ∀ π, ZMod (Q (e.up π))),
      (fun π => p.2 (e.up π) : ∀ π, ZMod (N (e.up π))))) := by
  classical
  let f : Box Q × Box N →+ (∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))) :=
    { toFun := fun p => (fun π => p.1 (e.up π), fun π => p.2 (e.up π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨t₁, t₂⟩
    obtain ⟨b₁, h₁⟩ := existsBox e t₁
    obtain ⟨b₂, h₂⟩ := existsBox e t₂
    refine ⟨(b₁, b₂), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Prod.ext (funext h₁) (funext h₂)
  exact cardEqFintypeCardCardSubtype f hsurj

end targetInProof_3

section Num

theorem mulLePow_16 {T : ℝ} (hT : 100 ≤ T) {c c₁ : ℕ} (hc : 8 * c₁ + 64 ≤ c) {τ₀ : ℝ} (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ 3 * T * (T ^ c)⁻¹) : τ₀ ≤ 1 / 2 ∧ binEntropyBound τ₀ (T ^ 2) ≤ 2 * (T ^ (c₁ + 4))⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hpowImpl : T ^ (4 * c₁ + 18) ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hsplit : T ^ (4 * c₁ + 18) = T * T * T ^ (4 * c₁ + 16) := by ring
  have hA : 0 < T ^ (4 * c₁ + 16) := by positivity
  have hb : 3 * T * (T ^ c)⁻¹ ≤ (T ^ (4 * c₁ + 16))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hA]
    have h3 : 3 * T * T ^ (4 * c₁ + 16) ≤ T * T * T ^ (4 * c₁ + 16) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA.le
    linarith
  have hA1 : (1 : ℝ) ≤ T ^ (4 * c₁ + 16) := one_le_pow₀ coefficientNormInProof
  refine ⟨?_, ?_⟩
  · have : (T ^ (4 * c₁ + 16))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by nlinarith) (le_self_pow₀ coefficientNormInProof (by omega)))
    linarith
  · have he : (0 : ℝ) < (T ^ (c₁ + 2))⁻¹ := by positivity
    have he1 : (T ^ (c₁ + 2))⁻¹ ≤ 1 / T ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
    have hT2Impl : (100 : ℝ) ≤ T ^ 2 := by nlinarith
    have heq : ((T ^ (c₁ + 2))⁻¹ / T ^ 2) ^ 4 = (T ^ (4 * c₁ + 16))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    have h := mulBoundInProof_23 hT2Impl he he1 h0 (by     rw [heq]; linarith)
    have heq2 : 2 * (T ^ (c₁ + 2))⁻¹ / T ^ 2 = 2 * (T ^ (c₁ + 4))⁻¹ := by
      rw [mul_div_assoc, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [heq2] at h
    exact h

end Num


section Final

theorem distLeB_2 {K : Type} [Field K] (W : GaussianGeometry K) (x x' y : W.M.F) {b : ℝ}
    (h : dist x x' ≤ b) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ b := by
  have h1 := distBound x y x' y
  rw [dist_self, add_zero] at h1
  exact h1.trans h

theorem powPosHqLe {T Θ q n : ℝ} (hT : 100 ≤ T) {c : ℕ} (hc : 64 ≤ c) (hn : 1 ≤ n) (hq : n * T ^ c ≤ q)
    (hΘ : Real.log q ≤ Θ) : 4 ≤ Θ := by
  have hT0Impl : 0 < T := by linarith
  have isPreconnectedInProof_12 : 0 < T ^ c := pow_pos hT0Impl c
  have hq' : T ^ c ≤ q := le_trans (le_mul_of_one_le_left isPreconnectedInProof_12.le hn) hq
  have differentiableOnEqExp : Real.log (T ^ c) ≤ Real.log q := Real.log_le_log isPreconnectedInProof_12 hq'
  rw [Real.log_pow] at differentiableOnEqExp
  have hl2Impl : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hLogEqLogNonneg := Real.log_two_gt_d9
  have hTarget_2 : (64 : ℝ) ≤ c := by exact_mod_cast hc
  have hLogBound_42 : (0.69 : ℝ) ≤ Real.log T := by linarith
  have : (64 : ℝ) * 0.69 ≤ (c : ℝ) * Real.log T := mul_le_mul hTarget_2 hLogBound_42 (by norm_num) (by linarith)
  linarith

theorem mulBoundInProof_26 {s Θ x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : s = 0 ∨ 4 ≤ Θ) : s * (4 * x) ≤ s * Θ * x := by
  rcases h with h | h
  · simp [h]
  · have := mul_le_mul_of_nonneg_left h (mul_nonneg hs hx)
    nlinarith

theorem factorialLeExp_3 {T s x Θ f₁ f₂ : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ T)
    (hA : s * (4 * x) ≤ s * Θ * x) (hf₁ : f₁ ≤ 2 * (T ^ (c₁ + 4))⁻¹) (hf₂ : f₂ ≤ 2 * (T ^ (c₁ + 4))⁻¹) :
    s * (4 * x + 4 / T ^ (c₁ + 2)) + (4 * f₁ + 2 * f₂) ≤ s * Θ * x + (T ^ c₁)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hSqrtEqMulSelfSqrt : s * (4 / T ^ (c₁ + 2)) ≤ T * (4 / T ^ (c₁ + 2)) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hu : 0 < (T ^ c₁)⁻¹ := by positivity
  have e2 : T * (4 / T ^ (c₁ + 2)) = 4 * ((T ^ c₁)⁻¹ * T⁻¹) := by
    rw [pow_add]; field_simp
  have e4 : (T ^ (c₁ + 4))⁻¹ = (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ := by rw [pow_add, mul_inv]
  have hTi : T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hPowEqBy_352 : (T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num)))
  have k1Impl : (T ^ c₁)⁻¹ * T⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTi hu.le
  have k2Impl : (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hPowEqBy_352 hu.le
  have hexpImpl : s * (4 * x + 4 / T ^ (c₁ + 2)) = s * (4 * x) + s * (4 / T ^ (c₁ + 2)) := mul_add _ _ _
  rw [e4] at hf₁ hf₂
  linarith

end Final

end ArtinLSeries.BoxTileEstimates.TargetDecideEqFalseIffNotTheory
