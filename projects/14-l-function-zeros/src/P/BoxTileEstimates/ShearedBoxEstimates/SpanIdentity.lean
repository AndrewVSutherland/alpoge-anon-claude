module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.RationalPointApproximation.BoxShearEstimates.AddBound
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.TsubTsubLeInrApplyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.FamilyOperations

private theorem unfoldMeasureRealMonoLe_7 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem addBound_71 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  exact measureReal_union_le _ _

private theorem evalAddMonoidHomZModGt_2 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : MixedSampleSpace → ∀ α, ZMod (q α)} (hZImpl : IsUniformLocal Z) (α : τ) : IsUniformLocal fun o => Z o α := by
  have hb : SubmoduleCondition_3 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    cardEqFintypeCardCardSubtype _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact hZImpl.comp hb

private theorem cardBound_134 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ContinuousDifferentiableCondition.degreeOfEqMinpoly P ≤ (s.card : ℝ) / n := by
  classical
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem powBoundInProof_466 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    toFunToLex (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have hM0Impl : 0 < M := by linarith
  unfold toFunToLex
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul hM0Impl.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e3Impl : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one hM0Impl]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have e4 : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [e4]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem addBound_118 {σ : Type} [Fintype σ] [DecidableEq σ] {Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) (π : Pl) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo π) ≤ Q (e.up π)) {B : MixedSampleSpace → Box Q} (hB : IsUniformLocal B) :
    eventProbability (fun o => ((e.mvPolynomialDvdAeval u (B o) (e.up π)).val : ℤ) ≠
      ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) ≤ K⁻¹ := by
  classical
  have hYLePow : IsUniformLocal fun o => B o (e.up π) := evalAddMonoidHomZModGt_2 hB _
  have hLogBound_46 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) ≤ K⁻¹ := by
    push_cast
    have hmainImpl : (u.natAbs : ℝ) * Q (e.lo π) * K ≤ Q (e.up π) := by
      calc (u.natAbs : ℝ) * Q (e.lo π) * K ≤ H * Q (e.lo π) * K := by gcongr
        _ = H * K * Q (e.lo π) := by ring
        _ ≤ Q (e.up π) := hQ
    rw [div_le_iff₀ hLogBound_46]
    have := mul_le_mul_of_nonneg_right hmainImpl (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up π) ≤ (Z (e.up π)).val + m * Q (e.lo π)) →
        ((e.mvPolynomialDvdAeval (m : ℤ) Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by
      intro Z hZImpl
      rw [not_le] at hZImpl
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have hmxImpl : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up π)).val + m * (Z (e.lo π)).val < Q (e.up π) := by linarith
      rw [e.zModIdentity_23]
      have hc : Z (e.up π) + ((((m : ℤ) * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val + m * (Z (e.lo π)).val : ℕ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ eventProbability (fun o => Q (e.up π) ≤ (B o (e.up π)).val + m * Q (e.lo π)) :=
          unfoldMeasureRealMonoLe_7 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun y : ZMod (Q (e.up π)) => Q (e.up π) ≤ y.val + m * Q (e.lo π)) :=
          ExportDependsOnTheory.filterIdentityUnivGt hYLePow (fun y => Q (e.up π) ≤ y.val + m * Q (e.lo π))
      _ ≤ ((Finset.Ico (Q (e.up π) - m * Q (e.lo π)) (Q (e.up π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          cardBound_134 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up π)).val < m * Q (e.lo π)) →
        ((e.mvPolynomialDvdAeval u Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
      intro Z hZImpl
      rw [not_lt] at hZImpl
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have hmxImpl : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hyqImpl : (Z (e.up π)).val < Q (e.up π) := ZMod.val_lt _
      rw [e.zModIdentity_23]
      have hc : Z (e.up π) + (((u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo π)).val : ℕ) : ℤ) ≤ ((Z (e.up π)).val : ℤ) := by exact_mod_cast hmxImpl.trans hZImpl
        push_cast at this
        linarith
      have hhi : ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) < (Q (e.up π) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by positivity
        have h2 : ((Z (e.up π)).val : ℤ) < (Q (e.up π) : ℤ) := by exact_mod_cast hyqImpl
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have hmuImpl : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ eventProbability (fun o => (B o (e.up π)).val < m * Q (e.lo π)) :=
          unfoldMeasureRealMonoLe_7 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun y : ZMod (Q (e.up π)) => y.val < m * Q (e.lo π)) :=
          ExportDependsOnTheory.filterIdentityUnivGt hYLePow (fun y => y.val < m * Q (e.lo π))
      _ ≤ ((Finset.range (m * Q (e.lo π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          cardBound_134 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Finset.card_range, hmuImpl]
      _ ≤ K⁻¹ := hfin

theorem artinLSeriesGt {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : MixedSampleSpace → ∀ α, ZMod (q α)} (hZImpl : IsUniformLocal Z) (α : τ) : IsUniformLocal fun o => Z o α :=
  evalAddMonoidHomZModGt_2 hZImpl α

variable {Pl rInProof_4 σ : Type}

theorem submoduleConditionGt_5 [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (u : ℤ) {B : MixedSampleSpace → Box Q} (hB : IsUniformLocal B) (α : σ) : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (B o) α :=
  evalAddMonoidHomZModGt_2 (FamilyOperations.comapGt (e.submoduleCondition_3 u) B hB) α

theorem notInjective (e : InjectiveElimCondition Pl rInProof_4 σ) (π : Pl) : ¬ e.LimitsPullbackCondition (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem notInr (e : InjectiveElimCondition Pl rInProof_4 σ) (j : rInProof_4) : ¬ e.LimitsPullbackCondition (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem zMod_185 {m : ℕ} [NeZero m] (e : InjectiveElimCondition Pl rInProof_4 σ) (u : ℤ) (X : σ → ZMod m) (π : Pl) :
    e.mvPolynomialDvdAeval (q := fun _ => m) u X (e.up π) = X (e.up π) + (u : ZMod m) * X (e.lo π) := by
  rw [e.zModIdentity_23]
  push_cast
  simp

theorem zModGtElim [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hu : (|u| : ℝ) ≤ H)
    (hQ : ∀ π, H * K * Q (e.lo π) ≤ Q (e.up π)) {B : MixedSampleSpace → Box Q} (hB : IsUniformLocal B) {E : σ → MixedSampleSpace → ZMod m}
    (hE : SubmoduleCondition_2 τ E (fun α => lieLeNorm fun o => B o α)) :
    IsUniformLocal (fun o α => e.mvPolynomialDvdAeval (q := fun _ => m) u (fun β => E β o) α) ∧
      ∀ α, eventProbability (fun o => e.mvPolynomialDvdAeval (q := fun _ => m) u (fun β => E β o) α ≠
        submoduleInProof_2 m (lieLeNorm fun o => e.mvPolynomialDvdAeval u (B o) α) o) ≤ 2 * τ + K⁻¹ := by
  classical
  refine ⟨FamilyOperations.comapGt (e.submoduleCondition_3 (q := fun _ => m) u) (fun o β => E β o) hE.1,
    fun α => ?_⟩
  have hK' : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  by_cases hupImpl : e.LimitsPullbackCondition α
  · obtain ⟨π, rfl⟩ := hupImpl
    calc _ ≤ eventProbability (fun o => (E (e.up π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.up π)) o ∨
              E (e.lo π) o ≠ submoduleInProof_2 m (lieLeNorm fun o => B o (e.lo π)) o) ∨
              ((e.mvPolynomialDvdAeval u (B o) (e.up π)).val : ℤ) ≠
                ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) := by
          refine unfoldMeasureRealMonoLe_7 fun o h => ?_
          by_contra hn
          simp only [not_or, not_not] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          apply h
          rw [zMod_185]
          simp only [submoduleInProof_2, lieLeNorm] at h1 h2 ⊢
          rw [h1, h2, h3]
          push_cast
          ring
      _ ≤ (τ + τ) + K⁻¹ :=
          (addBound_71 _ _).trans (add_le_add ((addBound_71 _ _).trans (add_le_add (hE.2 _) (hE.2 _)))
            (addBound_118 e π hK hu (hQ π) hB))
      _ = 2 * τ + K⁻¹ := by ring
  · have h1 : ∀ o, e.mvPolynomialDvdAeval (q := fun _ => m) u (fun β => E β o) α = E α o := fun o =>
      e.boxSurjectiveEq u _ α hupImpl
    have h2 : (fun o => e.mvPolynomialDvdAeval u (B o) α) = fun o => B o α :=
      funext fun o => e.boxSurjectiveEq u _ α hupImpl
    simp only [h1, h2]
    linarith [hE.2 α]

theorem distBound_28 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

section Flat

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {𝒦 : Set W.M.F}

theorem spanIdentity_158 (h : SmulBoxMatrixInfixlData 𝒦) {A C : Type} [Fintype A] [Fintype C] (g : A ⊕ C → W.M.F)
    (hg : ∀ x, g x ∈ 𝒦) :
    boxSum Finset.univ g = boxSum Finset.univ (fun a => g (Sum.inl a)) ⊞₂ boxSum Finset.univ (fun c => g (Sum.inr c)) := by
  classical
  have hU : (Finset.univ : Finset (A ⊕ C)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : A ↪ A ⊕ C))
      (Finset.univ.map (Function.Embedding.inr : C ↪ A ⊕ C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hx'
    exact Sum.inr_ne_inl hc
  rw [hU, ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_91 h hd (fun x _ => hg x),
    IndepIsDenseTheory.spanIdentity_7 h _ (fun x _ => hg _), IndepIsDenseTheory.spanIdentity_7 h _ (fun x _ => hg _)]
  rfl

theorem spanIdentity_159 (h : SmulBoxMatrixInfixlData 𝒦) (u : Fin 2 → W.M.F) (hu : ∀ i, u i ∈ 𝒦) :
    boxSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [hU, ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_61 h (by decide) (fun i _ => hu i)]
  congr 1
  unfold boxSum
  simp

theorem spanIdentity_128 (h : SmulBoxMatrixInfixlData 𝒦) {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) (f : σ → W.M.F) (hf : ∀ α, f α ∈ 𝒦) :
    boxSum Finset.univ f =
      boxSum Finset.univ (Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i)))) := by
  classical
  have h1 : boxSum Finset.univ f = boxSum Finset.univ (fun x => f (e x)) := by
    rw [← Finset.map_univ_equiv e, IndepIsDenseTheory.spanIdentity_7 h e.toEmbedding (fun i _ => hf _)]
    rfl
  have hmem : ∀ x, Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i))) x ∈ 𝒦 := by
    intro x
    cases x with
    | inl π => exact h.box _ (hf _) _ (hf _)
    | inr i => exact hf _
  rw [h1, spanIdentity_158 h _ (fun x => hf _), spanIdentity_158 h _ hmem]
  congr 1
  rw [← Finset.univ_product_univ, ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_37 h _ _ (fun q => hf _)]
  refine IndepIsDenseTheory.spanIdentity fun π _ => ?_
  rw [spanIdentity_159 h _ (fun i => hf _)]
  rfl

end Flat

end ArtinLSeries.BoxTileEstimates.TsubTsubLeInrApplyTheory
