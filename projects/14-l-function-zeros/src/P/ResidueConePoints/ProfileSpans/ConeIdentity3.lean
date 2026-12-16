module

public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl.ConesTsubLeTsubIffRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

section Geometry
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

private theorem lipschitzWithGt_2 (g : X) : LipschitzWith 1 fun x : X => x ⊞₂ g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := distBound x g y g
  simp only [dist_self, add_zero] at this
  simpa using this

private theorem matrixHfEq {𝒦 : Set X} (spanInProof_19 : SmulBoxMatrixInfixlData 𝒦) {e f f' g : X} (he : e ∈ 𝒦) (hf' : f' ∈ 𝒦)
    (hg : g ∈ 𝒦) (hfg : f ⊞₂ g = f' ⊞₂ g) (hn : radius f = radius f') (hef : conePairing e f = conePairing e f') :
    e ⊞₂ f ⊞₂ g = e ⊞₂ (f' ⊞₂ g) := by
  have a1 : conePairing (e ⊞₂ g) (f' ⊞₂ g) = conePairing e f' + conePairing e g + conePairing f' g + conePairing g g := by
    rw [spanInProof_19.add _ hf' _ hg _ (spanInProof_19.box _ he _ hg), matrixIdentity _ f', matrixIdentity _ g, spanInProof_19.add _ he _ hg _ hf',
      spanInProof_19.add _ he _ hg _ hg, matrixIdentity f' e, matrixIdentity f' g, matrixIdentity g e]
    ring
  have a2 : conePairing e (f' ⊞₂ g) = conePairing e f' + conePairing e g := spanInProof_19.add _ hf' _ hg _ he
  have hMatrixIdentity_122 : conePairing f g = conePairing f' g := by
    have h1 := powEqMatrix f g
    rw [hfg, powEqMatrix, hn] at h1
    linarith
  have hd : dist (e ⊞₂ g) (f ⊞₂ g) = dist e f := by
    rw [hfg]
    have s1 := integrableOnEqIoi (e ⊞₂ g) (f' ⊞₂ g)
    have s2 := integrableOnEqIoi e f
    rw [powEqMatrix, powEqMatrix, a1, ← matrixEqPow g] at s1
    rw [hn, hef] at s2
    have : dist (e ⊞₂ g) (f' ⊞₂ g) ^ 2 = dist e f ^ 2 := by rw [s1, s2]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have hm := iccDistEq (lipschitzWithGt_2 g) hd (t := 1 / 2) (by norm_num)
  have hm' : ((1 / 2 : ℝ≥0) • (e ⊞₂ f)) ⊞₂ g = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f' ⊞₂ g)) := by
    have m1 : geodesicPoint e f (1 / 2) = (1 / 2 : ℝ≥0) • (e ⊞₂ f) := by rw [← midIdentity]; rfl
    have prodEqMul : geodesicPoint (e ⊞₂ g) (f ⊞₂ g) (1 / 2) = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f ⊞₂ g)) := by
      rw [← midIdentity]; rfl
    rw [m1, prodEqMul, hfg] at hm
    exact hm
  have hq : conePairing (e ⊞₂ f) g = conePairing e g + conePairing f g := by
    have h1 := congrArg (fun x => radius x ^ 2) hm'
    simp only [powEqMatrix, valuationIdentity_3, matrixIdentity_4, mul_pow] at h1
    rw [a1, matrixEqPow g] at h1
    have hn2 : radius f ^ 2 = radius f' ^ 2 := by rw [hn]
    push_cast at h1
    rw [hMatrixIdentity_122]
    linarith
  refine wIdentity ?_ ?_
  · refine le_of_eq ((pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 ?_)
    rw [powEqMatrix, powEqMatrix, powEqMatrix, powEqMatrix, a2, hq, hn, hef, hMatrixIdentity_122]
    ring
  · have b1Impl : conePairing e (e ⊞₂ f) + conePairing e g ≤ conePairing (e ⊞₂ f ⊞₂ g) e := by
      rw [matrixIdentity _ e]; exact matrixBound e _ g
    have b2Impl : conePairing (f' ⊞₂ g) (e ⊞₂ f) + conePairing (f' ⊞₂ g) g ≤ conePairing (e ⊞₂ f ⊞₂ g) (f' ⊞₂ g) := by
      rw [matrixIdentity _ (f' ⊞₂ g)]; exact matrixBound _ _ g
    have b3Impl : conePairing (e ⊞₂ f) f + conePairing (e ⊞₂ f) g ≤ conePairing (f' ⊞₂ g) (e ⊞₂ f) := by
      rw [← hfg, matrixIdentity (f ⊞₂ g)]; exact matrixBound _ f g
    have c1 : conePairing e (e ⊞₂ f) = radius e ^ 2 + conePairing e f := ZeroSmulMetricSpaceTheory.matrixIdentity_31 e f
    have c2 : conePairing (e ⊞₂ f) f = radius f ^ 2 + conePairing f e := by
      rw [matrixIdentity, boxMidIdentityEq]; exact ZeroSmulMetricSpaceTheory.matrixIdentity_31 f e
    have c3Impl : conePairing (f' ⊞₂ g) g = radius g ^ 2 + conePairing g f := by
      rw [← hfg, matrixIdentity, boxMidIdentityEq]; exact ZeroSmulMetricSpaceTheory.matrixIdentity_31 g f
    rw [powEqMatrix, powEqMatrix, a2]
    rw [hq] at b3Impl
    have hn2 : radius f ^ 2 = radius f' ^ 2 := by rw [hn]
    have i1Impl := matrixIdentity f e
    have i2Impl := matrixIdentity g f
    linarith

end Geometry

section MeasurableConditionCardCondition

private theorem measurableConditionGtSub {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : ZeroFreeHalfPlane.MeasurableCondition n fun i μ => a i μ - c μ := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).sub hc, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => tsub_le_tsub_right (d i μ) _, fun i hi => ?_⟩
  funext μ
  simp [z i hi]

private theorem measurableConditionGtMin_6 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : ZeroFreeHalfPlane.MeasurableCondition n fun i μ => min (a i μ) (c μ) := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).min hc, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
    fun i μ => min_le_min_right _ (d i μ), fun i hi => ?_⟩
  funext μ
  simp [z i hi]

variable {a b c : ℝ≥0}

private theorem maxEqMin_4 (hupImpl : b - c ≤ a - c) (hdownImpl : min a c ≤ min b c) :
    max a b = a - c + min b c ∧ min a b = b - c + min a c ∧ (a - c) * min a c = (a - c) * min b c ∧
      (b - c) * min b c = (b - c) * min a c := by
  rcases le_total c a with h | h
  · have hcb : c ≤ b := by rw [min_eq_right h] at hdownImpl; exact (le_min_iff.1 hdownImpl).1
    have hba : b ≤ a := (tsub_le_tsub_iff_right h).1 hupImpl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_left hba, min_eq_right hba, min_eq_right hcb, min_eq_right h,
      tsub_add_cancel_of_le h, tsub_add_cancel_of_le hcb]
  · have hbc : b ≤ c := by rw [tsub_eq_zero_of_le h] at hupImpl; exact tsub_eq_zero_iff_le.1 (le_zero_iff.1 hupImpl)
    have hab : a ≤ b := by rw [min_eq_left h, min_eq_left hbc] at hdownImpl; exact hdownImpl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_right hab, min_eq_left hab, min_eq_left hbc, min_eq_left h,
      tsub_eq_zero_of_le h, tsub_eq_zero_of_le hbc]

end MeasurableConditionCardCondition

section Cones
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem artinLSeriesIsSaturated_2 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : MixedSampleSpace → Γ₀} (hX : IsUniformLocal X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : MixedSampleSpace → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : IsUniformLocal Y := by
  have matroidIsBaseIff : Y = f ∘ X := funext hY
  rw [matroidIsBaseIff]
  exact hX.comp (cardEqFintypeCardCardSubtype f hf)

private theorem evalAddMonoidHomZModGt_10 {X Y : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables X Y)) (α : σ) :
    IsUniformLocal (pairVariables (fun ω => X ω α) fun ω => Y ω α) :=
  h.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem elimGt_42 {X Y : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables X Y)) :
    IsUniformLocal fun ω (x : σ ⊕ σ) => Sum.elim (X ω) (Y ω) x :=
  h.comp (uniqueApplySymmApply (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm)

private theorem submoduleSubmoduleHA {X Y : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables X Y)) : IsUniformLocal X :=
  artinLSeriesIsSaturated_2 h (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))) (fun x => ⟨(x, 0), rfl⟩)
    fun _ => rfl

private theorem xMembership_7 {X Y : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables X Y)) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), ZeroFreeHalfPlane.MeasurableCondition n a → ZeroFreeHalfPlane.spanRange S n a (fun ω => X ω α) ∈ ℒ) ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), ZeroFreeHalfPlane.MeasurableCondition n a → ZeroFreeHalfPlane.spanRange S n a (fun ω => Y ω α) ∈ ℒ) ∧
      entropyFiltration W X ∈ ℒ ∧ entropyFiltration W Y ∈ ℒ := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun x ω => Sum.elim (X ω) (Y ω) x) (elimGt_42 h)
  have hX : IsUniformLocal X := submoduleSubmoduleHA h
  have hY : IsUniformLocal Y := artinLSeriesIsSaturated_2 h (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    (fun x => ⟨(0, x), rfl⟩) fun _ => rfl
  refine ⟨ℒ, coneInProof_45, fun α a ha => hmem (Sum.inl α) _ (ZeroFreeHalfPlane.Cone.coneSpanRange S ha),
    fun α a ha => hmem (Sum.inr α) _ (ZeroFreeHalfPlane.Cone.coneSpanRange S ha), ?_, ?_⟩
  · rw [spanIdentity_18 (e := fun α ω => X ω α) hX Finset.univ fun ω ω' => by simp [funext_iff]]
    exact coneInProof_45.spanMembership fun α _ => hmem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl)))
  · rw [spanIdentity_18 (e := fun α ω => Y ω α) hY Finset.univ fun ω ω' => by simp [funext_iff]]
    exact coneInProof_45.spanMembership fun α _ => hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))

omit [W.IsDense] [DecidableEq σ] in
private theorem coneMembership_2 {ℒ : Set W.M.F} (coneInProof_45 : SmulBoxMatrixInfixlData ℒ) {X : MixedSampleSpace → σ → ZMod (p ^ n)}
    (hm : ∀ α (a : ℕ → ℝ → ℝ≥0), ZeroFreeHalfPlane.MeasurableCondition n a → ZeroFreeHalfPlane.spanRange S n a (fun ω => X ω α) ∈ ℒ)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α)) : ZeroFreeHalfPlane.Cone.lNeCard S n a X ∈ ℒ :=
  coneInProof_45.spanMembership fun α _ => hm α _ (ha α)

private theorem coneIdentity_66 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α))
    (hb : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (b α)) (hab : ∀ α m, ∀ μ ∈ windowRange p, a α m μ ≤ b α m μ)
    {X Y Z : MixedSampleSpace → σ → ZMod (p ^ n)} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (hZImpl : ∀ ω α, Z ω α = β * X ω α + χ * Y ω α) (hXY : IsUniformLocal (pairVariables X Y)) (hZY : IsUniformLocal (pairVariables Z Y)) :
    ZeroFreeHalfPlane.Cone.lNeCard S n a Z ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n b Y = ZeroFreeHalfPlane.Cone.lNeCard S n a X ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n b Y := by
  obtain ⟨ℒ, coneInProof_45, hX, hY, -⟩ := xMembership_7 S hXY
  obtain ⟨ℒ', hHmemHF, hZ', hY', -⟩ := xMembership_7 S hZY
  simp only [ZeroFreeHalfPlane.Cone.lNeCard]
  rw [← hHmemHF.spanIdentity_5 (fun α _ => hZ' α _ (ha α)) (fun α _ => hY' α _ (hb α)),
    ← coneInProof_45.spanIdentity_5 (fun α _ => hX α _ (ha α)) (fun α _ => hY α _ (hb α))]
  refine spanIdentity fun α _ => ?_
  have hle : ∀ m, ∀ μ ∈ windowRange p, a α (m + ((0 : Fin 2) : ℕ)) μ ≤ b α m μ := fun m μ hμ => by
    simpa using hab α m μ hμ
  have key := ZeroFreeHalfPlane.Cone.spanRangeIdentity_4 S (ha α) (hb α) 0 hle β χ (evalAddMonoidHomZModGt_10 hXY α)
  have hz : (fun ω => Z ω α) = fun ω => β * X ω α + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * χ * Y ω α := by
    funext ω
    simp [hZImpl]
  rw [hz]
  exact key

private theorem coneIdentity_67 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α))
    (hb : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (b α)) {X Y : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables X Y)) :
    ZeroFreeHalfPlane.Cone.lNeCard S n (Sum.elim a b) (fun ω => Sum.elim (X ω) (Y ω)) =
      ZeroFreeHalfPlane.Cone.lNeCard S n a X ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n b Y :=
  ZeroFreeHalfPlane.Cone.inlIdentity_7 S (by rintro (α | α); exacts [ha α, hb α]) (elimGt_42 h)

private theorem matrixEqCone_4 {a b a' b' : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α))
    (hb : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (b α)) (ha' : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a' α)) (hb' : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (b' α))
    {X Y : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables X Y)) :
    conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n a X ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n b Y) (ZeroFreeHalfPlane.Cone.lNeCard S n a' X ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n b' Y) =
      ∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (a α) (a' α) + ∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (b α) (b' α) := by
  have hs : ∀ x, ZeroFreeHalfPlane.MeasurableCondition n (Sum.elim a b x) := by rintro (α | α); exacts [ha α, hb α]
  have hs' : ∀ x, ZeroFreeHalfPlane.MeasurableCondition n (Sum.elim a' b' x) := by rintro (α | α); exacts [ha' α, hb' α]
  rw [← coneIdentity_67 S ha hb h, ← coneIdentity_67 S ha' hb' h,
    ZeroFreeHalfPlane.Cone.matrixEqSum S (A := Sum.elim a b) (B := Sum.elim a' b') hs hs' (elimGt_42 h), Fintype.sum_sum_type]
  rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem coneIdentity_101 {a b : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α m, ∀ μ ∈ windowRange p, a α m μ = b α m μ)
    (X : MixedSampleSpace → σ → ZMod (p ^ n)) : ZeroFreeHalfPlane.Cone.lNeCard S n a X = ZeroFreeHalfPlane.Cone.lNeCard S n b X := by
  unfold ZeroFreeHalfPlane.Cone.lNeCard ZeroFreeHalfPlane.spanRange
  refine spanIdentity fun α _ => spanIdentity fun m _ => ?_
  congr 1
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs with hμ
  · simp [h α m μ hμ, h α (m + 1) μ hμ]
  · rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem coneIdentity_99 {a b b' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ∀ μ ∈ windowRange p, a i μ * b i μ = a i μ * b' i μ) :
    ZeroFreeHalfPlane.Cone.cardEqT p n a b = ZeroFreeHalfPlane.Cone.cardEqT p n a b' := by
  unfold ZeroFreeHalfPlane.Cone.cardEqT
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold weightInner
  congr 1
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs with hμ
  · exact_mod_cast h i μ hμ
  · simp

end Cones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem coneIdentity_40 (hW : ZeroFreeHalfPlane.IooCondition) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (ξ₁ α))
    (h₂ : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ windowRange p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ windowRange p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (hupImpl : ∀ α i, ∀ μ ∈ windowRange p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (hdownImpl : ∀ α i, ∀ μ ∈ windowRange p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {A Δ : MixedSampleSpace → σ → ZMod (p ^ n)} (coneInProof_50 : IsUniformLocal (pairVariables A Δ)) :
    (ZeroFreeHalfPlane.Cone.lNeCard S n ξ₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n ξ₂ (fun ω => A ω - Δ ω)) ⊞₂ K • entropyFiltration W Δ =
      ZeroFreeHalfPlane.Cone.lNeCard S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A ⊞₂
        (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • entropyFiltration W Δ) := by
  classical
  obtain ⟨e₁, he₁⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₁ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₁ α i μ) (c α μ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₂ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₂ α i μ) (c α μ) := ⟨_, rfl⟩
  have hMeasurableConditionIdentity_16 : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (e₁ α) := by rw [he₁]; exact fun α => measurableConditionGtSub (h₁ α) (hc α)
  have hMeasurableConditionIdentity_15 : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (f₁ α) := by rw [hf₁]; exact fun α => measurableConditionGtMin_6 (h₁ α) (hc α)
  have hAddMembership_2 : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (e₂ α) := by rw [he₂]; exact fun α => measurableConditionGtSub (h₂ α) (hc α)
  have hMeasurableConditionIdentity_13 : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (f₂ α) := by rw [hf₂]; exact fun α => measurableConditionGtMin_6 (h₂ α) (hc α)
  set B : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => A ω - Δ ω with hB
  let addMonoidHomZMod_5 := AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  let addMonoidHomZMod_4 := AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  have hProdIdentity_4 : IsUniformLocal (pairVariables A B) := artinLSeriesIsSaturated_2 coneInProof_50 (addMonoidHomZMod_5.prod (addMonoidHomZMod_5 - addMonoidHomZMod_4))
    (by rintro ⟨u, v⟩; exact ⟨(u, u - v), by simp [addMonoidHomZMod_5, addMonoidHomZMod_4]⟩) fun ω => by simp [pairVariables, addMonoidHomZMod_5, addMonoidHomZMod_4, hB]
  have hProdIdentity_3 : IsUniformLocal (pairVariables B A) := artinLSeriesIsSaturated_2 coneInProof_50 ((addMonoidHomZMod_5 - addMonoidHomZMod_4).prod addMonoidHomZMod_5)
    (by rintro ⟨u, v⟩; exact ⟨(v, v - u), by simp [addMonoidHomZMod_5, addMonoidHomZMod_4]⟩) fun ω => by simp [pairVariables, addMonoidHomZMod_5, addMonoidHomZMod_4, hB]
  have hProdIdentity_22 : IsUniformLocal (pairVariables Δ A) := artinLSeriesIsSaturated_2 coneInProof_50 (addMonoidHomZMod_4.prod addMonoidHomZMod_5)
    (by rintro ⟨u, v⟩; exact ⟨(v, u), by simp [addMonoidHomZMod_5, addMonoidHomZMod_4]⟩) fun ω => by simp [pairVariables, addMonoidHomZMod_5, addMonoidHomZMod_4]
  have hProdIdentity_23 : IsUniformLocal (pairVariables Δ B) := artinLSeriesIsSaturated_2 coneInProof_50 (addMonoidHomZMod_4.prod (addMonoidHomZMod_5 - addMonoidHomZMod_4))
    (by rintro ⟨u, v⟩; exact ⟨(u + v, u), by simp [addMonoidHomZMod_5, addMonoidHomZMod_4]⟩) fun ω => by simp [pairVariables, addMonoidHomZMod_5, addMonoidHomZMod_4, hB]
  have hProdIdentity_16 : IsUniformLocal (pairVariables B Δ) := artinLSeriesIsSaturated_2 coneInProof_50 ((addMonoidHomZMod_5 - addMonoidHomZMod_4).prod addMonoidHomZMod_4)
    (by rintro ⟨u, v⟩; exact ⟨(u + v, v), by simp [addMonoidHomZMod_5, addMonoidHomZMod_4]⟩) fun ω => by simp [pairVariables, addMonoidHomZMod_5, addMonoidHomZMod_4, hB]
  have powMemMem : IsUniformLocal A := submoduleSubmoduleHA coneInProof_50
  have hComapEqHB : IsUniformLocal B := submoduleSubmoduleHA hProdIdentity_3
  have uD : IsUniformLocal Δ := submoduleSubmoduleHA hProdIdentity_22
  obtain ⟨hXMembership_11, hXMembership_6, hXMembership_10, hXMembership_12, -, -⟩ := xMembership_7 S hProdIdentity_4
  obtain ⟨hXMembership_3, hXMembership_9, hXMembership_16, hXMembership_4, -, hXMembership_14⟩ := xMembership_7 S coneInProof_50
  obtain ⟨hXMembership_8, hXMembership_5, hXMembership_7, hXMembership_15, hXMembership_13, -⟩ := xMembership_7 S hProdIdentity_23
  have hG₂ : K • entropyFiltration W Δ ∈ hXMembership_3 := hXMembership_9.smul K _ hXMembership_14
  have hOneBound_47 : K • entropyFiltration W Δ ∈ hXMembership_8 := hXMembership_5.smul K _ hXMembership_13
  have latticeInProof_19 : ZeroFreeHalfPlane.Cone.lNeCard S n ξ₁ A = ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₁ A := by
    rw [← ZeroFreeHalfPlane.Cone.addIdentity_18 S hMeasurableConditionIdentity_16 hMeasurableConditionIdentity_15 powMemMem]
    congr 1
    funext α i μ
    simp [he₁, hf₁, tsub_add_min]
  have latticeInProof_20 : ZeroFreeHalfPlane.Cone.lNeCard S n ξ₂ B = ZeroFreeHalfPlane.Cone.lNeCard S n e₂ B ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ B := by
    rw [← ZeroFreeHalfPlane.Cone.addIdentity_18 S hAddMembership_2 hMeasurableConditionIdentity_13 hComapEqHB]
    congr 1
    funext α i μ
    simp [he₂, hf₂, tsub_add_min]
  have hq : ZeroFreeHalfPlane.Cone.lNeCard S n ξ₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n ξ₂ B =
      (ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n e₂ B) ⊞₂
        (ZeroFreeHalfPlane.Cone.lNeCard S n f₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ B) := by
    rw [latticeInProof_19, latticeInProof_20]
    exact hXMembership_6.elimBoxEq_2 (coneMembership_2 S hXMembership_6 hXMembership_10 hMeasurableConditionIdentity_16) (coneMembership_2 S hXMembership_6 hXMembership_10 hMeasurableConditionIdentity_15) (coneMembership_2 S hXMembership_6 hXMembership_12 hAddMembership_2)
      (coneMembership_2 S hXMembership_6 hXMembership_12 hMeasurableConditionIdentity_13)
  have triMapIntCastEq : ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n e₂ B =
      ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n e₂ Δ := by
    have h := coneIdentity_66 S hAddMembership_2 hMeasurableConditionIdentity_16 (fun α m μ hμ => by simp only [he₁, he₂]; exact hupImpl α m μ hμ)
      (X := B) (Y := A) (Z := Δ) (-1) 1 (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_neg, Units.val_one]; ring)
      hProdIdentity_3 hProdIdentity_22
    rw [boxMidIdentityEq, ← h, boxMidIdentityEq]
  have hfSImpl : ZeroFreeHalfPlane.Cone.lNeCard S n f₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ B =
      ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ B :=
    (coneIdentity_66 S hMeasurableConditionIdentity_15 hMeasurableConditionIdentity_13 (fun α m μ hμ => by simp only [hf₁, hf₂]; exact hdownImpl α m μ hμ)
      (X := A) (Y := B) (Z := Δ) 1 (-1) (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_one]; ring) hProdIdentity_4 hProdIdentity_23).symm
  have hff : (ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ B) ⊞₂ K • entropyFiltration W Δ =
      (ZeroFreeHalfPlane.Cone.lNeCard S n f₂ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ) ⊞₂ K • entropyFiltration W Δ := by
    have hle := ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S hMeasurableConditionIdentity_13 (ϱ := K)
      (fun α μ hμ => by simp only [hf₂]; exact (min_le_left _ _).trans (hK₂ α 0 μ hμ)) B Δ hProdIdentity_16
    have hBD : (fun ω => B ω + Δ ω) = A := funext fun ω => by simp [hB]
    beta_reduce at hle
    rw [hBD] at hle
    rw [hXMembership_5.elimInProof (coneMembership_2 S hXMembership_5 hXMembership_7 hMeasurableConditionIdentity_15) (coneMembership_2 S hXMembership_5 hXMembership_15 hMeasurableConditionIdentity_13) hOneBound_47, ← hle,
      ← hXMembership_9.elimInProof (coneMembership_2 S hXMembership_9 hXMembership_4 hMeasurableConditionIdentity_15) (coneMembership_2 S hXMembership_9 hXMembership_16 hMeasurableConditionIdentity_13) hG₂,
      boxMidIdentityEq (ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ)]
  have hn : radius (ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ B) =
      radius (ZeroFreeHalfPlane.Cone.lNeCard S n f₂ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ) := by
    have i1Impl := matrixEqCone_4 S hMeasurableConditionIdentity_15 hMeasurableConditionIdentity_13 hMeasurableConditionIdentity_15 hMeasurableConditionIdentity_13 hProdIdentity_23
    have i2Impl := matrixEqCone_4 S hMeasurableConditionIdentity_13 hMeasurableConditionIdentity_15 hMeasurableConditionIdentity_13 hMeasurableConditionIdentity_15 coneInProof_50
    rw [matrixEqPow] at i1Impl i2Impl
    exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 (by rw [i1Impl, i2Impl]; ring)
  have hef : conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n e₂ Δ)
      (ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ B) =
      conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n e₂ Δ)
        (ZeroFreeHalfPlane.Cone.lNeCard S n f₂ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ) := by
    conv_lhs => rw [← triMapIntCastEq, ← hfSImpl]
    rw [matrixEqCone_4 S hMeasurableConditionIdentity_16 hAddMembership_2 hMeasurableConditionIdentity_15 hMeasurableConditionIdentity_13 hProdIdentity_4, matrixEqCone_4 S hMeasurableConditionIdentity_16 hAddMembership_2 hMeasurableConditionIdentity_13 hMeasurableConditionIdentity_15 coneInProof_50]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => coneIdentity_99 fun i μ hμ => ?_
    · simp only [he₁, hf₁, hf₂]
      exact (maxEqMin_4 (hupImpl α i μ hμ) (hdownImpl α i μ hμ)).2.2.1
    · simp only [he₂, hf₁, hf₂]
      exact (maxEqMin_4 (hupImpl α i μ hμ) (hdownImpl α i μ hμ)).2.2.2
  have he : ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n e₂ Δ ∈ hXMembership_3 :=
    hXMembership_9.box _ (coneMembership_2 S hXMembership_9 hXMembership_16 hMeasurableConditionIdentity_16) _ (coneMembership_2 S hXMembership_9 hXMembership_4 hAddMembership_2)
  have hf' : ZeroFreeHalfPlane.Cone.lNeCard S n f₂ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ ∈ hXMembership_3 :=
    hXMembership_9.box _ (coneMembership_2 S hXMembership_9 hXMembership_16 hMeasurableConditionIdentity_13) _ (coneMembership_2 S hXMembership_9 hXMembership_4 hMeasurableConditionIdentity_15)
  have polynomialPadicAlgCl_2 := matrixHfEq hXMembership_9 he hf' hG₂ hff hn hef
  have hmax : ZeroFreeHalfPlane.Cone.lNeCard S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A =
      ZeroFreeHalfPlane.Cone.lNeCard S n e₁ A ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₂ A := by
    rw [← ZeroFreeHalfPlane.Cone.addIdentity_18 S hMeasurableConditionIdentity_16 hMeasurableConditionIdentity_13 powMemMem]
    refine coneIdentity_101 S (fun α m μ hμ => ?_) A
    simp only [he₁, hf₂, Pi.add_apply]
    exact (maxEqMin_4 (hupImpl α m μ hμ) (hdownImpl α m μ hμ)).1
  have hminImpl : ZeroFreeHalfPlane.Cone.lNeCard S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ =
      ZeroFreeHalfPlane.Cone.lNeCard S n e₂ Δ ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n f₁ Δ := by
    rw [← ZeroFreeHalfPlane.Cone.addIdentity_18 S hAddMembership_2 hMeasurableConditionIdentity_15 uD]
    refine coneIdentity_101 S (fun α m μ hμ => ?_) Δ
    simp only [he₂, hf₁, Pi.add_apply]
    exact (maxEqMin_4 (hupImpl α m μ hμ) (hdownImpl α m μ hμ)).2.1
  rw [hq, triMapIntCastEq, hfSImpl, polynomialPadicAlgCl_2, hmax, hminImpl, ← hXMembership_9.elimInProof he hf' hG₂,
    ← hXMembership_9.elimInProof (hXMembership_9.box _ (coneMembership_2 S hXMembership_9 hXMembership_16 hMeasurableConditionIdentity_16) _ (coneMembership_2 S hXMembership_9 hXMembership_16 hMeasurableConditionIdentity_13))
      (hXMembership_9.box _ (coneMembership_2 S hXMembership_9 hXMembership_4 hAddMembership_2) _ (coneMembership_2 S hXMembership_9 hXMembership_4 hMeasurableConditionIdentity_15)) hG₂,
    hXMembership_9.elimBoxEq_2 (coneMembership_2 S hXMembership_9 hXMembership_16 hMeasurableConditionIdentity_16) (coneMembership_2 S hXMembership_9 hXMembership_4 hAddMembership_2) (coneMembership_2 S hXMembership_9 hXMembership_16 hMeasurableConditionIdentity_13)
      (coneMembership_2 S hXMembership_9 hXMembership_4 hMeasurableConditionIdentity_15)]

end ArtinLSeries.IsSaturatedImpl.ConesTsubLeTsubIffRightTheory
