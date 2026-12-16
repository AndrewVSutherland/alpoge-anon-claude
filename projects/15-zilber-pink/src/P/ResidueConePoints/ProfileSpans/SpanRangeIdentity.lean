module
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.LogMeasureWeights.ConePointAverages.AddIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

theorem toSubmoduleBound (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (h : ∀ i, ∀ μ ∈ windowRange p, a i μ ≤ b i μ) :
    Le (spanRange S n a) (spanRange S n b) := by
  have hs := Order.submoduleZMod_77 S ha hb 0 (fun m μ hμ => by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact IsDenseHjTheory.submoduleIff_11.1 hs

theorem spanRangeGt (ha : MeasurableCondition n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ windowRange p, a 0 μ ≤ ϱ) :
    Le (spanRange S n a) fun E => ϱ • entropyFiltration W E := by
  have hAddBound_18 := Order.measurableConditionGt ha
  have hbdImpl : ∃ B : ℝ≥0, ∀ μ, a 0 μ ≤ B := by obtain ⟨B, hB⟩ := ha.2.1; exact ⟨B, hB 0⟩
  have hCutEqMin : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p (a 0)) := Order.filterInProof_7 (ha.1 0) hbdImpl
  have h1 : Le (spanRange S n a) (spanRange S n (coneInProof_2 n (a 0))) := by
    refine toSubmoduleBound S ha hAddBound_18 fun i μ _ => ?_
    unfold coneInProof_2
    split_ifs with hi
    · exact Order.antitoneGt_4 ha μ (Nat.zero_le i)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  have h2 : Le (spanRange S n (coneInProof_2 n (a 0))) fun E => ϱ • entropyFiltration W E := by
    intro E E' hE
    have hsum : IsUniformLocal (fun ω => E ω + E' ω) := (IsUniformLocal.addGt hE id).computableGt
    rw [spanRangeIdentity_9 S (ha.1 0) hbdImpl le_rfl hsum, spanRangeIdentity_9 S (ha.1 0) hbdImpl le_rfl hE.computableGt]
    refine S.lamGt_2 hCutEqMin (fun μ => ?_) le_rfl E E' hE
    rw [Order.mulIdentity_65]
    split_ifs with hμ
    · exact h μ hμ
    · exact zero_le
  exact Le.trans (spanRange_4 S ha).eqv (spanRange_4 S hAddBound_18) ((submoduleInProof_64 (W := W)).eqv.smul ϱ) h1 h2

theorem spanRangeIdentity_4 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ windowRange p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) :
    spanRange S n a (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ spanRange S n c E' =
      spanRange S n a E ⊞₂ spanRange S n c E' := by
  have hβ : (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω => (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu : (β : ZMod (p ^ n)) * (↑β⁻¹ : ZMod (p ^ n)) = 1 := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, spanRangeIdentity_8 S ha β (IsDenseHjTheory.addGt_4 hE _).computableGt]
  exact Order.submoduleZMod_77 S ha hc i h _ E E' hE

theorem spanRangeIdentity_3 {Δ : Type} {Z : MixedSampleSpace → Δ} (κ : Δ → ZMod (p ^ n)) (ha : MeasurableCondition n a) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ windowRange p, a 0 μ ≤ ϱ) (hE : IsUniformLocal E) (hi : Indep E Z) :
    spanRange S n a (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • entropyFiltration W Z = spanRange S n a E ⊞₂ ϱ • entropyFiltration W Z :=
  addIdentity_10 (spanRange_4 S ha).eqv (spanRangeGt S ha h) hE hi κ

theorem distLeMul_5 (ha : MeasurableCondition n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ windowRange p, a 0 μ ≤ ϱ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂) :
    dist (spanRange S n a E₁) (spanRange S n a E₂) ≤ 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have hm := distLeAdd (spanRange_4 S ha).eqv (valuationIffComap.1 (spanRangeGt S ha h)) h₁ h₂
  simpa using hm

theorem matrixEqAdd_2 (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hc : MeasurableCondition n c) (he : MeasurableCondition n e)
    (hca : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ) (getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (labSpanRange S n a c E₁ E₂ v) (labSpanRange S n b e E₁ E₂ v) = cardEqT p n a b + cardEqT p n c e := by
  obtain ⟨hL, -, -⟩ := zModInfty (p := p) hE v
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : MixedSampleSpace → ZMod (p ^ n)}, MeasurableCondition n d → IsUniformLocal X →
      IsPolarToInvariants (spanRange S n d X) ∧ IsFixedByStabilizer X (spanRange S n d X) := fun hd hX => (S.coneMatrixCondition hX).2 _ (coneSpanRange S hd)
  have hab : IsPolarToInvariants (spanRange S n a (onePointZMod E₁ E₂ v) ⊞₂ spanRange S n b (onePointZMod E₁ E₂ v)) :=
    ((S.coneMatrixCondition hL.computableGt).2 _ (Cone.box (coneSpanRange S ha) (coneSpanRange S hb))).1
  unfold labSpanRange lab
  rw [(distIdentity_2 hL.pEqZero (fix ha hL.computableGt).1 (fix hb hL.computableGt).1 hab (fix ha hL.computableGt).2 (fix hb hL.computableGt).2
    (fix hc hL.snd).2 (fix he hL.snd).2).2.1, matrixIdentity_47 S ha hb hL.computableGt, matrixIdentity_47 S hc he hL.snd]

private theorem spanRangeIdentity_33 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hca : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    labSpanRange S n a c E₁ E₂ v = spanRange S n a (onePointZMod E₁ E₂ v) ⊞₂ spanRange S n c (onePointZMod E₁ E₂ w) ∧
      IsUniformLocal (pairVariables (onePointZMod E₁ E₂ v) (onePointZMod E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := zModInfty (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.addIdentity_134 (E₁ := E₁) (E₂ := E₂) hvw
  have hs := spanRangeIdentity_4 S hc ha 0 (fun m μ hμ => by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold labSpanRange lab
    rw [boxMidIdentityEq, ← hs, ← hw, boxMidIdentityEq]
  · rw [hw]
    exact (IsDenseHjTheory.updateGt hL.swap β χ).swap

theorem matrixEqAdd_4 (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hc : MeasurableCondition n c) (he : MeasurableCondition n e)
    (hca : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ) (getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    conePairing (labSpanRange S n a c E₁ E₂ v) (labSpanRange S n b e E₁ E₂ w) = cardEqT p n a e + cardEqT p n c b := by
  obtain ⟨h₁, hU⟩ := spanRangeIdentity_33 S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := spanRangeIdentity_33 S hb he getDInProof_2 hE (Ne.symm hvw)
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : MixedSampleSpace → ZMod (p ^ n)}, MeasurableCondition n d → IsUniformLocal X →
      IsPolarToInvariants (spanRange S n d X) ∧ IsFixedByStabilizer X (spanRange S n d X) := fun hd hX => (S.coneMatrixCondition hX).2 _ (coneSpanRange S hd)
  have hae : IsPolarToInvariants (spanRange S n a (onePointZMod E₁ E₂ v) ⊞₂ spanRange S n e (onePointZMod E₁ E₂ v)) :=
    ((S.coneMatrixCondition hU.computableGt).2 _ (Cone.box (coneSpanRange S ha) (coneSpanRange S he))).1
  rw [h₁, h₂, boxMidIdentityEq (spanRange S n b _),
    (distIdentity_2 hU.pEqZero (fix ha hU.computableGt).1 (fix he hU.computableGt).1 hae (fix ha hU.computableGt).2 (fix he hU.computableGt).2
      (fix hc hU.snd).2 (fix hb hU.snd).2).2.1, matrixIdentity_47 S ha he hU.computableGt, matrixIdentity_47 S hc hb hU.snd]

theorem addIdentity_69 (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hc : MeasurableCondition n c) (he : MeasurableCondition n e)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    labSpanRange S n (a + b) (c + e) E₁ E₂ v = labSpanRange S n a c E₁ E₂ v ⊞₂ labSpanRange S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := zModInfty (p := p) hE v
  obtain ⟨ℒ, coneInProof_45, h₁, h₂⟩ := Order.xMembership_7 S hL
  unfold labSpanRange lab
  rw [addEqCastAdd S ha hb hL.computableGt, addEqCastAdd S hc he hL.snd]
  exact LevelLift.SmulBoxMatrixInfixlData.elimBoxEq coneInProof_45 (h₁ _ (coneSpanRange S ha)) (h₁ _ (coneSpanRange S hb)) (h₂ _ (coneSpanRange S hc))
    (h₂ _ (coneSpanRange S he))

theorem zModIdentity_31 (ha : MeasurableCondition n a) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    labSpanRange S n a a E₁ E₂ v = labSpanRange S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h0 : onePointZMod (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω; simp [onePointZMod]
  have h0Impl : onePointZMod_2 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₂ := rfl
  unfold labSpanRange lab
  rw [h0, h0Impl]
  rcases v with _ | v
  · exact boxMidIdentityEq _ _
  · have hs := spanRangeIdentity_4 S ha ha 0 (fun m μ _ => by simp) 1 (v.val : ZMod (p ^ n)) hE
    simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hs
    simpa [onePointZMod, onePointZMod_2] using hs

theorem spanRangeIdentity_14 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (h : ∀ m, ∀ μ ∈ windowRange p, a (m + 1) μ ≤ c m μ)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) {v v' : ℤ} (hvImpl : (v : ZMod p) = v') :
    spanRange S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n c E₂ =
      spanRange S n a (fun ω => E₁ ω + (v' : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n c E₂ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 hvImpl
  have hs := spanRangeIdentity_4 S ha hc 1 (by simpa using h) 1 (k : ZMod (p ^ n))
    (IsDenseHjTheory.addGt_4 hE (v : ZMod (p ^ n)))
  rw [← hs]
  congr 2
  funext ω
  have hv' : v' = v + p * k := by linarith
  rw [hv']
  push_cast
  simp only [Fin.val_one, pow_one, Units.val_one, one_mul]
  ring

end ZeroFreeHalfPlane.Cone
