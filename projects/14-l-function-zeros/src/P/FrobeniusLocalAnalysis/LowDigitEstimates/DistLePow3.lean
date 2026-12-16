module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.DistLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem distLePow_63 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c)
    (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q') {X : MixedSampleSpace → expIdentity w.D q}
    {X' : MixedSampleSpace → expIdentity w.D q'} {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hXZ : IsUniformLocal (pairVariables X Z)) (hX' : IsUniformLocal X')
    (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0} (hasImpl : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinitePlaceInProof : Δ → 𝓞 L)
    (h : eventProbability (fun o => w.submoduleInProof_5 1 X' o ≠ ε * w.submoduleInProof_5 1 X o + infinitePlaceInProof (Z o)) ≤ sc.τ / 8) :
    dist (R.fractionRingAlgebraMap a q' X' ⊞₂ s • entropyFiltration w.W Z) (R.fractionRingAlgebraMap a q X ⊞₂ s • entropyFiltration w.W Z) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hX, -, hIndepIff_75⟩ := indepIff.1 hXZ
  have hZImpl : Loc Z := hIndepIff_75.2.1
  obtain ⟨hm1, hmn, g, ⟨-, -, hPowIdentity_14, hAlgebraMapLeT⟩, -, hdiscInProof_2⟩ := id ha
  have hn : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hcTImpl : w.algebraMapInProof ≤ (UltrafilterTendstoAtTopRepData.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans hAlgebraMapLeT
  have hinImpl : w.subalgebraInProof (UltrafilterTendstoAtTopRepData.depth sc m).ω := hPowIdentity_14.2.1
  have hν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.tEqLeSelfPowLe]
  have hx' := R.submoduleZMod_16 (ν := Unit) m (fun _ => a) (fun _ => q') (fun _ => X') (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  have hx := R.submoduleZMod_16 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have key := SumAntidiagonalSuccHbdTheory.distLePow_51 w hcTImpl hinImpl
    (fun i => by rw [hn]; simpa using (hdiscInProof_2 i.2).1) hs (fun i μ => by simpa using hasImpl i.2 0 μ) hx' hx hZImpl hH
    (fun _ => ε) (fun _ => hε) (fun _ => infinitePlaceInProof) (fun _ => h) (fun P hP => by
      have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
      obtain ⟨hb, realInProof_31⟩ := SumAntidiagonalSuccHbdTheory.cardLePow_62 w hc ha hq hP
      have hDepthIdentity : (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q := by rw [hn]; exact realInProof_31
      have hb' : (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) / q ≤ 7 / 8 * sc.τ := by
        rw [hn]; exact hb
      obtain ⟨E₀, distInProof_12, hIndepIdentity_18⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory.zModGtSubmodule w hSp _ hDepthIdentity hX hZImpl hIndepIff_75
      exact ⟨E₀, ⟨distInProof_12.1, fun α σ => (distInProof_12.2 α σ).trans hb'⟩, hIndepIdentity_18⟩)
  simp only [Finset.univ_unique, spanIdentity_8, one_smul] at key
  exact key

theorem distLeMul_9 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q') {X : MixedSampleSpace → expIdentity w.D q} {X' : MixedSampleSpace → expIdentity w.D q'} {Δ : Type}
    [Fintype Δ] {Z : MixedSampleSpace → Δ} (hXZ : IsUniformLocal (pairVariables X Z)) (hX' : IsUniformLocal X') (hH : H Z ≤ sc.T ^ 2) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinitePlaceInProof : Δ → 𝓞 L)
    (h : eventProbability (fun o => w.submoduleInProof_5 1 X' o ≠ ε * w.submoduleInProof_5 1 X o + infinitePlaceInProof (Z o)) ≤ sc.τ / 8) :
    dist (R.fractionRingAlgebraMap a q' X' ⊞₂ entropyFiltration w.W Z) (R.fractionRingAlgebraMap a q X ⊞₂ entropyFiltration w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := id ha
  have key := distLePow_63 R hc ha hq hq' hXZ hX' hH (s := 1) (fun τ k μ => (hdiscInProof_2 τ).2.2 k μ) le_rfl
    ε hε infinitePlaceInProof h
  simpa only [one_smul] using key

theorem distLePow_28 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q') {X : MixedSampleSpace → expIdentity w.D q} {X' : MixedSampleSpace → expIdentity w.D q'} {Δ : Type}
    [Fintype Δ] {Z : MixedSampleSpace → Δ} (hXZ : IsUniformLocal (pairVariables X Z)) (hX' : IsUniformLocal X') (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0}
    (hasImpl : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (infinitePlaceInProof : Δ → 𝓞 L)
    (h : eventProbability (fun o => w.submoduleInProof_5 1 X' o ≠ ε * w.submoduleInProof_5 1 X o + infinitePlaceInProof (Z o)) ≤ sc.τ / 8) :
    dist (R.fractionRingAlgebraMap a q' X' ⊞₂ s • entropyFiltration w.W Z) (R.fractionRingAlgebraMap a q X ⊞₂ s • entropyFiltration w.W Z) ≤ 3 * (sc.e * sc.T ^ 2) := by
  have key := distLePow_63 R hc ha hq hq' hXZ hX' hH hasImpl hs ε hε infinitePlaceInProof h
  have h0 : 0 ≤ sc.e * sc.T ^ 2 := mul_nonneg sc.valuePos.le (sq_nonneg _)
  linarith

theorem distLePow_15 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → MeasurableBddAboveCarrier L} (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, lamInProof w sc c B m (a i))
    (hq : ∀ i, IntegralIdentityLogCondition w sc m (q i)) (hq' : ∀ i, IntegralIdentityLogCondition w sc m (q' i)) {X : ∀ i, MixedSampleSpace → expIdentity w.D (q i)}
    {X' : ∀ i, MixedSampleSpace → expIdentity w.D (q' i)} {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hXZ : IsUniformLocal (pairVariables (fun o i => X i o) Z)) (hX' : ∀ i, IsUniformLocal (X' i)) (hH : H Z ≤ sc.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε i = k) (infinitePlaceInProof : ν → Δ → 𝓞 L)
    (h : ∀ i, eventProbability (fun o => w.submoduleInProof_5 1 (X' i) o ≠ ε i * w.submoduleInProof_5 1 (X i) o + infinitePlaceInProof i (Z o)) ≤ sc.τ / 8) :
    dist ((boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q' i) (X' i)) ⊞₂ entropyFiltration w.W Z)
      ((boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q i) (X i)) ⊞₂ entropyFiltration w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨hEvalAddMonoidHomIdentity, -, hIndepIff_75⟩ := indepIff.1 hXZ
  have hZImpl : Loc Z := hIndepIff_75.2.1
  have hX : ∀ i, IsUniformLocal (X i) := (iffCardSubmoduleIndep.1 hEvalAddMonoidHomIdentity).1
  rcases isEmpty_or_nonempty ν with realInProof_32 | ⟨⟨i₀⟩⟩
  · have hb : (boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q' i) (X' i)) =
        boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q i) (X i) := spanIdentity fun i _ => isEmptyElim i
    rw [hb, dist_self]
    exact mul_nonneg sc.valuePos.le (sq_nonneg _)
  obtain ⟨hm1, hmn, g, ⟨-, -, hPowIdentity_14, hAlgebraMapLeT⟩, -, -⟩ := id (ha i₀)
  have hn : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hcTImpl : w.algebraMapInProof ≤ (UltrafilterTendstoAtTopRepData.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans hAlgebraMapLeT
  have hinImpl : w.subalgebraInProof (UltrafilterTendstoAtTopRepData.depth sc m).ω := hPowIdentity_14.2.1
  have hx' := R.submoduleZMod_16 m a q' X' (fun _ => 1) hν ha hq' hX' (fun _ => le_rfl)
  have hx := R.submoduleZMod_16 m a q X (fun _ => 1) hν ha hq hX (fun _ => le_rfl)
  have key := SumAntidiagonalSuccHbdTheory.distLePow_51 w hcTImpl hinImpl (ϱ := 1)
    (fun i => by
      obtain ⟨-, -, g', -, -, hdiscInProof_2⟩ := id (ha i.1)
      rw [hn]; simpa using (hdiscInProof_2 i.2).1) le_rfl
    (fun i μ => by
      obtain ⟨-, -, g', -, -, hdiscInProof_2⟩ := id (ha i.1)
      simpa using (hdiscInProof_2 i.2).2.2 0 μ) hx' hx hZImpl hH ε hε infinitePlaceInProof h
    (fun P hP => by
      have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
      have hDepthIdentity : ∀ α, (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q α := fun α => by
        rw [hn]; exact (SumAntidiagonalSuccHbdTheory.cardLePow_62 w hc (ha α) (hq α) hP).2
      have hb' : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) / q α ≤ 7 / 8 * sc.τ :=
        fun α => by rw [hn]; exact (SumAntidiagonalSuccHbdTheory.cardLePow_62 w hc (ha α) (hq α) hP).1
      exact SumAntidiagonalSuccHbdTheory.zModGtSubmodule_2 w hSp _ hDepthIdentity hEvalAddMonoidHomIdentity hZImpl hIndepIff_75 hb')
  simp only [one_smul] at key
  exact key

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
