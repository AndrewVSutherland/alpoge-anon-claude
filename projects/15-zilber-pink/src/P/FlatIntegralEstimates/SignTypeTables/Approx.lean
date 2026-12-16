module
public import P.FlatIntegralEstimates.SignTypeTables.NotInPrime
public import P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

variable {X : matrixInProof_7} {D : primeSubmodule} {R : UltrafilterFilterAtTopUniformOnData} {τ : Fin 7 → ℝ≥0}

private theorem submatrixIdentityEqL {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : FamElimInrDepNilData n, β.submatrixIdentity = l := by
  by_cases h : l = 6
  · exact ⟨none, h ▸ rfl⟩
  · refine ⟨some (⟨l, ?_⟩, ⟨0, hn⟩), Fin.ext rfl⟩
    have : (l : ℕ) ≠ 6 := fun e => h (Fin.ext e)
    omega

private theorem tNeZero_3 {n : ℕ} {t : FamElimInrDepNilData n → ℝ≥0} (β : FamElimInrDepNilData n) (h : t β ≠ 0) : t ≠ 0 :=
  fun e => h (by simp [e])

private theorem depInProof_64 (s : UltrafilterTendstoAtTopRepData) (h0 : IntegralIdentityLogCondition R τ 0) :
    (s.M (V := Pt uniformOnInProof) R.n).ForAllDataInProof fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2 := by
  simp only [UltrafilterTendstoAtTopRepData.M, submoduleInProof_6.submoduleIffForAllData, submoduleInProof_6.atomIff, List.mem_map]
  refine ⟨⟨h0, Or.inl (tNeZero_3 none (by simp [UltrafilterTendstoAtTopRepData.integralIdentity]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨⟨h0, Or.inl (tNeZero_3 β (by simp [UltrafilterTendstoAtTopRepData.integralIdentity]))⟩, h0, Or.inr (tNeZero_3 β (by simp))⟩

private theorem depInProof_57 (s : UltrafilterTendstoAtTopRepData) (h0 : IntegralIdentityLogCondition R τ 0) :
    (s.idealMvPowerSeries (V := Pt uniformOnInProof) R.n).ForAllDataInProof fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2 := by
  refine ⟨depInProof_64 s h0, ?_⟩
  simp only [submoduleInProof_6.forAllData, submoduleInProof_6.atomIff, List.mem_map]
  refine ⟨⟨h0, Or.inr (tNeZero_3 none (by simp [UltrafilterTendstoAtTopRepData.aevalEqRange]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨h0, Or.inl (tNeZero_3 β (by simp [UltrafilterTendstoAtTopRepData.integralIdentity]))⟩

theorem UltrafilterTendstoAtTopRepData.depGt_7 (s : UltrafilterTendstoAtTopRepData) (h0 : IntegralIdentityLogCondition R τ 0) (hn : 0 < R.n) {x : IhCases (Pt uniformOnInProof)} (hx : x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R τ) :
    (s.S R.n x).ForAllDataInProof fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2 := by
  obtain ⟨hok, hadm⟩ := hx
  cases x with
  | t z T θ =>
    obtain ⟨l, hl⟩ := hok.1
    obtain ⟨β, hβ⟩ := submatrixIdentityEqL hn l
    refine ⟨⟨depInProof_64 s h0, hadm, Or.inl (tNeZero_3 β ?_)⟩, depInProof_57 s h0⟩
    simp [UltrafilterTendstoAtTopRepData.isOpenMemTarget, hβ, hl]
  | c ω γ =>
    obtain ⟨l, hl⟩ := hok.2.1
    obtain ⟨β, hβ⟩ := submatrixIdentityEqL hn l
    refine ⟨⟨depInProof_64 s h0, h0, Or.inr (tNeZero_3 β ?_)⟩, depInProof_57 s h0⟩
    have : ω l ≠ 0 := fun e => by simp [e] at hl
    simpa [UltrafilterTendstoAtTopRepData.aevalEqRange, hβ] using this

private theorem depInProof_66 (s : UltrafilterTendstoAtTopRepData) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.M (V := V) n).map (DepTightData.map f) = s.M n := by
  simp [UltrafilterTendstoAtTopRepData.M, submoduleInProof_6.map, submoduleInProof_6.submoduleIdentity_52, submoduleInProof_6.accCardIdentity_2, submoduleInProof_6.atomIdentity_2, List.map_map, Function.comp_def,
    DepTightData.map, UltrafilterTendstoAtTopRepData.integralIdentity, hf]

private theorem depInProof_71 (s : UltrafilterTendstoAtTopRepData) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.idealMvPowerSeries (V := V) n).map (DepTightData.map f) = s.idealMvPowerSeries n := by
  rw [UltrafilterTendstoAtTopRepData.idealMvPowerSeries, UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.map, submoduleInProof_6.accCardIdentity_2, ← submoduleInProof_6.map, depInProof_66 s n f hf]
  simp [submoduleInProof_6.submoduleIdentity_34, submoduleInProof_6.atomIdentity_2, List.map_map, Function.comp_def, DepTightData.map, UltrafilterTendstoAtTopRepData.integralIdentity,
    UltrafilterTendstoAtTopRepData.aevalEqRange, hf]

private theorem depIdentity_55 (s : UltrafilterTendstoAtTopRepData) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (a : IhCases V) : (s.S n a).map (DepTightData.map f) = s.S n (a.map f) := by
  have hM := depInProof_66 s n f hf
  have hO := depInProof_71 s n f hf
  simp only [submoduleInProof_6.map] at hM hO
  cases a <;>
    simp only [UltrafilterTendstoAtTopRepData.S, IhCases.map, submoduleInProof_6.map, submoduleInProof_6.accCardIdentity_3, submoduleInProof_6.accCardIdentity_2, submoduleInProof_6.atomIdentity_2, hM, hO] <;>
    simp [DepTightData.map, UltrafilterTendstoAtTopRepData.isOpenMemTarget, UltrafilterTendstoAtTopRepData.aevalEqRange, hf]

theorem UltrafilterTendstoAtTopRepData.accCardIdentity_5 (s : UltrafilterTendstoAtTopRepData) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (x : submoduleInProof_6 (IhCases V)) : (x.accCard (s.S n)).map (DepTightData.map f) = (x.map (IhCases.map f)).accCard (s.S n) := by
  rw [submoduleInProof_6.map, submoduleInProof_6.map, submoduleInProof_6.accCardIdentity, submoduleInProof_6.accCardIdentity]
  congr 1
  funext a
  rw [submoduleInProof_6.atomIdentity_2, ← submoduleInProof_6.map, depIdentity_55 s n f hf]

private theorem isLocalRingIffValuation_3 (i m : ℕ) : finrankBound i m 0 = 0 := by
  funext l
  simp [finrankBound]

private theorem relBound_49 (W : TightValInvCornerData X R τ) (s : UltrafilterTendstoAtTopRepData) (hn : 0 < R.n) (h0 : IntegralIdentityLogCondition R τ 0) {q : submoduleInProof_290 (Pt uniformOnInProof)}
    (hq : (q.1.ForAllDataInProof fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R τ) ∧ q.2.ForAllDataInProof fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R τ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in R.filterPrimes, |RealValuedLattice.rel (W.ev s q.1) (W.ev s q.2) -
      RealValuedLattice.rel (((q.1.map (IhCases.map (finrankBound p.1 _))).accCard (s.S R.n)).eval (prodGt_2 (W.ζ p) (W.E p) (W.σ p)))
        (((q.2.map (IhCases.map (finrankBound p.1 _))).accCard (s.S R.n)).eval (prodGt_2 (W.ζ p) (W.E p) (W.σ p)))| ≤ δ := by
  have hallImpl : ∀ x : submoduleInProof_6 (IhCases (Pt uniformOnInProof)), x.ForAllDataInProof (fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R τ) →
      (x.accCard (s.S R.n)).ForAllDataInProof fun a => IntegralIdentityLogCondition R τ a.y ∧ a.ElimInrCondition_2 :=
    fun x hx => submoduleInProof_6.ForAllDataInProof.accCard (fun _ ha => s.depGt_7 h0 hn ha) hx
  filter_upwards [Metric.tendsto_nhds.1 (W.red _ _ (hallImpl _ hq.1) (hallImpl _ hq.2)) δ hδ] with p hp
  rw [Real.dist_eq, UltrafilterTendstoAtTopRepData.accCardIdentity_5 s R.n _ (isLocalRingIffValuation_3 p.1 _), UltrafilterTendstoAtTopRepData.accCardIdentity_5 s R.n _ (isLocalRingIffValuation_3 p.1 _)] at hp
  rw [abs_sub_comm]
  exact hp.le

theorem TightValInvCornerData.approx (W : TightValInvCornerData X R τ) (hD : SubmoduleForAllDataCondition_2 X D) (hn : 0 < R.n) (h0 : IntegralIdentityLogCondition R τ 0) (𝒲 : List (submoduleInProof_290 (Pt uniformOnInProof)))
    (defaultInProof_2 : ∀ q ∈ 𝒲, (q.1.ForAllDataInProof fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R τ) ∧ q.2.ForAllDataInProof fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R τ) {η : ℝ} (hη : 0 < η) :
    ∃ s : UltrafilterTendstoAtTopRepData, ∀ᶠ p in R.filterPrimes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |RealValuedLattice.rel (W.ev s q.1) (W.ev s q.2) - ℓ * D p.2 R.n (s.N * W.σ p)
        (q.1.map (IhCases.map (finrankBound p.1 _))) (q.2.map (IhCases.map (finrankBound p.1 _)))| ≤ η * ℓ := by
  obtain ⟨s, v₀, σ₀, hv₀, hs⟩ := hD R.n 𝒲 (η / 2) hn
    (fun q hq => ⟨(defaultInProof_2 q hq).1.mono fun _ h => h.1, (defaultInProof_2 q hq).2.mono fun _ h => h.1⟩) (half_pos hη)
  refine ⟨s, ?_⟩
  have hδ : 0 < η * v₀ / 2 := by positivity
  have valuationAlgebraMap_5 := (Filter.eventually_all_finite 𝒲.finite_toSet).2
    fun q hq => relBound_49 W s hn h0 (defaultInProof_2 q hq) hδ
  have key : ∀ {a b c ℓ : ℝ}, v₀ ≤ ℓ → |a - b| ≤ η * v₀ / 2 → |b - c| ≤ η / 2 * ℓ → |a - c| ≤ η * ℓ := by
    intro a b c ℓ hℓ hab hbc
    have := abs_sub_le a b c
    have := mul_le_mul_of_nonneg_left hℓ hη.le
    linarith
  filter_upwards [W.ex, W.factorialBound.eventually_ge_atTop σ₀, W.small 1, valuationAlgebraMap_5] with p hex hbig finsuppSingle_53 hp
  obtain ⟨hvImpl, hq⟩ :=
    hs p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (finrankBound p.1 _) hex.1 hex.2 hbig (by simpa using finsuppSingle_53)
  exact ⟨_, hv₀.trans_le hvImpl, fun q hq' => key hvImpl (hp q hq') (hq q hq')⟩

end ArithmeticProofFramework.PrimePowerModules
