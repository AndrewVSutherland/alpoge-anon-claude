module

public import P.GaussianGeometryMethod.UltralimitSequences.RealZMODConditionLeMul
public import P.GaussianGeometryMethod.UltralimitSequences.SqrtBound
import P.GaussianGeometryMethod.UltralimitSequences.ExistsEtaleChart

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.DepthAsymptoticsTheory
open AsymptoticsMeasureRealNonnegTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ]

def sqrtBound (R : UltrafilterFilterAtTopUniformOnData) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem towerConstantsSqrtBound (z : σ → ℕ → ℝ) (α : σ) : ConeActMulActionDepthData.TowerConstantsImpl R (sqrtBound R z) (z α) := fun k => ⟨(α, k), rfl⟩

def DerivationIntermediateFieldCondition (W : ConeActMulActionDepthData R) (Z : σ → submoduleProjectiveVarieties) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → submoduleProjectiveVarieties), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) → W.ValuationCondition (sqrtBound R z) P →
    R.LocMeasureCondition_2 Z₂ z → (∀ α, R.RealZMODCondition (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem mulLeCard_2 {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.logHeightLeFinrank_2 (z α)) :
    ∃ H : Fin m → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCondition (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have hkjInProof := fun α => tendstoGtLog_15 Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hkjInProof
  refine projectiveVarietiesMemReal h.1 (fun b α i => u b i ^ k α) ?_
    (h.detNeAlgebraMap (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => filterUpwardsEventually (hkjInProof α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => filterInProof_17 hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (hkjInProof α)).trans_lt (ht α))

theorem mvPolynomialIdentity_10 (W : ConeActMulActionDepthData R) {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : DerivationIntermediateFieldCondition W Z z k a e) {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subInProof i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValuationCondition (sqrtBound R z) P)
    (ok : (valuationSubringInProof.fin fun i => ∏ P ∈ Ps i, P).SubringLamCondition R) (G : Subgroup ProjectiveVarietiesImpl)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCondition (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjectiveVarietiesImpl)⟩
  obtain ⟨p, fix, isOpenMemTarget⟩ := IsCompleteCAT0.distLeR (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.subgroupEquiv_5 _ _ _ ok, W.impSmulGt _ _ _ fun α => ⟨_, h.addGtLog α⟩, dist_comm]
      refine W.distLeE Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hIcoInclusion i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => hIcoInclusion i hi) (hgood P hP) (h.smul g) fun α => ?_
      exact realZMODCondition_5 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, isOpenMemTarget⟩

theorem unionEqNumberField {a' b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a' b c) {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : DerivationIntermediateFieldCondition W.toConeActMulActionDepthData Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.logHeightLeFinrank_2 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valuationSubringInProof.fin (u β)).SubringLamCondition R ∧ (valuationSubringInProof.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtIdentity, hgood⟩ := W.good (sqrtBound R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, hTendstoGtLog⟩ :=
    R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtIdentity 1 (UltrafilterFilterAtTopUniformOnData.cGt 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrImpl⟩ := mulLeCard_2 h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hk ht
  have point := fun β => (hH.projectiveVarietiesIdentity β).elim fun G hG => (mvPolynomialIdentity_10 W.toConeActMulActionDepthData h st
    (fun i => (hPs β i).trans (hIcoInclusion i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (finInProof_6 hw (hTendstoGtLog β)) G fun g hg α => hcongrImpl β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix isOpenMemTarget using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨finInProof_6 hw (hTendstoGtLog β), UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (hTendstoGtLog β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, isOpenMemTarget⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end ArithmeticProofFramework.Ultralimits.DepthAsymptoticsTheory
