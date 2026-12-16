module
public import P.GaloisPrimeEstimates.TruncatedTowers.Submodule
public import P.GaloisPrimeEstimates.TruncatedTowers.HconeDistSmul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem DepTauCardDepData.measurableConditionOfApply {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {n : ℕ} (hf : ∀ i, S.f i ≤ n) : MeasurableCondition n S.of_applyInProof := by
  refine ⟨fun m => ?_, ⟨g.K, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold DepTauCardDepData.of_applyInProof
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
    · exact measurable_const
  · unfold DepTauCardDepData.of_applyInProof
    calc _ ≤ ∑ _i ∈ Finset.range g.K, (1 : ℝ≥0) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc S.φ i * (g.tendstoGtElimDistinct i).indicator 1 μ ≤ 1 * 1 :=
                mul_le_mul' (S.hOneBound_4 i) (Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
              _ = 1 := one_mul 1
          · exact zero_le_one
      _ = g.K := by simp
  · unfold DepTauCardDepData.of_applyInProof
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m + 1 < S.f i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · funext μ
    unfold DepTauCardDepData.of_applyInProof
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [if_neg (by omega)]

variable {g : TendstoFinsetSumCondition} {Lp : ℕ}

theorem TowerConstantsImpl.measurableConditionTrunc (t : TowerConstantsImpl g Lp) {r n : ℕ} (hr : r ≤ n) : MeasurableCondition n (t.trunc r).of_applyInProof :=
  (t.trunc r).measurableConditionOfApply fun i => (t.truncLeR r i).trans hr

theorem TowerConstantsImpl.truncEqZero_2 (t : TowerConstantsImpl g Lp) : (t.trunc 0).of_applyInProof = 0 := by
  funext m μ
  unfold DepTauCardDepData.of_applyInProof
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t.truncEqZero i, if_neg (by omega)]

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

def dNotMemAdjoin (r : ℕ) (hr : r < L.n) (j : ℕ) : Option (Fin r ⊕ Fin (L.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < L.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨L.n - r - 1, by omega⟩)

theorem inlInrEqJ {r : ℕ} (hr : r < L.n) {j : ℕ} (hj : j ≤ L.n) : L.inlInr_16 r (L.dNotMemAdjoin r hr j) = j := by
  unfold dNotMemAdjoin
  split_ifs with h1 h2 h3 <;> simp [inlInr_16] <;> omega

theorem truncIdentity_9 (t : TowerConstantsImpl g Lp) {r : ℕ} (hr : r < L.n) (j : ℕ) :
    L.truncInlInr t r (L.dNotMemAdjoin r hr j) = (t.trunc (L.n - j)).of_applyInProof := by
  unfold truncInlInr
  by_cases hj : j ≤ L.n
  · rw [L.inlInrEqJ hr hj]
  · have h : L.inlInr_16 r (L.dNotMemAdjoin r hr j) = L.n := by
      unfold dNotMemAdjoin
      split_ifs with h1 h2 h3 <;> simp [inlInr_16] <;> omega
    rw [h, Nat.sub_self, show L.n - j = 0 by omega]

theorem iffBoth {r : ℕ} (hr : r < L.n) {i j : ℕ} (hi : i ≤ L.n) (hj : j ≤ L.n) (h : L.dNotMemAdjoin r hr i = L.dNotMemAdjoin r hr j) :
    i = j := by
  rw [← L.inlInrEqJ hr hi, ← L.inlInrEqJ hr hj, h]

theorem inlInrIdentity {r : ℕ} (hr : r < L.n) (α : Option (Fin r ⊕ Fin (L.n - r))) (hα : L.inlInr_16 r α < L.n) :
    L.dNotMemAdjoin r hr (L.inlInr_16 r α) = α := by
  rcases α with _ | a | b
  · simp [inlInr_16, dNotMemAdjoin]
  · have := a.2
    simp [inlInr_16, dNotMemAdjoin, a.2]
  · have := b.2
    simp only [inlInr_16] at hα ⊢
    unfold dNotMemAdjoin
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem castIdentity_6 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {q : ℕ} [NeZero q] {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.NeZeroSubmoduleZModDigitsData ω q n a R B e τ ε) :
    (cast (congrArg (fun b => w.NeZeroSubmoduleZModDigitsData ω q n b R B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem spanGt_2 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} (t : TowerConstantsImpl g Lp) {r : ℕ} (hr : r < L.n) (hn : L.n ≤ sc.n)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (hcd : ∀ i ∈ s, cd i < L.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → i = j) (hcov : ∀ j < L.n, ∃ i ∈ s, cd i = j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (q i) sc.n (t.trunc (L.n - cd i)).of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ i, MixedSampleSpace → ZMod (q i)) (hZImpl : ∀ i ∈ s, IsUniformLocal (Z i)) (V : Option (Fin r ⊕ Fin (L.n - r)) → MixedSampleSpace → ℤ)
    (hV : ∀ i ∈ s, V (L.dNotMemAdjoin r hr (cd i)) = lieLeNorm (Z i)) (he₀ : 0 < e₀)
    (hε : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10) (he : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T) (hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.SubmoduleZModCondition sc (L.truncInlInr t r) V (boxSum s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega)
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (hZImpl i₀ hi₀))
  let J' : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (q i) sc.n (L.truncInlInr t r (L.dNotMemAdjoin r hr (cd i))) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun b => w.NeZeroSubmoduleZModDigitsData sc.ω (q i) sc.n b G₀ G₀ e₀ sc.τ ε₀) (L.truncIdentity_9 t hr (cd i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => castIdentity_6 (L.truncIdentity_9 t hr (cd i)).symm (J i)
  have hcard : s.card ≤ L.n + 1 := by
    have : s.card ≤ (Finset.range L.n).card :=
      Finset.card_le_card_of_injOn cd (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hcd i hi)))
        fun i hi j hj h => hinj i hi j hj h
    rw [Finset.card_range] at this
    omega
  have hinjImpl : ∀ i ∈ s, ∀ j ∈ s, L.dNotMemAdjoin r hr (cd i) = L.dNotMemAdjoin r hr (cd j) → i = j := fun i hi j hj h =>
    hinj i hi j hj (L.iffBoth hr (hcd i hi).le (hcd j hj).le h)
  have ha0 : ∀ α, (∀ i ∈ s, L.dNotMemAdjoin r hr (cd i) ≠ α) → L.truncInlInr t r α = 0 := by
    intro α hα
    by_cases h : L.inlInr_16 r α < L.n
    · obtain ⟨i, hi, hci⟩ := hcov _ h
      exact absurd (by rw [hci, L.inlInrIdentity hr α h]) (hα i hi)
    · unfold truncInlInr
      rw [show L.n - L.inlInr_16 r α = 0 by omega]
      exact t.truncEqZero_2
  have ha : ∀ α, MeasurableCondition sc.n (L.truncInlInr t r α) := fun α =>
    t.measurableConditionTrunc ((Nat.sub_le _ _).trans hn)
  have key := w.spanGt (sc := sc) s hcard (by omega) (fun i => L.dNotMemAdjoin r hr (cd i)) hinjImpl
    (L.truncInlInr t r) ha0 ha J' hε₀ Z hZImpl V hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ logInProof_163
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

theorem unpairPairValuationIdentity {k : ℕ} (hk : k < L.n) : IsUniformLocal (L.X k) := by
  have h1 := ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω (k : Fin L.n) => L.X k ω)
    (E' := fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.unpairPair j ω, L.ZcImpl j ω))) L.valuationIdentity_2
  exact (iffCardSubmoduleIndep.1 h1).1 ⟨k, hk⟩

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
