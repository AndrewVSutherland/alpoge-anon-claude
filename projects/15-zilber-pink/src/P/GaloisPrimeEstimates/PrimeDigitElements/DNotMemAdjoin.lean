module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Submodule
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : TendstoFinsetSumCondition} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.ZeroFreeHalfPlane.Field.QuantitativeImpl.MvPolynomialReflMoveIntegerCases.measurableConditionOfApply_3 (C : MvPolynomialReflMoveIntegerCases g n R τ₀ τ₁ ϑ) (r : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    MeasurableCondition n (C.S r τ').of_applyInProof :=
  (C.S r τ').measurableConditionOfApply fun i => C.valuationLeOne_2 r τ' i

theorem _root_.ZeroFreeHalfPlane.Field.QuantitativeImpl.MvPolynomialReflMoveIntegerCases.ofApplyEqZero_2 (C : MvPolynomialReflMoveIntegerCases g n R τ₀ τ₁ ϑ) (τ' : L ≃ₐ[ℚ] L) :
    (C.S 0 τ').of_applyInProof = 0 := by
  funext m μ
  unfold DepTauCardDepData.of_applyInProof
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.yEqZero τ' i, if_neg (by omega)]

section NameSpanChartKindData
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def dNotMemAdjoin (r : ℕ) (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem inlInrEqJ {r : ℕ} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.inlInr_16 r (G.dNotMemAdjoin r hr j) = j := by
  unfold dNotMemAdjoin
  split_ifs with h1 h2 h3 <;> simp [inlInr_16] <;> omega

theorem truncIdentity_9 (C : MvPolynomialReflMoveIntegerCases g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) (j : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    G.truncInlInr C r (G.dNotMemAdjoin r hr j, τ') = (C.S (G.n - j) τ').of_applyInProof := by
  unfold truncInlInr
  by_cases hj : j ≤ G.n
  · rw [G.inlInrEqJ hr hj]
  · have h : G.inlInr_16 r (G.dNotMemAdjoin r hr j) = G.n := by
      unfold dNotMemAdjoin
      split_ifs with h1 h2 h3 <;> simp [inlInr_16] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem iffBoth {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.dNotMemAdjoin r hr i = G.dNotMemAdjoin r hr j) :
    i = j := by
  rw [← G.inlInrEqJ hr hi, ← G.inlInrEqJ hr hj, h]

theorem inlInrIdentity {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.inlInr_16 r α < G.n) :
    G.dNotMemAdjoin r hr (G.inlInr_16 r α) = α := by
  rcases α with _ | a | b
  · simp [inlInr_16, dNotMemAdjoin]
  · have := a.2
    simp [inlInr_16, dNotMemAdjoin, a.2]
  · have := b.2
    simp only [inlInr_16] at hα ⊢
    unfold dNotMemAdjoin
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem unpairPairValuationIdentity {k : ℕ} (hk : k < G.n) : IsUniformLocal (G.X k) := by
  have h1 := ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω))) G.valuationIdentity_2
  exact (iffCardSubmoduleIndep.1 h1).1 ⟨k, hk⟩

end NameSpanChartKindData

theorem castIdentity_6 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.NeZeroSubmoduleZModDigitsData ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' => w.NeZeroSubmoduleZModDigitsData ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem spanGt_2 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n) (hn : G.n ≤ sc.n + 1)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (lb : ι → L ≃ₐ[ℚ] L) (hcd : ∀ i ∈ s, cd i < G.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → lb i = lb j → i = j)
    (hcov : ∀ j < G.n, ∀ τ' : L ≃ₐ[ℚ] L, ∃ i ∈ s, cd i = j ∧ lb i = τ')
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (hc : w.algebraMapInProof ≤ sc.T) (hω : w.subalgebraInProof sc.ω)
    (Z : ∀ i, MixedSampleSpace → expIdentity w.D (q i)) (hZImpl : ∀ i ∈ s, IsUniformLocal (Z i)) (V : Option (Fin r ⊕ Fin (G.n - r)) → MixedSampleSpace → 𝓞 L)
    (hV : ∀ i ∈ s, V (G.dNotMemAdjoin r hr (cd i)) = w.submoduleInProof_5 1 (Z i)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.algebraMapInProof * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.SubmoduleZModCondition sc (G.truncInlInr C r) V (boxSum s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega) 1
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (hZImpl i₀ hi₀))
  have hMem_20 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.linearIndependentMemSubmodule 1)]
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    have h0 : s.card ≤ (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card :=
      Finset.card_le_card_of_injOn (fun i => (cd i, lb i))
        (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (hcd i hi), Finset.mem_univ _⟩))
        fun i hi j hj h => hinj i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, hMem_20] at h0
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  let e : ι → Option (Fin r ⊕ Fin (G.n - r)) × (L ≃ₐ[ℚ] L) := fun i => (G.dNotMemAdjoin r hr (cd i), lb i)
  have heImpl : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h =>
    hinj i hi j hj (G.iffBoth hr (hcd i hi).le (hcd j hj).le (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.truncInlInr C r α = 0 := by
    intro α hα
    by_cases h : G.inlInr_16 r α.1 < G.n
    · obtain ⟨i, hi, hci, hli⟩ := hcov _ h α.2
      exact absurd (Prod.ext (by simp only [e]; rw [hci, G.inlInrIdentity hr α.1 h]) hli) (hα i hi)
    · show (C.S (G.n - G.inlInr_16 r α.1) α.2).of_applyInProof = 0
      rw [show G.n - G.inlInr_16 r α.1 = 0 by omega]
      exact C.ofApplyEqZero_2 _
  have ha : ∀ α, MeasurableCondition sc.n (G.truncInlInr C r α) := fun α => C.measurableConditionOfApply_3 _ _
  let J' : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (e i).2 (q i) sc.n (G.truncInlInr C r (e i)) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun a'' => w.NeZeroSubmoduleZModDigitsData sc.ω (lb i) (q i) sc.n a'' G₀ G₀ e₀ sc.τ ε₀)
      (G.truncIdentity_9 C hr (cd i) (lb i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => castIdentity_6 (G.truncIdentity_9 C hr (cd i) (lb i)).symm (J i)
  have key := w.spanGt (sc := sc) s hcard (by nlinarith) e heImpl (G.truncInlInr C r) ha0 ha J' hω hε₀ Z hZImpl V
    hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ logInProof_163 (by push_cast; linarith)
    (by push_cast; linarith)
  simpa only [hY] using key

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
