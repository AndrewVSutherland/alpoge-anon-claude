import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport

noncomputable section

open Set Filter Topology Metric
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (MvPolynomialPolynomialConstBallData)
open PointedCurveAlgebra (shift)

variable {g k : ℕ}

private theorem shiftIdentity_27 {R : Type} [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [PointedCurveAlgebra.shift]

private theorem subalgebraCoeSmulEq {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have hc : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hc, HahnSeries.C_mul_eq_smul]

private theorem valueEqSum_2 (pl : MetricDistPData) {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) {p : ℕ → ℂ} (hp : IsPointInProof C p)
    (a : Fin k → ℂ) : valueImpl p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hvalImpl, -⟩ := (pl ℂ g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have h : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • (⟨C.f j, mem j⟩ : C.ring) : C.ring) : ℂ⸨X⸩) := by
    simp only [PointedCurveAlgebra.shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, subalgebraCoeSmulEq]
  rw [h, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hvalImpl]

private theorem existsMemSubsetAdjoin (pl : MetricDistPData) (sp : EvenLatticeCondition) {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl)
    (hk : 2 * g + 2 ≤ k) {p q : ℕ → ℂ} (hp : IsPointInProof C p) (hq : IsPointInProof C q) (hpq : p ≠ q) :
    ∃ j : Fin k, p j ≠ q j := by
  by_contra! h
  obtain ⟨⟨χ, hχ⟩, hvp, -⟩ := (pl ℂ g C hC).2 p hp
  obtain ⟨⟨χ', hχ'⟩, polynomialAeval_26, -⟩ := (pl ℂ g C hC).2 q hq
  have hHMM_5 : χ = χ' := (sp g k C hC hk).1 χ χ' fun j y hy => by rw [hχ, hχ', hy, hvp, polynomialAeval_26, h j]
  refine hpq (funext fun j => ?_)
  have mem : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hvp, ← polynomialAeval_26, ← hχ ⟨_, mem⟩, ← hχ' ⟨_, mem⟩, hHMM_5]

private theorem analyticOnNhdGt_13 {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ}
    (hf : ∀ i, MeromorphicAt (f i) 0) :
    ∃ N : ℕ, ∃ ρ > (0 : ℝ), ∀ i, AnalyticOnNhd ℂ (fun s => s ^ N * f i s) (ball 0 ρ) := by
  choose m hm using hf
  have h : ∀ i, AnalyticAt ℂ (fun s => s ^ (∑ i, m i) * f i s) 0 := fun i => by
    have hle : m i ≤ ∑ i, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := (analyticAt_id.pow (∑ i, m i - m i)).mul (hm i)
    convert this using 1
    funext s
    simp only [Pi.mul_apply, Pi.pow_apply, id, sub_zero, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 fun i => (h i).eventually_analyticAt)
  exact ⟨_, ρ, hρ, fun i s hs => hball s hs i⟩

private theorem valueNeZero_670 {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : AnalyticOnNhd ℂ f (ball 0 ρ))
    {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) ρ) (h : f s₀ ≠ 0) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0 := by
  by_contra hno
  exact h (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 ρ).isPreconnected (mem_ball_self hρ)
    ((not_eventually.1 hno).mono fun s hs => not_not.1 hs) hs₀)

private def subalgebraInProof_176 (r : ℝ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
  mul_mem' h h' := DifferentiableOn.mul h h'
  add_mem' h h' := DifferentiableOn.add h h'
  algebraMap_mem' c := differentiableOn_const c

theorem elimRec_2 : ArithmeticGeneratorsCondition_22 := by
  classical
  intro e differentiableOnGtEval sp valuationLtOne cd g n k d M r z w hg hr hk hd hM hMs hb hzw hap
  have hk₀ : 0 < k := by omega
  have hgk : 2 * g ≤ k := by omega
  have hAddIdentity_353 : 2 * g + 2 ≤ k := by omega
  obtain ⟨N, ρ₀, hOneBound_25, hN⟩ := analyticOnNhdGt_13 (f := Sum.elim z w)
    (Sum.rec (fun i => (hzw i).1) fun i => (hzw i).2)
  have hρ : 0 < min ρ₀ r := lt_min hOneBound_25 hr
  have hρr : ball (0 : ℂ) (min ρ₀ r) ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
  have hBallEqBallSubsetBall_3 : ball (0 : ℂ) (min ρ₀ r) ⊆ ball 0 ρ₀ := ball_subset_ball (min_le_left _ _)
  have valuationAlgebraMap_5 : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) ε ∧ s ≠ 0 := fun hε =>
    (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ) hε)).and self_mem_nhdsWithin
  obtain ⟨s₀, ⟨hA, hW⟩, hs₀, hAndInProof_4⟩ := (hap.and (valuationAlgebraMap_5 hρ)).exists
  have hSigInProof := hρr hs₀
  have locInl := (hMs 0 (mem_ball_self hr)).2
  have hV := (hMs s₀ hSigInProof).2
  obtain ⟨Q₁, hQ₁, h₁⟩ := valuationLtOne g n k d (M 0) 0 locInl hk hd
  obtain ⟨Q₂, hQ₂, h₂⟩ := cd g n k d M hg hAddIdentity_353 hd locInl
  obtain ⟨Q₃, hLeMaxRightIdentity_6, h₃⟩ := valuationLtOne g n k d (M s₀) 0 hV hk hd
  let L : Fin n → Fin n → MvPolynomial (Fin k) ℂ := fun i j =>
    MvPolynomial.C ((z i s₀ - z j s₀) * (valueImpl ((M s₀).val i) (shift (M s₀).toMvPolynomialPolynomialConstBallData (k + 1) 0) -
        valueImpl ((M s₀).val j) (shift (M s₀).toMvPolynomialPolynomialConstBallData (k + 1) 0)) -
      (w i s₀ - w j s₀) * ((M s₀).val i k - (M s₀).val j k)) -
    MvPolynomial.C (w i s₀ - w j s₀) * ∑ l : Fin k, MvPolynomial.C ((M s₀).val i l - (M s₀).val j l) * MvPolynomial.X l
  have hL : ∀ i j a, MvPolynomial.eval a (L i j) =
      (z i s₀ - z j s₀) * (valueImpl ((M s₀).val i) (shift (M s₀).toMvPolynomialPolynomialConstBallData (k + 1) 0) -
        valueImpl ((M s₀).val j) (shift (M s₀).toMvPolynomialPolynomialConstBallData (k + 1) 0)) -
      (w i s₀ - w j s₀) * ((M s₀).val i k - (M s₀).val j k) -
      (w i s₀ - w j s₀) * ∑ l : Fin k, ((M s₀).val i l - (M s₀).val j l) * a l := by
    intro i j a
    simp [L]
  have hnGe : ∀ i j, i ≠ j → L i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨l, hl⟩ := existsMemSubsetAdjoin e.points sp hV.1 hAddIdentity_353 (hV.2 i) (hV.2 j) fun h => hij (hA.2 h)
    have e0 := hL i j 0
    have e1 := hL i j (Pi.single l 1)
    have evalIffAeval_2 : ∑ l' : Fin k, ((M s₀).val i l' - (M s₀).val j l') * (0 : Fin k → ℂ) l' = 0 := by simp
    have aevalEqOptionEquivLeft : ∑ l' : Fin k, ((M s₀).val i l' - (M s₀).val j l') * (Pi.single l 1 : Fin k → ℂ) l' =
        (M s₀).val i l - (M s₀).val j l := by
      simp [Pi.single_apply]
    rw [h0, map_zero, evalIffAeval_2] at e0
    rw [h0, map_zero, aevalEqOptionEquivLeft] at e1
    have h : (w i s₀ - w j s₀) * ((M s₀).val i l - (M s₀).val j l) = 0 := by linear_combination e1 - e0
    rcases mul_eq_zero.1 h with h | h
    · exact hij (hW (sub_eq_zero.1 h))
    · exact hl (sub_eq_zero.1 h)
  have hQ : Q₁ * Q₂ * Q₃ * ∏ i, ∏ j ∈ Finset.univ.erase i, L i j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hQ₁ hQ₂) hLeMaxRightIdentity_6) (Finset.prod_ne_zero_iff.2 fun i _ =>
      Finset.prod_ne_zero_iff.2 fun j hj => hnGe i j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂ * Q₃ * ∏ i, ∏ j ∈ Finset.univ.erase i, L i j) ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ha
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₃⟩, hALeL⟩ := ha
  let M' : ℂ → CellData ℂ g n := fun s => if s ∈ ball (0 : ℂ) r then M s else M 0
  have hMM' : ∀ s ∈ ball (0 : ℂ) r, M' s = M s := fun s hs => by simp only [M', hs, ↓reduceIte]
  have hIsAdmissibleIdentity_2 : ∀ s, (M' s).IsAdmissibleImpl ∧ (M' s).cardLeDistBound = (M 0).cardLeDistBound := by
    intro s
    by_cases hs : s ∈ ball (0 : ℂ) r
    · rw [hMM' s hs]
      exact ⟨(hMs s hs).2, (hMs s hs).1⟩
    · have h : M' s = M 0 := by simp only [M', hs, ↓reduceIte]
      rw [h]
      exact ⟨locInl, rfl⟩
  have hMulEqDiagonal : ∀ q, (fun s => (M' s).evalIdentity_2 q) ∈ subalgebraInProof_176 r := fun q =>
    (hM q).congr fun s hs => by rw [hMM' s hs]
  obtain ⟨u, θ, τ, hu₁, hu₂, hptImpl, hu⟩ := differentiableOnGtEval g n k d ℂ (subalgebraInProof_176 r) (M 0).cardLeDistBound M' (fun _ => a) (fun _ => 0) hk₀ hgk hd
    hIsAdmissibleIdentity_2 hMulEqDiagonal (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ subalgebraInProof_176 r, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  have hElim : ∀ s ∈ ball (0 : ℂ) r, ShiftValueCondition (M s) a 0 (u s) := fun s hs => by
    have h := ((hu s).1 (u s)).2 rfl
    rwa [hMM' s hs] at h
  have hSpaceEqMemBallSelf : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hu0 : AnalyticAt ℂ u 0 :=
    ((analyticAt_pi_iff.2 fun i => han _ (hu₁ i) 0 hSpaceEqMemBallSelf).prod (analyticAt_pi_iff.2 fun i => han _ (hu₂ i) 0 hSpaceEqMemBallSelf)).prod
      (analyticAt_pi_iff.2 fun i => (han _ (hptImpl i).1 0 hSpaceEqMemBallSelf).prod (han _ (hptImpl i).2 0 hSpaceEqMemBallSelf))
  have hfam : PointedCurveAlgebra.AddSubmonoidIsOpenIsOpenAnalyticOn (fun s => (M s).toMvPolynomialPolynomialConstBallData) a (fun s => (u s).1) :=
    ⟨r, hr, fun j t => hM (Sum.inl (j, t)), fun s hs => ⟨(hMs s hs).1, (hMs s hs).2.1, fun φ f hφ hf =>
      (hElim s hs).1 φ f hφ (hf.trans (shiftIdentity_27 _ _).symm)⟩⟩
  obtain ⟨hgen, hnorm, -⟩ := h₁ a (u 0) ha₁ (hElim 0 hSpaceEqMemBallSelf)
  have hθ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), θ.1 s ≠ 0 :=
    valueNeZero_670 hr (han _ θ.2) hSigInProof ((hu s₀).2.1.2 ((h₃ a (u s₀) ha₃ (hElim s₀ hSigInProof)).2.2 hA))
  have hdetImpl : ∀ i j, i ≠ j → ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1) := by
    intro i j hij
    have hG : AnalyticOnNhd ℂ (fun s => (s ^ N * z i s - s ^ N * z j s) * (((u s).2 i).2 - ((u s).2 j).2) -
        (s ^ N * w i s - s ^ N * w j s) * (((u s).2 i).1 - ((u s).2 j).1)) (ball 0 (min ρ₀ r)) := by
      intro s hs
      have hz : ∀ i, AnalyticAt ℂ (fun s => s ^ N * z i s) s := fun i => hN (Sum.inl i) s (hBallEqBallSubsetBall_3 hs)
      have hw : ∀ i, AnalyticAt ℂ (fun s => s ^ N * w i s) s := fun i => hN (Sum.inr i) s (hBallEqBallSubsetBall_3 hs)
      have hT := fun i => han _ (hptImpl i).1 s (hρr hs)
      have hY := fun i => han _ (hptImpl i).2 s (hρr hs)
      exact (((hz i).sub (hz j)).mul ((hY i).sub (hY j))).sub (((hw i).sub (hw j)).mul ((hT i).sub (hT j)))
    have hD : (z i s₀ - z j s₀) * (((u s₀).2 i).2 - ((u s₀).2 j).2) -
        (w i s₀ - w j s₀) * (((u s₀).2 i).1 - ((u s₀).2 j).1) = MvPolynomial.eval a (L i j) := by
      rw [hL, (hElim s₀ hSigInProof).2 i, (hElim s₀ hSigInProof).2 j, valueEqSum_2 e.points hV.1 (hV.2 i),
        valueEqSum_2 e.points hV.1 (hV.2 j)]
      have hs : ∑ l : Fin k, ((M s₀).val i l - (M s₀).val j l) * a l =
          ∑ l : Fin k, a l * (M s₀).val i l - ∑ l : Fin k, a l * (M s₀).val j l := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have hG₀ : (s₀ ^ N * z i s₀ - s₀ ^ N * z j s₀) * (((u s₀).2 i).2 - ((u s₀).2 j).2) -
        (s₀ ^ N * w i s₀ - s₀ ^ N * w j s₀) * (((u s₀).2 i).1 - ((u s₀).2 j).1) ≠ 0 := by
      have hNeInProof := mul_ne_zero (pow_ne_zero N hAndInProof_4) (hD ▸ hALeL i (Finset.mem_univ _) j
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩))
      convert hNeInProof using 1
      ring
    exact (valueNeZero_670 hρ hG hs₀ hG₀).mono fun s hs h => hs (by linear_combination s ^ N * h)
  have hdet' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i j, i ≠ j →
      (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · exact (hdetImpl i j hij).mono fun _ hs _ => hs
  refine ⟨a, u, hu0, hgen, fun hc => hb (h₂ a u ha₂ hfam (hElim 0 hSpaceEqMemBallSelf) hc), hnorm, ?_⟩
  filter_upwards [valuationAlgebraMap_5 hr, hθ, hdet'] with s hs hθs hds
  exact ⟨hElim s hs.1, (hu s).2.1.1 hθs, hds⟩

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
