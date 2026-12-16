import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy.ProdCongrProdUnivGetElemTheory
open _root_.Arithmetic.MilnorWood.Order _root_.Arithmetic.MilnorWood.TranspositionSystems Complex

variable {k d : ℕ}

private theorem mEqN_11 {a : ℕ → ℝ} (ha : StrictMono a) {m n : ℕ} {x : ℝ}
    (hm : x ∈ Ioo (a m) (a (m + 1))) (hn : x ∈ Ioo (a n) (a (n + 1))) : m = n := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with h | h
  · have : a (m + 1) ≤ a n := ha.monotone (by omega)
    linarith [hm.2, hn.1]
  · have : a (n + 1) ≤ a m := ha.monotone (by omega)
    linarith [hm.1, hn.2]

private theorem prodIdentity_190 {n : ℕ} {p : ℂ[X]} (hmonImpl : p.Monic) (hdegImpl : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hdegImpl]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonImpl
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : n = _)]
  simp [List.getElem_map]

private theorem zIdentity_97 {n : ℕ} {y : Fin n → ℂ} {z : ℂ}
    (hz : (∏ i, (X - C (y i))).IsRoot z) : ∃ j, z = y j := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

theorem lawsConditionEqCol (nestedInProof : MonicNatDegreeCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ℂ → ComputableIrreducibleCondition k (d + 2)) (L : ℕ)
    (a : ℕ → ℝ) (β : ℕ → ℂ) (t : ℕ) (hu : ContinuousAt u 0) (hCutEqMin : SubalgebraEndTopIntIdemData (u 0) L a β) (h' : ℝ)
    (hh' : (β t).im < h') :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : ValuationCondition k (d + 2)) col, w.1 = u s → LawsCondition Q.R w L a col →
      Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t} := by
  have ha := hCutEqMin.1
  obtain ⟨hmonImpl, hdegImpl, -, -, valuationAlgebraMap_5⟩ := nestedInProof (d + 2) (u 0).2
  obtain ⟨y, hy⟩ := prodIdentity_190 hmonImpl hdegImpl
  have oneLeExpExp : ∀ j, (orderEqLeadingCoeff (u 0).2).IsRoot (y j) := by
    intro j
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose T hAddOrderOfEqN hyT using fun j => hCutEqMin.2.2 (y j) (Or.inr (oneLeExpExp j))
  set U : Fin (d + 2) → Set ℂ := fun j =>
    {z | z.re ∈ Ioo (a (T j)) (a (T j + 1)) ∧ z.im < (y j).im + (h' - (β t).im)} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hyU : ∀ j, y j ∈ U j := by
    intro j
    refine ⟨?_, by linarith⟩
    rw [hyT j]
    exact hCutEqMin.2.1 (T j) (hAddOrderOfEqN j)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ball (y j) δ ⊆ U j := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨hMetricIsOpenIff_7, hMetricIsOpenIff_2, hsub⟩ := Metric.isOpen_iff.mp (hUo j) (y j) (hyU j)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hMetricIsOpenIff_2)] with δ hδ
    exact (ball_subset_ball (le_of_lt hδ)).trans hsub
  obtain ⟨δ, hGamIdentity_2, hValuationEqZeroLtIff⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hsnd : Tendsto (fun s => (u s).2) (𝓝 0) (𝓝 (u 0).2) := (continuous_snd.tendsto _).comp hu
  filter_upwards [hsnd.eventually (valuationAlgebraMap_5 y hy δ hValuationEqZeroLtIff)] with s hs
  obtain ⟨y', hy', hyy'⟩ := hs
  intro w col hw hcol
  ext i
  simp only [LamCountableCondition.at, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  have hHyy := (hcol.2 i).2
  constructor
  · rintro ⟨hreImpl, -⟩
    exact mEqN_11 ha hHyy hreImpl
  · intro hci
    rw [hci] at hHyy
    refine ⟨hHyy, ?_⟩
    have hz : (∏ j, (X - C (y' j))).IsRoot (Q.R.y w.aevalIdentity_17 i) := by
      rw [← hy']
      have hp := Q.R.prod w.aevalIdentity_17
      have h1 : (w.aevalIdentity_17).1 = (u s).2 := by simp [ValuationCondition.aevalIdentity_17, hw]
      rw [h1] at hp
      rw [hp, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨j, hj⟩ := zIdentity_97 hz
    have hjU : Q.R.y w.aevalIdentity_17 i ∈ U j := by
      refine hGamIdentity_2 j ?_
      rw [hj, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (y' - y) j) hyy'
    have hTj : T j = t := mEqN_11 ha hjU.1 hHyy
    have hyjImpl : y j = β t := by rw [hyT j, hTj]
    have := hjU.2
    rw [hyjImpl] at this
    linarith

end Arithmetic.MilnorWood.RootMonodromy.ProdCongrProdUnivGetElemTheory
