import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.AddSubmonoidNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K.FderivProdMkDivImTheory

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem smoothBij {C : HasDerivAtCondition X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : SmoothSmoothBijContDiffOnData C α ξ) (hα : α ≤ α') :
    SmoothSmoothBijContDiffOnData C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.mvPolynomialIffAeval
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem iooNeHasDerivAt (h1 : submoduleMatrix_9) (h2aImpl : NormedAddCommGroupNormedSpace_5) (h2b : NormedAddCommGroupNormedSpace_19) (h2InProof_4 : NormedAddCommGroupNormedSpace_17) (lamInProof_86 : NormedAddCommGroupNormedSpace_3) (h5 : NormedAddCommGroupNormedSpace_6) (C : HasDerivAtCondition X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (fderivInProof_22 : NormedAddCommGroupNormedSpace_4 C b) (hN : SmoothSmoothBijContDiffOnData C α ξ) (hFI : DiffContDiffOnDifferentiableOnData C α ξ K c) (hF : AddSubmonoidNormedAddCommGroup C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (CutOutInWeightContainsSpecial : Set X) (hKc : IsCompact CutOutInWeightContainsSpecial) (hKU : CutOutInWeightContainsSpecial ⊆ C.U)
    (hAdjoinMembership_2 : ∀ x ∈ C.U, F' x = 0 → x ∈ CutOutInWeightContainsSpecial)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' realInProof_77 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (realInProof_77 t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(realInProof_77 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, hFinrankEqRpowInvNatCastPow, hμ, hA, hg, hvar⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, eNNRealOfReal_9⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => addGtFderiv h1 hN hF e)).2 hdim
  obtain ⟨N, hXIdentity_2⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have hAddSubgroupIdentity : 2 * α ≤ N := by rw [hXIdentity_2]; nlinarith
  have hPowEqLeTrans_17 : AddSubmonoidNormedAddCommGroup C (6 * N) t := monoInProof_2 ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [hXIdentity_2]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have hT0Impl : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (eNNRealOfReal_9 x).1
  have zeroRe : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (eNNRealOfReal_9 x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have hMulNonneg_2 : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    zeroRe x hx (hinj x (hE x hx).1 _ (hT0Impl x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, algebraMapRatFunc_6⟩ := addSubmonoidNeZero h1 hN T E fun x hx => ⟨(hE x hx).1, zeroRe x hx⟩
  obtain ⟨l, -, -, hl⟩ := equivLeCard E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact hMulNonneg_2 x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have haE : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have hAsIdealIffValuation : AddSubmonoidNormedAddCommGroup C (7 * N) a := by
    have e1 : AddSubmonoidNormedAddCommGroup C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA hPowEqLeTrans_17
    exact monoInProof_2 ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set AddSubgroupCondition : X → ℝ := fun x => fderiv ℝ u x (T x) with hValuationEqOne
  set AdjoinRangeCondition : X → ℂ := fun x => fderiv ℝ a x (T x) with hDa
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with hCastSuccIdentity
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have hAddSubmonoidEqMono_2 : addSubmonoidInProof C (8 * N) AddSubgroupCondition := .mono (by omega) ((hR _ _).1 (addGtFderiv_2 h1 hN (hasDerivAtInProof h1 hu) hPowEqLeTrans_17))
  have hAddSubmonoidIdentity : ∀ i, addSubmonoidInProof C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (addGtFderiv_2 h1 hN (hasDerivAtInProof h1 (hg i).1) hPowEqLeTrans_17))
  have hMulEqMono_3 : AddSubmonoidNormedAddCommGroup C (14 * N) AdjoinRangeCondition := monoInProof_2 (addGtFderiv_2 h1 hN hAsIdealIffValuation hPowEqLeTrans_17) (by omega)
  obtain ⟨ha1Impl, ha2Impl⟩ := (hC _ _).1 hAsIdealIffValuation
  obtain ⟨hd1Impl, hd2Impl⟩ := (hC _ _).1 hMulEqMono_3
  obtain ⟨IntermediateFieldUnfoldInlCondition, hBuImpl⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (hasDerivAtInProof h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (AdjoinRangeCondition x).im + (-1) * ((a x).im * (AdjoinRangeCondition x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * AddSubgroupCondition x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, hValueNonneg_21, hOneBound_22, hη⟩ := equivLeCard (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -AddSubgroupCondition y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (haE x hy1)) (algebraMapRatFunc_6 x hy1))
      · exact neg_ne_zero.2 (algebraMapRatFunc_6 x hy1))
    (1 / (2 * (|IntermediateFieldUnfoldInlCondition| + 1) * (k + 1))) (by positivity)
  have hasDerivAtInProof_18 : 2 * η * |IntermediateFieldUnfoldInlCondition| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hOneBound_22
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => AddSubgroupCondition x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * AddSubgroupCondition x) with hP
  have logHeightInProof_11 : addSubmonoidInProof C (M ^ 7) P := by
    have p1 : addSubmonoidInProof C (22 * N) ψ := .mono (by omega) (addSubmonoidGtAdd (.mul ha1Impl hd2Impl) (.mul ha2Impl hd1Impl) (-1))
    have p2 : addSubmonoidInProof C (22 * N) χ := .mono (by omega) (.mul (.add (.mul ha1Impl ha1Impl) (.mul ha2Impl ha2Impl)) hAddSubmonoidEqMono_2)
    refine .mono ?_ (.mul (.mul (.mul hAddSubmonoidEqMono_2 ha1Impl) (addSubmonoidGtAdd p1 p2 (-η)))
      (addSubmonoidGtProd fun i => addSubmonoidGtAdd (hAddSubmonoidIdentity i) hAddSubmonoidEqMono_2 (-η)))
    have hmarkedImpl : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [hXIdentity_2]; ring
  have hpreimageSub : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (algebraMapRatFunc_6 x hx) (haE x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have hPowEqPowLtPowLeft_2 : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have hPowEqPowSucc_4 : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have hPowEqPowSucc_5 : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : SmoothSmoothBijContDiffOnData (C.detLog P) (M ^ 8) ξ :=
    smoothBij ((h2InProof_4 X X C α ξ hα2 hN).1 _ P logHeightInProof_11).1 (by omega)
  have hDetLogIdentity_2 : NormedAddCommGroupNormedSpace_2 (C.detLog P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (h2aImpl X X (C.detLog P) (C.detLog P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P logHeightInProof_11 fderivInProof_22) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(differentiableAtInProof h1 hS hF hx).fderiv_prodMk (differentiableAtInProof h1 hS (hasDerivAtInProof h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → AddSubgroupCondition x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * AddSubgroupCondition x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have hLoc : IsOpenContDiffOnCondition_2 (C.detLog P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (continuousLinearMapInlGt hF
      (monoInProof_2 (hasDerivAtInProof h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have ht0Impl : t x ≠ 0 := fun h => hD (by simp [hValuationEqOne, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((eNNRealOfReal_9 x).2.2 ht0Impl)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / AddSubgroupCondition x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, hT0Impl, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / AddSubgroupCondition x * AddSubgroupCondition x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.detLog P) (M ^ 8) _ ξ F' u E hN2 hDetLogIdentity_2
    (fun l => addSubmonoidDetLog P (.mono (by omega) (hF l))) hLoc fun x hx =>
      ⟨⟨(hE x hx).1, hpreimageSub x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have hptImpl : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(hptImpl s hs).1, (hptImpl s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (AddSubgroupCondition (σ j s))⁻¹ • T (σ j s) with hζ
  have hderImpl : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, hz1Impl, hz2⟩ := (lamInProof_86 X _ _ _ hLoc).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := hptImpl s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (hLoc.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, hT0Impl, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ hz1Impl
  obtain ⟨realInProof_77, Φ, Φ', hHsumIdentity⟩ := iooNeHasDerivAt_2 (a0 j) (a1 j) K |IntermediateFieldUnfoldInlCondition| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => AddSubgroupCondition (σ j s)) (fun s => fderiv ℝ AddSubgroupCondition (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) hValueNonneg_21.le (inv_ne_zero hw0) hasDerivAtInProof_18 fun s hs => by
      obtain ⟨e1, e2, e3Impl, e4⟩ := hptImpl s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := hPx _ e2
      refine ⟨(hFinrankEqRpowInvNatCastPow.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (hderImpl s hs),
        (differentiableAtInProof h1 hS hAsIdealIffValuation e1).hasFDerivAt.comp_hasDerivAt s (hderImpl s hs),
        (differentiableAtInProof h1 hS (hasDerivAtInProof h1 hAddSubmonoidEqMono_2) e1).hasFDerivAt.comp_hasDerivAt s (hderImpl s hs),
        (hμ _ e1).1, p2, p1, hvar _ e1 _, ?_, ?_, fun i => ⟨(differentiableAtInProof h1 hS (hasDerivAtInProof h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (hderImpl s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply p3Impl
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (AddSubgroupCondition (σ j s))⁻¹ • AdjoinRangeCondition (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := hBuImpl _ (hAdjoinMembership_2 _ e1 e3Impl)
        rw [e4, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply primrecGtPair i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (AddSubgroupCondition (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (AddSubgroupCondition (σ j s) : ℂ), realInProof_77, Φ, Φ', fun s hs => ?_⟩
  obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := hHsumIdentity s hs
  obtain ⟨e1, e2, -, -⟩ := hptImpl s (Ioo_subset_Icc_self hs)
  refine ⟨?_, q1Impl, q2Impl, q3Impl, q4Impl, q5.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (hderImpl s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (AddSubgroupCondition (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end ModularRelationBounds.K.FderivProdMkDivImTheory
