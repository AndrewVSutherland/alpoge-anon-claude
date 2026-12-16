import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.IooNeHasDerivAt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K.FderivProdMkDivImTheory

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem cardLePow_13 (h1 : submoduleMatrix_9) (h2aImpl : NormedAddCommGroupNormedSpace_5) (h2b : NormedAddCommGroupNormedSpace_19) (h2InProof_4 : NormedAddCommGroupNormedSpace_17) (lamInProof_86 : NormedAddCommGroupNormedSpace_3) (lamInProof_87 : NormedAddCommGroupNormedSpace_10) (h5 : NormedAddCommGroupNormedSpace_6)
    (h6Impl : IooHasDerivAtCondition) (C : HasDerivAtCondition X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (fderivInProof_22 : NormedAddCommGroupNormedSpace_4 C b) (hN : SmoothSmoothBijContDiffOnData C α ξ) (hFI : DiffContDiffOnDifferentiableOnData C α ξ K c) (hF : AddSubmonoidNormedAddCommGroup C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : IsOpenContDiffOnCondition_2 C.U (fun x => (F x, c x)))
    (hZImpl : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, kInProof, continuousInProof_99⟩ := hN.mvPolynomialIffAeval
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have argumentInProof_18 : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => kInProof y (hZImpl y hy).1) hx
  set CutOutInWeightContainsSpecial : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : CutOutInWeightContainsSpecial ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, hsecImpl⟩ := (lamInProof_86 X _ _ _ hH).2.2 CutOutInWeightContainsSpecial (continuousInProof_99 _) hKU
  obtain ⟨B, hB⟩ := (continuousInProof_99 (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(differentiableAtInProof h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have hPolynomialGtAlgebraMap : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, hR2Impl, hex⟩ := lamInProof_87 X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (hasDerivAtInProof h1 hρ)) continuousInProof_99 fun i => ⟨(hZImpl _ i.1.2).1, argumentInProof_18 _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 hRStrictBound ζ hζ1 hMatrixEqBy_2 using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(hZImpl _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have hELeK : ∀ i, e i ∈ CutOutInWeightContainsSpecial := fun i => ⟨(heU i).1, by rw [hRStrictBound i]; exact hR2Impl.le⟩
    have hPowEqLeMulOfOneLeRight_2 : AddSubmonoidNormedAddCommGroup C α (fun x => ρ x - R) :=
      hasDerivAtInProof h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have hFiniteDimensionalIdentity_4 : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(differentiableAtInProof h1 hS hF hx).fderiv_prodMk (differentiableAtInProof h1 hS hPowEqLeMulOfOneLeRight_2 hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, lmulCharpoly_4⟩ := iooNeHasDerivAt h1 h2aImpl h2b h2InProof_4 lamInProof_86 h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb fderivInProof_22 hN hFI (continuousLinearMapInlGt hF hPowEqLeMulOfOneLeRight_2)
      (by rw [finrank_prod, finrank_self]; omega) CutOutInWeightContainsSpecial (continuousInProof_99 _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z hz1Impl hz2 => (hH.2.2 x hx).1 (by
        rw [hFiniteDimensionalIdentity_4 x hx] at hz1Impl
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst hz1Impl]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, hRStrictBound i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have k1Impl : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have k2Impl : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := hMatrixEqBy_2 i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [hFiniteDimensionalIdentity_4 _ (heU i).1, map_add, map_add, map_smul, map_smul, k1Impl, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose jjImpl tt httImpl hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' q1Impl q2Impl q3Impl q4Impl q5
      have := totalDegreeEqAeval_2 lamInProof_86 hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' q1Impl q2Impl q3Impl q4Impl q5
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => jjImpl (p, g) = j).image fun p => tt (p, g) with hE
    have rEPred_3 : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, httImpl _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => jjImpl (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have e3Impl : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', q1Impl, q2Impl, q3Impl⟩ := hsecImpl _ (hELeK (p, g))
        exact hsep p p' g s' q1Impl q2Impl q3Impl (by rw [e3Impl]; exact mem_ball_self hε) (by rw [e3Impl]; exact q2Impl.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have honeImpl : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', realInProof_77, Φ, Φ', hk⟩ := lmulCharpoly_4 j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine h6Impl (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' realInProof_77 Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨k1Impl, k2Impl, k3, k4, k5, k6⟩ := hk t ht
        obtain ⟨u1, primrecGtUnpair⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨k1Impl, k2Impl, k3, k4, k5, k6, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd primrecGtUnpair
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, primrecGtUnpair⟩ := rEPred_3 j g t ht
        refine ⟨u1, ?_⟩
        have wittVector : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [primrecGtUnpair, wittVector, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := rEPred_3 j g t ht
        obtain ⟨p', finsuppStrictBound, w1Impl, w2Impl⟩ := rEPred_3 j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le w1Impl.2.le
        obtain ⟨s', q1Impl, q2Impl, q3Impl⟩ := hsecImpl _ (hELeK (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (lamInProof_86 X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (q1Impl.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (q3Impl _ (hball x hx)).1, (q3Impl _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact q2Impl.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' q1Impl q2Impl q3Impl (by rw [← w2Impl]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← w2Impl]; exact this)
        rw [← v0, ← finsuppStrictBound, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => honeImpl j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end ModularRelationBounds.K.FderivProdMkDivImTheory

namespace ModularRelationBounds.K

open Module FderivProdMkDivImTheory

theorem eqEmptyOrNonemptySmooth (h1 : submoduleMatrix_9) (h2aImpl : NormedAddCommGroupNormedSpace_5) (h2b : NormedAddCommGroupNormedSpace_19) (h2InProof_4 : NormedAddCommGroupNormedSpace_17) (lamInProof_86 : NormedAddCommGroupNormedSpace_3) (lamInProof_87 : NormedAddCommGroupNormedSpace_10) (h5 : NormedAddCommGroupNormedSpace_6)
    (h6Impl : IooHasDerivAtCondition) : NormedAddCommGroupNormedSpace_11 := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb fderivInProof_22 hN hFI hF hZImpl
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (hZImpl x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, hJImpl, hJb⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => continuousLinearMapInlGt (addGtFderiv h1 hN hF e) (monoInProof_2 (hA e) (by omega)))).1 hdim
  have hJ2 : addSubmonoidInProof C (2 * M ^ 2) J := .mono (by nlinarith) hJImpl
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(differentiableAtInProof h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [hJb x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, hFderivProdMk⟩ := (h2InProof_4 X X C M ξ (by omega) hN).1 _ J hJ2
  have hmarkedImpl : 100 ≤ M ^ 2 := by nlinarith
  have hMulEqOne_2 : 10 * M ≤ M ^ 2 := by nlinarith
  have hmainImpl := cardLePow_13 h1 h2aImpl h2b h2InProof_4 lamInProof_86 lamInProof_87 h5 h6Impl (C.detLog J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 fderivInProof_22) hN1 (hFderivProdMk K c hFI)
    (fun l => addSubmonoidDetLog J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(hZImpl x hx).1, (hiff x (hZImpl x hx).1).2 (hZImpl x hx).2.2⟩, (hZImpl x hx).2.1⟩
  have hnatImpl : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast hmainImpl
  have h9Impl : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h10Impl : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine hnatImpl.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have e4 : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have q1Impl : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have q2Impl : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [e4]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have q3Impl : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end ModularRelationBounds.K
