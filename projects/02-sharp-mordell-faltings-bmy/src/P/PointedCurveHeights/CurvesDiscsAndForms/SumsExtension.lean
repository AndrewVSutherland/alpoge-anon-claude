import P.PointedCurveHeights.CurvesDiscsAndForms.SubalgebraConditionCondition

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
open CoversAndRothBounds

private theorem oneBound_251 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} (j : A →+* A') (v : FinitePlace L) (O' : Subring L)
    (hO' : ∀ a, a ∈ O' ↔ v a ≤ 1) (φ : A' →ₐ[L] L) (B : Set A) (hB : ∀ f ∈ B, v (φ (j f)) ≤ 1) {f : A'}
    (hf : f ∈ Submodule.span O' (j '' B)) : v (φ f) ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hB b hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul ((hO' a).1 a.2) hx (by positivity) zero_le_one

theorem sumsExtension : SubalgebraConditionCondition_6 := by
  intro sumsImpl mvPolynomialNorm extension aevalEqAlgebraMap model finrankEqA splitting matrixInProof_15 formallyUnramifiedLocalization metricStrictBound g n r ε B hg hε0 hSubMemPow hB hM F _ _ hF A I S hA hI hradImpl hn hred
  subst hn
  have := finrankEqA F g A I hA hI
  obtain ⟨L, _, _, _, χ, hMem_20, hdegImpl, hinj, hvan, hσ⟩ := splitting F A I hradImpl inferInstance
  have := hMem_20
  obtain ⟨⟨A', j, hj⟩, fIdentity⟩ := extension F L A
  have hlift := (fIdentity A' j hj).2 L
  have hχ' : ∀ i, ∃ φ : A' →ₐ[L] L, ∀ f, φ (j f) = χ i f := fun i =>
    hlift (χ i : A →+* L) fun c => by simp
  choose χ' hχ' using hχ'
  have hA' : IsPointedCurve g A' := aevalEqAlgebraMap F L g A A' j hj hA
  have hinjImpl : Function.Injective χ' := fun a b hab =>
    hinj (AlgHom.ext fun f => by rw [← hχ' a f, ← hχ' b f, hab])
  obtain ⟨isAbovePlace_4, hfin, hOverBound⟩ := sumsImpl.2.2.1 F L
  set S' := (hfin (S : Set (FinitePlace F)) S.finite_toSet).toFinset with hS'
  have hFinitePlaceIdentity_22 : (S' : Set (FinitePlace L)) = aevalEqZero_3 L (S : Set (FinitePlace F)) := by simp [S']
  have hbelow : ∀ v : FinitePlace L, ∃ w : FinitePlace F, v ∈ aevalEqZero_3 L {w} := by
    intro v
    have hvImpl : v ∈ aevalEqZero_3 L (Set.univ : Set (FinitePlace F)) := isAbovePlace_4 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := hvImpl
    exact ⟨w, w, rfl, hw⟩
  have hFinitePlace_17 : ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ aevalEqZero_3 L {w} → ∀ (ι : A →ₐ[F] F⸨X⸩) (μ : F)
      (O : Subring F) (B₀ : Subalgebra O A), (∀ a, a ∈ O ↔ w a ≤ 1) → Submodule.span F (B₀ : Set A) = ⊤ →
      Module.Finite O (B₀ ⧸ I.comap B₀.val) → Algebra.FormallyUnramified O (B₀ ⧸ I.comap B₀.val) →
        ArithmeticGeneratorsCondition_5 χ B₀ v := by
    intro w v hvImpl ι μ O B₀ hO hspanImpl hfinite hunr
    refine matrixInProof_15 F L A _ I χ v O B₀ (fun a ha => ?_) hspanImpl hfinite hunr hinj hvan
    exact ((hOverBound w v hvImpl a).1).2 ((hO a).1 ha)
  have primeCondition_25 : ∀ v ∉ S', MarkedReduction g χ' v.1 := by
    intro v hvImpl
    obtain ⟨w, hw⟩ := hbelow v
    have hwS : w ∉ S := fun hwS => hvImpl (by
      rw [← Finset.mem_coe, hFinitePlaceIdentity_22]
      obtain ⟨w', hw', hww'⟩ := hw
      exact ⟨w, hwS, (Set.mem_singleton_iff.1 hw') ▸ hww'⟩)
    obtain ⟨ι, μ, O, B₀, hdisc, hO, hB₀, hspanImpl, hsmooth, hfinite, hunr⟩ := hred w hwS
    obtain ⟨ι', O', B', ⟨hModularFormIdentity, hO', hB', hspan', hHOHB⟩, hMatrixIdentity_7⟩ :=
      model F L g A A' j w v ι μ O B₀ hg hj hA hw ⟨hdisc, hO, hB₀, hspanImpl, hsmooth⟩
    have hst := hFinitePlace_17 w v hw ι μ O B₀ hO hspanImpl hfinite hunr
    refine ⟨ι', algebraMap F L μ, O', B', hModularFormIdentity, hO', hB', hspan', hHOHB, fun i => ⟨fun f hf => ?_, ?_⟩⟩
    · have hf' : f ∈ Submodule.span O' (j '' (B₀ : Set A)) := by
        rw [← SetLike.mem_coe, ← hMatrixIdentity_7]; exact hf
      exact oneBound_251 j v O' hO' (χ' i) B₀
        (fun b hb => by rw [hχ' i b]; exact (hst i).1 b hb) hf'
    · intro k hk
      obtain ⟨b, hb, hb1⟩ := (hst i).2 k hk
      refine ⟨j b, ?_, ?_⟩
      · rw [← SetLike.mem_coe, hMatrixIdentity_7]
        exact Submodule.subset_span ⟨b, hb, rfl⟩
      · change v (χ' i (j b) - χ' k (j b)) = 1
        rw [hχ' i b, hχ' k b]; exact hb1
  have htower : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have hAbsPosIdentity : 0 < finrank F L := by
    rcases Nat.eq_zero_or_pos (finrank F L) with h | h
    · have := (finrank_pos : 0 < finrank ℚ L); rw [← htower, h, mul_zero] at this; omega
    · exact h
  have hLr : finrank ℚ L ≤ r * (finrank F (A ⧸ I)).factorial := by
    rw [← htower]; exact Nat.mul_le_mul hF hdegImpl
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hSupportEqBy_4, hsum⟩ := hM L hLr A' χ' S' hA' hinjImpl primeCondition_25
  have hIsUnramifiedInEqBy : ∀ w ∉ (S : Set (FinitePlace F)), Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨ι, μ₀, O, B₀, -, hO, -, hspanImpl, -, hfinite, hunr⟩ := hred w hw
    exact formallyUnramifiedLocalization F L A _ χ B₀ w hσ fun v hvImpl => hFinitePlace_17 w v hvImpl ι μ₀ O B₀ hO hspanImpl hfinite hunr
  have himageInProof := mvPolynomialNorm F L S S.finite_toSet hIsUnramifiedInEqBy
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let finrankToAlgHom : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E := fun i => (IsScalarTower.toAlgHom F L E).comp (χ i)
  have hEtaleEqEtaleOfFormallyEtaleOf : ∀ i f, finrankToAlgHom i f = algebraMap L E (χ' i (j f)) := fun i f => by
    simp [finrankToAlgHom, hχ' i f]
  refine ⟨E, inferInstance, inferInstance, inferInstance, finrankToAlgHom, μ, ν, ?_, ?_, ?_, ?_, hSupportEqBy_4, ?_⟩
  · intro a b hab
    exact hinj (AlgHom.ext fun f => (algebraMap L E).injective (congrArg (fun φ => φ f) hab))
  · intro i f hf
    simp [finrankToAlgHom, hvan i f hf]
  · intro v
    obtain ⟨ι', hι'⟩ := hμ v
    exact metricStrictBound F L E g _ A A' j finrankToAlgHom χ' v.1 ι' (μ v) hj hEtaleEqEtaleOfFormallyEtaleOf hι'
  · intro v
    obtain ⟨ι', hι'⟩ := hν v
    exact metricStrictBound F L E g _ A A' j finrankToAlgHom χ' v.1 ι' (ν v) hj hEtaleEqEtaleOfFormallyEtaleOf hι'
  ·
    refine hsum.trans ?_
    rw [← Module.finrank_mul_finrank F L E, Nat.cast_mul, mul_comm (finrank F L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hFinitePlaceIdentity_22]
    set d := finrank F L with hd
    set m := (finrank F (A ⧸ I)).factorial
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hAbsPosIdentity
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast hdegImpl
    have differentiableOnEqExp : Real.log d ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hLogNonneg : 0 ≤ Real.log d := Real.log_nonneg hdR
    have hLogLeJ : (finrank ℚ L : ℝ) ≤ r * d := by
      rw [← htower]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (Nat.cast_nonneg _)
    have h1 : (finrank ℚ L : ℝ) * Real.log d ≤ r * d * m :=
      (mul_le_mul hLogLeJ differentiableOnEqExp hLogNonneg (by positivity)).trans (by rw [mul_assoc])
    have h2 := mul_le_mul_of_nonneg_left himageInProof (by linarith : (0 : ℝ) ≤ 1 + ε)
    have h3 : (1 + ε) * ((finrank ℚ L : ℝ) * Real.log d) ≤ 2 * (r * d * m) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h4 : B ≤ d * B := le_mul_of_one_le_left hB hdR
    nlinarith [h2, h3, h4]

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
