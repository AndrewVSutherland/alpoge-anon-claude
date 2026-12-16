module
public import P.SerreUniformityBounds.MultiplicityEstimates.SubmoduleEqDep

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence.CorollariesCondition_48
open MvPowerSeries IsLocalRing Finsupp XPowEqNatLeOrderTheory

theorem latticeCountable (Λ : PeriodPair) : (Λ.lattice : Set ℂ).Countable :=
  (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * Λ.ω₁ + p.2 * Λ.ω₂).mono fun y hy => by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hy
    exact ⟨(m, n), rfl⟩

theorem existsSubmoduleSnoc (Λ : PeriodPair) (s : Finset ℂ) : ∃ b, ∀ q ∈ s, b - q ∉ Λ.lattice := by
  by_contra h
  push Not at h
  have hc : (⋃ q ∈ (s : Set ℂ), (fun l => q + l) '' (Λ.lattice : Set ℂ)).Countable :=
    s.finite_toSet.countable.biUnion fun q _ => (latticeCountable Λ).image _
  refine not_countable_complex (hc.mono fun b _ => ?_)
  obtain ⟨q, hq, hb⟩ := h b
  exact Set.mem_biUnion (Finset.mem_coe.2 hq) ⟨b - q, hb, add_sub_cancel q b⟩

theorem subNotMemLattice {Λ : PeriodPair} {a b : ℂ} (h : a - b ∉ Λ.lattice) : b - a ∉ Λ.lattice :=
  fun h' => h (by simpa using Λ.lattice.neg_mem h')

theorem mvPolynomialEqSum_9 (Λ : PeriodPair) (c : ℂ) (D : Finset ℂ) : ∃ b b' : ℂ, ∀ q ∈ D,
    q - b ∉ Λ.lattice ∧ q - b' ∉ Λ.lattice ∧ q - -(c + b + b') ∉ Λ.lattice := by
  classical
  obtain ⟨b, hb⟩ := existsSubmoduleSnoc Λ D
  obtain ⟨b', hb'⟩ := existsSubmoduleSnoc Λ (D ∪ D.image fun q => -(q + c + b))
  refine ⟨b, b', fun q hq => ⟨subNotMemLattice (hb q hq), subNotMemLattice (hb' q (Finset.mem_union_left _ hq)), ?_⟩⟩
  have := hb' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
  rwa [show b' - -(q + c + b) = q - -(c + b + b') by ring] at this

def corollariesInProof_395 (θ : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) : ℂ := ∏ j, θ (t - a j)

variable {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem latticeIff_12 (hθ : AddSubmonoidModelCondition Λ η θ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) :
    corollariesInProof_395 θ a t ≠ 0 ↔ ∀ j, t - a j ∉ Λ.lattice := by
  simp [corollariesInProof_395, Finset.prod_ne_zero_iff, hθ.zero_iff]

theorem differentiableInProof_25 (hθ : AddSubmonoidModelCondition Λ η θ) {n : ℕ} (a : Fin n → ℂ) : Differentiable ℂ (corollariesInProof_395 θ a) := by
  have : corollariesInProof_395 θ a = ∏ j, fun t => θ (t - a j) := by ext; simp [corollariesInProof_395, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun j _ => hθ.differentiable.comp (differentiable_id.sub_const _)

theorem differentiablePeriod (hθ : AddSubmonoidModelCondition Λ η θ) {n N : ℕ} (hn : n = 2 * N) (a : Fin n → ℂ) (ha : ∑ j, a j = 0) :
    WittVectorMvPolynomialCondition Λ η N (corollariesInProof_395 θ a) := by
  refine ⟨differentiableInProof_25 hθ a, fun ω hω z => ?_⟩
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e : ∀ j, θ (z + ω - a j) = (s : ℤ) * Complex.exp (η ω * (z - a j + ω / 2)) * θ (z - a j) := fun j => by
    rw [show z + ω - a j = z - a j + ω by ring, hs]
  have hs2Impl : ((s : ℤ) : ℂ) ^ n = 1 := by
    rw [hn, pow_mul, ← Int.cast_pow, sq, ← Units.val_mul, Int.units_mul_self]; simp
  have hsum : ∑ j, η ω * (z - a j + ω / 2) = N * η ω * (2 * z + ω) := by
    rw [Finset.sum_congr rfl fun j _ => (by ring : η ω * (z - a j + ω / 2) = η ω * (z + ω / 2) - η ω * a j),
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ha, Finset.card_univ, Fintype.card_fin, hn]
    ring
  simp only [corollariesInProof_395, e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, hs2Impl, one_mul, hsum]

theorem oneGt_6 : WittVectorMvPolynomialCondition Λ η 0 fun _ => 1 := ⟨differentiable_const _, fun _ _ _ => by simp⟩

theorem algebraMapIff_8 {N : ℕ} {u v : ℂ → ℂ} (hu : WittVectorMvPolynomialCondition Λ η N u) (hvImpl : WittVectorMvPolynomialCondition Λ η N v) (i : Fin 2) :
    (fun z : Fin 2 → ℂ => u (z i) * v (z i.rev)) ∈ specialisesLeLogHeight Λ η N := by
  fin_cases i
  · exact Submodule.subset_span ⟨u, v, hu, hvImpl, rfl⟩
  · exact Submodule.subset_span ⟨v, u, hvImpl, hu, funext fun z => mul_comm _ _⟩

theorem analyticAtAnalyticAtMem {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i : Fin 2) : (fun z : Fin 2 → ℂ => u (z i)) ∈ polynomialEqEval_2 :=
  fun z _ => AnalyticAt.comp (g := u) (f := fun z : Fin 2 → ℂ => z i) (hu.analyticAt (z i))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z)

theorem partialDerivFunEqDeriv {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i j : Fin 2) (z : Fin 2 → ℂ) :
    partialDerivFun j (fun z => u (z i)) z = if i = j then deriv u (z i) else 0 := by
  have h : HasFDerivAt (fun z : Fin 2 → ℂ => u (z i)) (deriv u (z i) • ContinuousLinearMap.proj i) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := u) (f := fun z : Fin 2 → ℂ => z i) z (hu (z i)).hasDerivAt
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i z)
  rw [partialDerivFun, h.fderiv]
  simp [Pi.single_apply]

theorem constantCoeffIdentity_7 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : constantCoeff (supportMemIdeal x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change supportMemIdeal x f 0 = f x
  simp [supportMemIdeal]

theorem coeffEqPartialDerivFun (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) (j : Fin 2) :
    coeff (single j 1) (supportMemIdeal x f) = partialDerivFun j f x := by
  change supportMemIdeal x f (single j 1) = _
  fin_cases j <;> simp [supportMemIdeal]

theorem chartMatrixLe (symInProof : SubringInjectiveCondition) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ polynomialEqEval_2) (hg : g ∈ polynomialEqEval_2) :
    supportMemIdeal x (f * g) = supportMemIdeal x f * supportMemIdeal x g := by
  obtain ⟨ι, -, h⟩ := (symInProof x).1
  simpa [h] using map_mul ι ⟨f, hf⟩ ⟨g, hg⟩

theorem symEqElim (symInProof : SubringInjectiveCondition) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ polynomialEqEval_2) (hg : g ∈ polynomialEqEval_2) :
    supportMemIdeal x (f + g) = supportMemIdeal x f + supportMemIdeal x g := by
  obtain ⟨ι, -, h⟩ := (symInProof x).1
  simpa [h] using map_add ι ⟨f, hf⟩ ⟨g, hg⟩

theorem symMapSmulEq (symInProof : SubringInjectiveCondition) (x : Fin 2 → ℂ) (c : ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ polynomialEqEval_2) :
    supportMemIdeal x (c • f) = c • supportMemIdeal x f := by
  obtain ⟨ι, -, h⟩ := (symInProof x).1
  simpa [h] using map_smul ι c ⟨f, hf⟩

theorem qEqZero_5 (symInProof : SubringInjectiveCondition) (x : Fin 2 → ℂ) : supportMemIdeal x 0 = 0 := by
  obtain ⟨ι, -, h⟩ := (symInProof x).1
  simpa [h] using map_zero ι

theorem powIdentity_1105 (symInProof : SubringInjectiveCondition) (x : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ polynomialEqEval_2) (n : ℕ) :
    supportMemIdeal x (f ^ n) = supportMemIdeal x f ^ n := by
  obtain ⟨ι, -, h⟩ := (symInProof x).1
  simpa [h] using map_pow ι ⟨f, hf⟩ n

theorem subMemMaximalIdeal_2 (ol : SubringOrderCondition) {F : subringInProof_51 ℂ} {i : Fin 2} {d : ℂ} (h₀ : constantCoeff F = 0)
    (h₁ : ∀ j, coeff (single j 1) F = if i = j then d else 0) : F - d • X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2 := by
  classical
  rw [maximalIdealIffOrder ol]
  refine nat_le_order fun μ hμ => ?_
  rw [finrankEqMul] at hμ
  simp only [map_sub, map_smul, coeff_X, smul_eq_mul]
  obtain h | h | h : (μ 0 = 0 ∧ μ 1 = 0) ∨ (μ 0 = 1 ∧ μ 1 = 0) ∨ (μ 0 = 0 ∧ μ 1 = 1) := by omega
  · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨h.1, h.2⟩)
    simp [coeff_zero_eq_constantCoeff_apply, h₀, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · obtain rfl : μ = single 0 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]
  · obtain rfl : μ = single 1 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]

theorem constantCoeffMemMaximalIdeal {F U : subringInProof_51 ℂ} {i : Fin 2} {d : ℂ} (h : F - d • X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2) : F * U - (d * constantCoeff U) • X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2 := by
  have hU : U - C (constantCoeff U) ∈ maximalIdeal (subringInProof_51 ℂ) := isLocalRingIff_2.2 (by simp)
  have hX : d • (X i : subringInProof_51 ℂ) ∈ maximalIdeal (subringInProof_51 ℂ) :=
    Submodule.smul_of_tower_mem _ _ (isLocalRingIff_2.2 (constantCoeff_X i))
  rw [show F * U - (d * constantCoeff U) • X i = (F - d • X i) * U + d • X i * (U - C (constantCoeff U)) by
    simp only [smul_eq_C_mul, map_mul]; ring]
  refine add_mem (Ideal.mul_mem_right _ _ h) ?_
  rw [sq]
  exact Ideal.mul_mem_mul hX hU

theorem derivNeZero_6 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) {n : ℕ}
    (a : Fin (n + 1) → ℂ) (h : ∀ j : Fin n, a 0 - a j.succ ∉ Λ.lattice) : deriv (corollariesInProof_395 θ a) (a 0) ≠ 0 := by
  have e : corollariesInProof_395 θ a = (fun t => θ (t - a 0)) * corollariesInProof_395 θ (Fin.tail a) := by
    ext t; simp [corollariesInProof_395, Fin.prod_univ_succ, Fin.tail]
  have h₁ : HasDerivAt (fun t => θ (t - a 0)) (deriv θ (a 0 - a 0)) (a 0) :=
    ((hθ.differentiable _).hasDerivAt).comp_sub_const _ _
  have h₂ := h₁.mul (differentiableInProof_25 hθ (Fin.tail a) (a 0)).hasDerivAt
  rw [e, h₂.deriv, sub_self, (hθ.zero_iff 0).2 (zero_mem _), zero_mul, add_zero]
  exact mul_ne_zero (hθ.simple 0 (zero_mem _)) ((latticeIff_12 hθ _ _).2 h)


def submoduleSubring_5 {Γ : Type} (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (x : Γ → Fin 2 → ℂ) (W : Γ → subringInProof_51 ℂ) (symInProof : SubringInjectiveCondition)
    (he : ∀ n, ∀ h ∈ specialisesLeLogHeight Λ η n, h ∈ polynomialEqEval_2) (n : ℕ) : Submodule ℂ (Γ → subringInProof_51 ℂ) where
  carrier := {v | ∃ h ∈ specialisesLeLogHeight Λ η n, v = fun γ => supportMemIdeal (x γ) h * W γ ^ n}
  add_mem' := by
    rintro _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ + h₂, add_mem m₁ m₂, funext fun γ => by
      simp only [Pi.add_apply]; rw [symEqElim symInProof _ (he n _ m₁) (he n _ m₂)]; ring⟩
  zero_mem' := ⟨0, zero_mem _, funext fun γ => by simp [qEqZero_5 symInProof]⟩
  smul_mem' := by
    rintro c _ ⟨h, m, rfl⟩
    exact ⟨c • h, Submodule.smul_mem _ c m, funext fun γ => by
      simp only [Pi.smul_apply]; rw [symMapSmulEq symInProof _ c (he n _ m), smul_mul_assoc]⟩

end CorollariesCondition_48

open CorollariesCondition_48 XPowEqNatLeOrderTheory MvPowerSeries IsLocalRing Finsupp in
theorem symSubmodule : CorollariesCondition_48 := by
  intro ol symInProof sl Λ η θ hθ Γ _ x hx
  classical
  have he : ∀ n, ∀ h ∈ specialisesLeLogHeight Λ η n, h ∈ polynomialEqEval_2 := fun n h hh => ((sl Λ η θ hθ n).1 h hh).1
  have hmul : ∀ a b, ∀ f ∈ specialisesLeLogHeight Λ η a, ∀ g ∈ specialisesLeLogHeight Λ η b, f * g ∈ specialisesLeLogHeight Λ η (a + b) :=
    fun a b f hf g hg => (sl Λ η θ hθ a).2.1 b (Submodule.mul_mem_mul hf hg)
  obtain ⟨b₀, hb₀⟩ := existsSubmoduleSnoc Λ (Finset.univ.image (fun p : Γ × Fin 2 => x p.1 p.2) ∪
    Finset.univ.image fun p : Γ × Fin 2 => -x p.1 p.2)
  have hpos : ∀ γ i, x γ i - b₀ ∉ Λ.lattice := fun γ i => subNotMemLattice
    (hb₀ _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩)))
  have hneg : ∀ γ i, x γ i - -b₀ ∉ Λ.lattice := fun γ i => by
    have := hb₀ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩))
    rwa [show b₀ - -x γ i = x γ i - -b₀ by ring] at this
  set φ := corollariesInProof_395 θ ![b₀, -b₀]
  set χ := corollariesInProof_395 θ ![b₀, -b₀, b₀, -b₀]
  have hφ : WittVectorMvPolynomialCondition Λ η 1 φ := differentiablePeriod hθ rfl _ (by simp)
  have hχ : WittVectorMvPolynomialCondition Λ η 2 χ := differentiablePeriod hθ rfl _ (by simp [Fin.sum_univ_four])
  have hConstantCoeffEqZero : ∀ γ i, φ (x γ i) ≠ 0 := fun γ i => (latticeIff_12 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
  have hValueEqZero_20 : ∀ γ i, χ (x γ i) ≠ 0 := fun γ i => (latticeIff_12 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
    · exact hpos γ i
    · exact hneg γ i
  set w : (Fin 2 → ℂ) → ℂ := fun z => φ (z 0) * φ (z 1)
  have hw : w ∈ specialisesLeLogHeight Λ η 1 := Submodule.subset_span ⟨φ, φ, hφ, hφ, rfl⟩
  have hw0 : ∀ γ, w (x γ) ≠ 0 := fun γ => mul_ne_zero (hConstantCoeffEqZero γ 0) (hConstantCoeffEqZero γ 1)
  have hPowEqPowNonneg_9 : ∀ n, w ^ n ∈ specialisesLeLogHeight Λ η n := fun n => by
    induction n with
    | zero => exact pow_zero w ▸ Submodule.subset_span ⟨_, _, oneGt_6, oneGt_6, (mul_one 1).symm⟩
    | succ n ih => rw [pow_succ]; exact hmul n 1 _ ih _ hw
  set W : Γ → subringInProof_51 ℂ := fun γ => (supportMemIdeal (x γ) w)⁻¹
  have hW : ∀ γ, supportMemIdeal (x γ) w * W γ = 1 := fun γ =>
    MvPowerSeries.mul_inv_cancel _ (by rw [constantCoeffIdentity_7]; exact hw0 γ)
  have hPolynomialGtAlgebraMap : ∀ γ, constantCoeff (W γ) ≠ 0 := fun γ h0 => by
    have := congrArg constantCoeff (hW γ)
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  refine ⟨fun N => ⟨w ^ N, hPowEqPowNonneg_9 N, fun γ => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hw0 γ)⟩, fun M => ?_⟩
  set V := submoduleSubring_5 Λ η x W symInProof he
  have one : ∀ n, (1 : Γ → subringInProof_51 ℂ) ∈ V n := fun n => ⟨w ^ n, hPowEqPowNonneg_9 n, funext fun γ => by
    rw [Pi.one_apply, powIdentity_1105 symInProof _ (he 1 w hw), ← mul_pow, hW, one_pow]⟩
  have mul : ∀ {a b : ℕ} {u v : Γ → subringInProof_51 ℂ}, u ∈ V a → v ∈ V b → u * v ∈ V (a + b) := by
    rintro a b _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ * h₂, hmul a b _ m₁ _ m₂, funext fun γ => by
      simp only [Pi.mul_apply]; rw [chartMatrixLe symInProof _ (he a _ m₁) (he b _ m₂), pow_add]; ring⟩
  have hψ : ∀ c (D : Finset ℂ), ∃ ψ : ℂ → ℂ, WittVectorMvPolynomialCondition Λ η 2 ψ ∧ ψ c = 0 ∧ deriv ψ c ≠ 0 ∧
      ∀ d ∈ D, d - c ∉ Λ.lattice → ψ d ≠ 0 := fun c D => by
    obtain ⟨b, b', hbbImpl⟩ := mvPolynomialEqSum_9 Λ c (insert c D)
    refine ⟨corollariesInProof_395 θ ![c, b, b', -(c + b + b')], differentiablePeriod hθ rfl _ (by simp [Fin.sum_univ_four]),
      ?_, ?_, fun d hd hdc => (latticeIff_12 hθ _ _).2 fun j => ?_⟩
    · by_contra hNeInProof
      exact (latticeIff_12 hθ _ _).1 hNeInProof 0 (by simp)
    · have hc := hbbImpl c (Finset.mem_insert_self c D)
      simpa using derivNeZero_6 hθ ![c, b, b', -(c + b + b')] fun j => by
        fin_cases j
        · simpa using hc.1
        · simpa using hc.2.1
        · simpa using hc.2.2
    · have hd' := hbbImpl d (Finset.mem_insert_of_mem hd)
      fin_cases j
      · simpa using hdc
      · simpa using hd'.1
      · simpa using hd'.2.1
      · simpa using hd'.2.2
  have sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ v ∈ V n, constantCoeff (v γ') = 0 ∧ constantCoeff (v γ) ≠ 0 := by
    intro γ γ' hNeInProof
    obtain ⟨i, hi⟩ : ∃ i, x γ i - x γ' i ∉ Λ.lattice := by
      by_contra hcon
      push Not at hcon
      exact hNeInProof (hx γ γ' hcon).symm
    obtain ⟨ψ, hψs, finsuppSingle_55, -, differentiableOnInProof_13⟩ := hψ (x γ' i) {x γ i}
    refine ⟨2, _, ⟨_, algebraMapIff_8 hψs hχ i, rfl⟩, ?_, ?_⟩
    · simp [constantCoeffIdentity_7, finsuppSingle_55]
    · simp only [map_mul, map_pow, constantCoeffIdentity_7]
      exact mul_ne_zero (mul_ne_zero (differentiableOnInProof_13 _ (Finset.mem_singleton_self _) hi) (hValueEqZero_20 γ i.rev)) (pow_ne_zero 2 (hPolynomialGtAlgebraMap γ))
  have gen : ∀ γ i, ∃ n, ∃ v ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ v γ ∈ maximalIdeal (subringInProof_51 ℂ) ∧
      v γ - d • X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2 := by
    intro γ i
    obtain ⟨ψ, hψs, finsuppSingle_55, hψ', -⟩ := hψ (x γ i) ∅
    set F := supportMemIdeal (x γ) fun z => ψ (z i)
    set G := supportMemIdeal (x γ) fun z => χ (z i.rev)
    have matrixInProof_954 : supportMemIdeal (x γ) (fun z => ψ (z i) * χ (z i.rev)) = F * G :=
      chartMatrixLe symInProof _ (analyticAtAnalyticAtMem hψs.1 i) (analyticAtAnalyticAtMem hχ.1 i.rev)
    have hF0 : constantCoeff F = 0 := by rw [constantCoeffIdentity_7]; exact finsuppSingle_55
    have hDerivIdentity : F - deriv ψ (x γ i) • X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2 :=
      subMemMaximalIdeal_2 ol hF0 fun j => by rw [coeffEqPartialDerivFun, partialDerivFunEqDeriv hψs.1]
    refine ⟨2, _, ⟨_, algebraMapIff_8 hψs hχ i, rfl⟩, deriv ψ (x γ i) * constantCoeff (G * W γ ^ 2),
      mul_ne_zero hψ' ?_, ?_, ?_⟩
    · simp only [G, map_mul, map_pow, constantCoeffIdentity_7]
      exact mul_ne_zero (hValueEqZero_20 γ i.rev) (pow_ne_zero 2 (hPolynomialGtAlgebraMap γ))
    · rw [matrixInProof_954, mul_assoc]
      exact Ideal.mul_mem_right _ _ (isLocalRingIff_2.2 hF0)
    · rw [matrixInProof_954, mul_assoc]
      exact constantCoeffMemMaximalIdeal hDerivIdentity
  obtain ⟨L, hL⟩ := submoduleEqDep V one mul ol sep gen M
  refine ⟨L, fun y => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, hvImpl⟩ := hL fun γ => y γ * W γ ^ L
  refine ⟨h, hh, fun γ => (maximalIdealIffOrder ol).1 ?_⟩
  have hp : (supportMemIdeal (x γ) w * W γ) ^ L = 1 := by rw [hW γ, one_pow]
  rw [show supportMemIdeal (x γ) h - y γ = (supportMemIdeal (x γ) h * W γ ^ L - y γ * W γ ^ L) * supportMemIdeal (x γ) w ^ L by
    linear_combination (-(supportMemIdeal (x γ) h - y γ)) * hp]
  exact Ideal.mul_mem_right _ _ (hvImpl γ)

end Corollaries.EllipticTranscendence
