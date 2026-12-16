module

public import P.PrimeDigitModels.DigitModelConstruction.Reindex

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)

namespace PrimeDigitModel

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, IsBoundedWeight p (β α))
  {E : Option σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def univIciIndicatorIdentity (β : σ → ℝ → ℝ≥0) (E : Option σ → MixedSampleSpace → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  L2Filtration.univIci (D.weightedFiltration γ (E none)) (D.boundedDegreeMembership β fun α => E (some α)) a

private lemma reindexSomeInjectiveGt {E : Option σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω o => E o ω) : IsUniformLocal fun ω α => E (some α) ω :=
  IsUniformLocal.reindexImpl hE (Option.some_injective σ)

private lemma submoduleMatrixGt_2 (D : PrimeDigitModel W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, IsBoundedWeight p (β α)) {E : Option σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω o => E o ω) :
    IsFixedByStabilizer (fun ω o => E o ω) (D.boundedDegreeMembership β fun α => E (some α)) :=
  IsFixedByStabilizer.mono (PrimeDigitModel.submoduleMatrixGt_3 D hβ (reindexSomeInjectiveGt hE))
    fun _ _ hω => funext fun α => congrFun hω (some α)

private lemma repGt_4 (D : PrimeDigitModel W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, IsBoundedWeight p (β α)) {E : Option σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω o => E o ω) {γ γ' : ℝ → NNReal} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : L2Filtration.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.weightedFiltration γ (E none)) ∧ Φ.Rep f' (D.weightedFiltration γ' (E none)) ∧
        Φ.Rep g (D.boundedDegreeMembership β fun α => E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := PrimeDigitModel.isFiniteMeasureGtIndicatorIdentity D hE
    (J := Option (Option σ))
    (fun j => j.elim none id) (fun j => j.elim γ' fun o => o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω => ω (some none), fun ω => ω none, fun ω => ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, repGtSpan Finset.univ fun α => hΦ (some (some α))⟩

private lemma indicatorInProof_9 {I : Set ℝ} (hI : MeasurableSet I) : IsBoundedWeight p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma indicatorIdentityEqReal (D : PrimeDigitModel W)
    {e : MixedSampleSpace → ZMod p} (he : IsUniformLocal e) {I : Set ℝ} (hI : MeasurableSet I) :
    RadialMetricAction.radius (D.weightedFiltration (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← RadialMetricAction.matrixEqPow, PrimeDigitModel.lowIdentity D (indicatorInProof_9 hI)
    (indicatorInProof_9 hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem hEActEqEq (hγ : IsBoundedWeight p γ) {E' : Option σ → MixedSampleSpace → ZMod p} (hEImpl : IsUniformLocal fun ω o => E' o ω) :
    D.univIciIndicatorIdentity β E a γ = D.univIciIndicatorIdentity β E' a γ := by
  obtain ⟨g, hg⟩ := IsUniformLocal.algebraicNumbersEqConj hE hEImpl
  have hb : g • D.weightedFiltration γ (E none) = D.weightedFiltration γ (E' none) := by
    rw [D.eqv γ hγ g _ (IsUniformLocal.ackMembership hE none), hg]
  have hr : g • D.boundedDegreeMembership β (fun α => E (some α)) = D.boundedDegreeMembership β fun α => E' (some α) := by
    rw [PrimeDigitModel.locIdentity_13 D g hβ (reindexSomeInjectiveGt hE)]
    simp only [hg]
  show L2Filtration.univIci _ _ a = L2Filtration.univIci _ _ a
  rw [← hb, ← hr, actEq]

theorem powIdentity_171 (hγ : IsBoundedWeight p γ) (c : ℝ≥0) : D.univIciIndicatorIdentity β E a (c • γ) = c ^ 2 * D.univIciIndicatorIdentity β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := repGt_4 D hβ hE hγ hγ
  show L2Filtration.univIci _ _ a = _ * L2Filtration.univIci _ _ a
  rw [PrimeDigitModel.smul D hγ (IsUniformLocal.ackMembership hE none)]
  exact L2Filtration.Flat.univIciIdentity hf hg c a

theorem distIndicatorIdentity (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    |√(D.univIciIndicatorIdentity β E a γ) - √(D.univIciIndicatorIdentity β E a γ')| ≤ dist (D.weightedFiltration γ (E none)) (D.weightedFiltration γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := repGt_4 D hβ hE hγ hγ'
  exact L2Filtration.Flat.univIciDist hf hf' hg a

theorem addIdentity_331 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.univIciIndicatorIdentity β E a (γ + γ') = D.univIciIndicatorIdentity β E a γ + D.univIciIndicatorIdentity β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := repGt_4 D hβ hE hγ hγ'
  have he := IsUniformLocal.ackMembership hE none
  have hz := PrimeDigitModel.submoduleMatrixGt_3 D hβ (reindexSomeInjectiveGt hE)
  have hip : RadialMetricAction.conePairing (D.weightedFiltration γ (E none)) (D.weightedFiltration γ' (E none)) = 0 := by
    rw [PrimeDigitModel.lowIdentity D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have hMatrixIdentity_9 : RadialMetricAction.conePairing (D.weightedFiltration γ (E none)) (D.boundedDegreeMembership β fun α => E (some α)) = 0 :=
    PrimeDigitModel.matrixEqZero_20 D hγ hE (i := some) (fun t => Option.some_ne_none t) hz
  show L2Filtration.univIci _ _ a = L2Filtration.univIci _ _ a + L2Filtration.univIci _ _ a
  rw [PrimeDigitModel.add D hγ hγ' he]
  exact PrimeDigitModel.indicatorIdentityIdentity_4 D hγ he hE.1
    (PrimeDigitModel.submoduleMatrixGtIndicatorIdentity D hγ' hE none) (submoduleMatrixGt_2 D hβ hE) hip hMatrixIdentity_9 hf hf' hg a

theorem stepIdentity_59 : D.univIciIndicatorIdentity β E a 1 = val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * Real.log p := by
  have he := IsUniformLocal.ackMembership hE none
  have hind := IsUniformLocal.indepGt_4 hE (a := none) (i := some)
    fun t => Option.some_ne_none t
  have hz := PrimeDigitModel.submoduleMatrixGt_3 D hβ (reindexSomeInjectiveGt hE)
  show L2Filtration.univIci _ _ a = _
  rw [D.one _ he, L2Filtration.univIciEqStep (stepIdentity_24 hind hz) a,
    radius_sq_entropyFiltration_eq_entropy he.1, IsUniformLocal.H he, ZMod.card]

private abbrev simpleFuncInProof (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem aevalIdentityIdentity_57 (hγ : IsBoundedWeight p γ) : D.univIciIndicatorIdentity β E a (γ ∘ aevalIdentity_12 p √2) = D.univIciIndicatorIdentity β E a γ := by
  let q : Option σ → ℕ := fun o => o.elim 2 fun _ => 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', hEImpl⟩ := zModGt_7 p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := PrimeDigitModel.existsSubalgebraAlgebraicIndependent D q hq hE hEImpl
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set aevalIdentity_912 := γ ∘ aevalIdentity_12 p √((2 : ℕ) : ℝ)
  have minConditionMatrix : IsBoundedWeight p aevalIdentity_912 := IsBoundedWeight.aevalIdentity_12 hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o =>
    o.elim ⟨none, l⟩ fun α => ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact congrArg some (Option.some.inj (congrArg Sigma.fst hh))
  let b : Fin 2 → W.M.F := fun l => D.weightedFiltration aevalIdentity_912 (E' (i l none))
  let y : W.M.F := D.boundedDegreeMembership β fun α => E' (i 0 (some α))
  have hEi : ∀ l, IsUniformLocal fun ω o => E' (i l o) ω := fun l => IsUniformLocal.reindexImpl hEImpl (hi l)
  have hbx : D.weightedFiltration γ (E none) = FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (none, ⟨γ, hγ⟩)) := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.boundedDegreeMembership β fun α => E (some α)) =
      FiniteMassSubmoduleSystem.mapFiltration φ hφ (boxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) := by
    rw [spanIdentity_16]
    exact congrArg _ <| funext fun α => (hx (some α) ⟨β α, hβ α⟩).1.symm
  have hBEqIsLocalization : FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ • boxSum (Finset.univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have hConeIdentity_13 : FiniteMassSubmoduleSystem.mapFiltration ψ hψ (boxSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [spanIdentity_16]
    refine congrArg (boxSum Finset.univ) (funext fun α => ?_)
    have hs : NNReal.sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have honeImpl : (Finset.univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun l _ => Fin.ext (by
        have := l.2
        simp only [q, Option.elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, honeImpl]
    simp only [boxSum, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [boxMidIdentityEq, xIdentity]
    exact PrimeDigitModel.indicatorIdentityIdentity_3 D (hβ α) (IsUniformLocal.ackMembership hEImpl _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := PrimeDigitModel.isFiniteMeasureGtIndicatorIdentity D hEImpl (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l => i l none) fun α => i 0 (some α)) (Sum.elim (fun _ => aevalIdentity_912) β)
    (by rintro (_ | α); exacts [minConditionMatrix, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω => ω (Sum.inl l)) (b l) := fun l => hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω => ∑ α, ω (Sum.inr α)) y := repGtSpan Finset.univ fun α => hΦ (Sum.inr α)
  have hB : boxSum Finset.univ b = RadialMetricAction.box (b 0) (b 1) := by
    have := repGtSpan Finset.univ hb
    simp only [Fin.sum_univ_two] at this
    exact L2Filtration.Flat.isomorphicImpl this (Φ.add (hb 0) (hb 1))
  have hSubmoduleMatrixIdentity_39 : IsFixedByStabilizer (fun ω (_ : Unit) => E' (i 1 none) ω) (b 1) :=
    IsFixedByStabilizer.mono (Eqv.aevalEqU (D.eqv aevalIdentity_912 minConditionMatrix) (IsUniformLocal.ackMembership hEImpl _))
      fun _ _ hω => congrFun hω ()
  have hOfAddIdentity_2 : IsFixedByStabilizer (fun ω α => E' (i 0 (some α)) ω) y :=
    PrimeDigitModel.submoduleMatrixGt_3 D hβ (IsUniformLocal.reindexImpl hEImpl fun α α' hh => Option.some.inj (hi 0 hh))
  have hip : RadialMetricAction.conePairing (b 0) (b 1) = 0 :=
    PrimeDigitModel.matrixEqZero_20 D minConditionMatrix hEImpl (i := fun _ : Unit => i 1 none)
      (fun _ hh => absurd (congrArg (fun s => s.2.val) hh) (by simp [i])) hSubmoduleMatrixIdentity_39
  have hMatrixIdentity_9 : RadialMetricAction.conePairing (b 0) y = 0 :=
    PrimeDigitModel.matrixEqZero_20 D minConditionMatrix hEImpl (i := fun α => i 0 (some α))
      (fun _ hh => by have := congrArg Sigma.fst hh; simp [i] at this) hOfAddIdentity_2
  have hsplit : L2Filtration.univIci (RadialMetricAction.box (b 0) (b 1)) y a = L2Filtration.univIci (b 0) y a + L2Filtration.univIci (b 1) y a :=
    PrimeDigitModel.indicatorIdentityIdentity_4 D minConditionMatrix (IsUniformLocal.ackMembership hEImpl _) hEImpl.1
      (PrimeDigitModel.submoduleMatrixGtIndicatorIdentity D minConditionMatrix hEImpl _)
      (IsFixedByStabilizer.mono hOfAddIdentity_2 fun _ _ hω => funext fun α => congrFun hω _)
      hip hMatrixIdentity_9 (hb 0) (hb 1) hy a
  have hconj : ∀ l, L2Filtration.univIci (b l) y a = D.univIciIndicatorIdentity β E a aevalIdentity_912 := by
    intro l
    rw [← hEActEqEq D hβ (hEi l) a minConditionMatrix hE]
    rfl
  show _ = L2Filtration.univIci _ _ a
  rw [hbx, hrx, measureUnivEq, ← measureUnivEq ψ hψ, hBEqIsLocalization, hConeIdentity_13, hB,
    L2Filtration.Flat.univIciIdentity (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

theorem indicatorEqStep (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.univIciIndicatorIdentity β E a (I.indicator 1) = val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * D.m.real I := by
  have he := IsUniformLocal.ackMembership hE none
  have := PrimeDigitModel.isFiniteMeasureInProof D
  set s := val ((D.boundedDegreeMembership β fun α => E (some α)).step a)
  obtain ⟨ν, hν, hMulEqBy_33⟩ := realIdentity_4 D.m (fun J => D.univIciIndicatorIdentity β E a (J.indicator 1))
    (fun _ _ => L2Filtration.univIciNonneg _ _ _)
    (fun _ hJImpl => (L2Filtration.univIciLePow _ _ _).trans (indicatorIdentityEqReal D he hJImpl).le)
    (fun J J' hJImpl hJ' hd => by
      rw [Set.indicator_union_of_disjoint hd]
      refine addIdentity_331 D hβ hE a (indicatorInProof_9 hJImpl) (indicatorInProof_9 hJ') fun μ => ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, Set.disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real Set.univ = s * Real.log p := by
    rw [hMulEqBy_33 _ MeasurableSet.univ, Set.indicator_univ]
    exact stepIdentity_59 D hβ hE a
  rw [← hMulEqBy_33 I hI, PrimeDigitModel.measureIdentity_2 D hp]
  have differentiableOnEqExp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (Set.subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
    · exact h1
  have hsupp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
    have hJImpl : MeasurableSet (Set.Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (hMulEqBy_33 _ hJImpl).trans_le ((L2Filtration.univIciLePow _ _ _).trans (indicatorIdentityEqReal D he hJImpl).le)
    have hm0 : D.m.real (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, PrimeDigitModel.icoEqZero D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have matrixZMod_46 : Measure.map (aevalIdentity_12 p √2) ν = ν := by
    refine Measure.ext fun J hJImpl => ?_
    have hJ' : MeasurableSet (aevalIdentity_12 p √2 ⁻¹' J) := measurableAevalIdentity _ hJImpl
    rw [Measure.map_apply (measurableAevalIdentity (p := p) _) hJImpl, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [hMulEqBy_33 _ hJ', hMulEqBy_33 _ hJImpl]
    have hind : (aevalIdentity_12 p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ aevalIdentity_12 p √2 := by
      funext μ
      by_cases hμ : aevalIdentity_12 p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact aevalIdentityIdentity_57 D hβ hE a (indicatorInProof_9 hJImpl)
  set c : NNReal := (Real.toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have hRealEqTrue : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J => by
    simp [measureReal_def, hc]
  have hMeasureLeAdd := mEqMeasure hp (c • ν)
    (by simp [hsupp])
    (by rw [hRealEqTrue, huniv]; field_simp)
    (by rw [Measure.map_smul, matrixZMod_46]; exact (measurableAevalIdentity (p := p) _).aemeasurable)
  rw [← hMeasureLeAdd, hRealEqTrue]
  field_simp

private lemma stepIdentity_56 (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.univIciIndicatorIdentity β E a f =
      val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * RadialMetricAction.radius (D.weightedFiltration f (E none)) ^ 2 := by
  have he := IsUniformLocal.ackMembership hE none
  refine SimpleFunc.induction (fun c {I} hI => ?_) (fun f g hdis hf hg => ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, powIdentity_171 D hβ hE a (indicatorInProof_9 hI) c, indicatorEqStep D hβ hE a hp hI,
      PrimeDigitModel.smul D (indicatorInProof_9 hI) he, RadialMetricAction.valuationIdentity_3, mul_pow,
      indicatorIdentityEqReal D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have hDisjointLeftIdentity := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at hDisjointLeftIdentity
        simp [hDisjointLeftIdentity]
    have hip : RadialMetricAction.conePairing (D.weightedFiltration f (E none)) (D.weightedFiltration g (E none)) = 0 := by
      rw [PrimeDigitModel.lowIdentity D (measurableFiniteRange f) (measurableFiniteRange g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, addIdentity_331 D hβ hE a (measurableFiniteRange f) (measurableFiniteRange g) hfg,
      hf, hg, PrimeDigitModel.add D (measurableFiniteRange f) (measurableFiniteRange g) he,
      RadialMetricAction.powEqMatrix, hip]
    ring

theorem stepIdentity_17 (hp : 3 ≤ p) (hγ : IsBoundedWeight p γ) :
    D.univIciIndicatorIdentity β E a γ = val ((D.boundedDegreeMembership β fun α => E (some α)).step a) * radius (D.weightedFiltration γ (E none)) ^ 2 := by
  have he := IsUniformLocal.ackMembership hE none
  have := PrimeDigitModel.isFiniteMeasureInProof D
  set s := val ((D.boundedDegreeMembership β fun α => E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := stepIdentity_59 D hβ hE a
    have h2 : 0 ≤ D.univIciIndicatorIdentity β E a 1 := L2Filtration.univIciNonneg _ _ _
    have differentiableOnEqExp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 differentiableOnEqExp
  obtain ⟨f, hf⟩ := IsBoundedWeight.simpleFuncGeTendsto hγ
    (PrimeDigitModel.icoEqZero D)
  set b := D.weightedFiltration γ (E none)
  have hd : Filter.Tendsto (fun n => dist (D.weightedFiltration (f n) (E none)) b) Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← PrimeDigitModel.distEqSubmodule D (measurableFiniteRange (f n)) hγ he,
      Real.sqrt_sq dist_nonneg]
  have hu : Filter.Tendsto (fun n => √(D.univIciIndicatorIdentity β E a (f n))) Filter.atTop
      (nhds √(D.univIciIndicatorIdentity β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
    rw [Real.norm_eq_abs]
    exact distIndicatorIdentity D hβ hE a (measurableFiniteRange (f n)) hγ
  have hvImpl : Filter.Tendsto (fun n => √(D.univIciIndicatorIdentity β E a (f n))) Filter.atTop
      (nhds (√s * RadialMetricAction.radius b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hmul)
    rw [stepIdentity_56 D hβ hE a hp (f n), Real.sqrt_mul hs, Real.sqrt_sq (RadialMetricAction.valueNonneg _),
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (Real.sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu hvImpl
  have h0 : 0 ≤ D.univIciIndicatorIdentity β E a γ := L2Filtration.univIciNonneg _ _ _
  rw [← Real.sq_sqrt h0, hlim, mul_pow, Real.sq_sqrt hs]

end PrimeDigitModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
