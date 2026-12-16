import P.TranscendenceValuations.MordellLangCurves.SumIdentity
import P.TranscendenceValuations.MordellLangCurves.EvalSubring
import P.TranscendenceValuations.MordellLangCurves.MapDvdIdeal
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open NumberField Height Module FunctionFieldHeights ENNReal
noncomputable section

structure modularFormCard where
  F : IntermediateField ℚ AlgebraicClosureCarrier
  fin : FiniteDimensional ℚ F
instance (K : modularFormCard) : NumberField K.F := { to_finiteDimensional := K.fin }
def modularFormCard.gen {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) : modularFormCard := ⟨IntermediateField.adjoin ℚ (Set.range x),
  IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral⟩
theorem modularFormCard.genMembership {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) (i : ι) : x i ∈ (modularFormCard.gen x).F :=
  IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
def modularFormCard.submoduleEqTop (K K' : modularFormCard) : modularFormCard := ⟨K.F ⊔ K'.F, by have := K.fin; have := K'.fin; infer_instance⟩

def affineHeightImpl {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) : ℝ :=
  logHeight (fun i => (⟨x i, modularFormCard.genMembership x i⟩ : (modularFormCard.gen x).F)) / finrank ℚ (modularFormCard.gen x).F

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
theorem infinitePlaceEqProd_3 {α K : Type*} [Field K] [NumberField K] (a : α → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (a i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (a i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (a i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      ⨆ i, ‖φ (a i)‖ = ⨆ i, w (a i) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem algebraMapEqFinrank_14 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : (K →+* ℂ) → ℝ) :
    ∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L)) = (∏ φ : K →+* ℂ, f φ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => DFunLike.congr_fun ψ.2 r }
      invFun := fun g => ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun ψ => rfl
      right_inv := fun g => rfl }

theorem mulHeightIdentity_11 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight a ^ finrank K L := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose b hb using hc
  have hc0 : ((c : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.2
  set d : K := ((c : 𝓞 K) : K)
  have hValueEqZero_18 : (fun i => ((b i : 𝓞 K) : K)) = d • a := by
    funext i
    simpa [Algebra.smul_def] using hb i
  have hbL : (fun i => algebraMap K L (b i)) =
      algebraMap K L d • fun i => algebraMap K L (a i) := by
    funext i
    have hi := congr_fun hValueEqZero_18 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hK0 : (fun i => ((b i : 𝓞 K) : K)) ≠ 0 := by
    rw [hValueEqZero_18]
    exact smul_ne_zero hc0 ha
  have hb0Impl : b ≠ 0 := fun h => hK0 (by simp [h]; rfl)
  let b' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (b i)
  have hL0Impl : (fun i => ((b' i : 𝓞 L) : L)) ≠ 0 := by
    intro h
    refine hK0 (funext fun i => (algebraMap K L).injective ?_)
    have hi : ((b' i : 𝓞 L) : L) = 0 := congr_fun h i
    rw [Pi.zero_apply, map_zero]
    exact hi
  have hMaxEqLeMaxRight : b' ≠ 0 := fun h => hL0Impl (by simp [h]; rfl)
  have hspanImpl : Ideal.span (Set.range b') =
      (Ideal.span (Set.range b)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have eK := absNorm_mul_finprod_finitePlace_eq_one hb0Impl
  have eL := absNorm_mul_finprod_finitePlace_eq_one hMaxEqLeMaxRight
  rw [hspanImpl, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at eL
  rw [← mulHeight_smul_eq_mulHeight a hc0, ← hValueEqZero_18,
    ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0), ← hbL]
  change mulHeight (fun i => ((b' i : 𝓞 L) : L)) = _
  rw [NumberField.mulHeight_eq hL0Impl, NumberField.mulHeight_eq hK0,
    eq_inv_of_mul_eq_one_right eK, eq_inv_of_mul_eq_one_right eL,
    infinitePlaceEqProd_3, infinitePlaceEqProd_3]
  have hExpBound_8 := algebraMapEqFinrank_14 (L := L) (fun φ : K →+* ℂ => ⨆ i, ‖φ (b i)‖)
  change ∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖ = _ at hExpBound_8
  change (∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖) * _ = _
  rw [hExpBound_8]
  push_cast
  rw [mul_pow, inv_pow]

theorem logHeightEqFinrank_5 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    logHeight (fun i => algebraMap K L (a i)) = finrank K L * logHeight a := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeightIdentity_11,
    Real.log_pow]

theorem affineHeightEqLogHeight_2 (K : modularFormCard) (x : ι → K.F) :
    affineHeightImpl (fun i => (x i : AlgebraicClosureCarrier)) = logHeight x / finrank ℚ K.F := by
  set K₀ := modularFormCard.gen (fun i => (x i : AlgebraicClosureCarrier))
  have hle : K₀.F ≤ K.F :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2)
  let _ : Algebra K₀.F K.F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₀.F K.F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hx : (fun i => algebraMap K₀.F K.F ⟨x i, modularFormCard.genMembership _ i⟩) = x :=
    funext fun i => Subtype.ext rfl
  have h1 := logHeightEqFinrank_5 (K := K₀.F) (L := K.F)
    (fun i => (⟨x i, modularFormCard.genMembership _ i⟩ : K₀.F))
  rw [hx] at h1
  have hpos : (0 : ℝ) < finrank K₀.F K.F := Nat.cast_pos.mpr Module.finrank_pos
  have injectivePos_2 : (0 : ℝ) < finrank ℚ K₀.F := Nat.cast_pos.mpr Module.finrank_pos
  have : Module.Free K₀.F K.F := Module.Free.of_divisionRing _ _
  change logHeight (fun i => (⟨x i, modularFormCard.genMembership _ i⟩ : K₀.F)) / (finrank ℚ K₀.F : ℝ) = _
  rw [h1, ← Module.finrank_mul_finrank ℚ K₀.F K.F]
  push_cast
  field_simp
theorem affineHeightNonneg (x : ι → AlgebraicClosureCarrier) : 0 ≤ affineHeightImpl x :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem affineHeightIdentity (x : ι → AlgebraicClosureCarrier) {c : AlgebraicClosureCarrier} (hc : c ≠ 0) : affineHeightImpl (c • x) = affineHeightImpl x := by
  let y : Option ι → AlgebraicClosureCarrier := fun o => o.elim c x
  let K := modularFormCard.gen y
  let x' : ι → K.F := fun i => ⟨x i, modularFormCard.genMembership y (some i)⟩
  let c' : K.F := ⟨c, modularFormCard.genMembership y none⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h1 := affineHeightEqLogHeight_2 K (c' • x')
  have h2 := affineHeightEqLogHeight_2 K x'
  rw [Height.logHeight_smul_eq_logHeight x' hc'] at h1
  exact h1.trans h2.symm
theorem affineHeightIdentity_4 (x : ι → AlgebraicClosureCarrier) (n : ℕ) : affineHeightImpl (fun i => x i ^ n) = n * affineHeightImpl x := by
  let y : ι → (modularFormCard.gen x).F := fun i => ⟨x i, modularFormCard.genMembership x i⟩
  have h := affineHeightEqLogHeight_2 (modularFormCard.gen x) (y ^ n)
  simp only [Pi.pow_apply, IntermediateField.coe_pow, logHeight_pow] at h
  rw [h, mul_div_assoc]
  rfl
theorem affineHeightEqZero (c : AlgebraicClosureCarrier) : affineHeightImpl (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [affineHeightImpl, logHeight_eq_zero_of_subsingleton, zero_div]
  · set y : (modularFormCard.gen fun _ : ι => c).F := ⟨c, modularFormCard.genMembership _ i₀⟩
    have hy : (fun i => (⟨c, modularFormCard.genMembership (fun _ : ι => c) i⟩ : (modularFormCard.gen fun _ : ι => c).F)) = y • 1 :=
      funext fun i => Subtype.ext (by simp [y])
    rw [affineHeightImpl, hy]
    rcases eq_or_ne y 0 with hc | hc
    · rw [hc, zero_smul, logHeight_zero, zero_div]
    · rw [logHeight_smul_eq_logHeight _ hc, logHeight_one, zero_div]
theorem affineHeightIdentity_3 {x : ι → AlgebraicClosureCarrier} {y : ι' → AlgebraicClosureCarrier} (hx : x ≠ 0) (hy : y ≠ 0) :
    affineHeightImpl (fun p : ι × ι' => x p.1 * y p.2) = affineHeightImpl x + affineHeightImpl y := by
  set K : modularFormCard := (modularFormCard.gen x).submoduleEqTop (modularFormCard.gen y)
  have valuationBound : ∀ i, x i ∈ K.F := fun i => (le_sup_left : (modularFormCard.gen x).F ≤ _) (modularFormCard.genMembership x i)
  have my : ∀ j, y j ∈ K.F := fun j => (le_sup_right : (modularFormCard.gen y).F ≤ _) (modularFormCard.genMembership y j)
  set x' : ι → K.F := fun i => ⟨x i, valuationBound i⟩
  set y' : ι' → K.F := fun j => ⟨y j, my j⟩
  have hx' : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  have hy' : y' ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨j, fun h => hj (congrArg Subtype.val h)⟩
  have e1 : affineHeightImpl x = logHeight x' / finrank ℚ K.F := affineHeightEqLogHeight_2 K x'
  have e2 : affineHeightImpl y = logHeight y' / finrank ℚ K.F := affineHeightEqLogHeight_2 K y'
  have e3Impl : affineHeightImpl (fun p : ι × ι' => x p.1 * y p.2) =
      logHeight (fun p : ι × ι' => x' p.1 * y' p.2) / finrank ℚ K.F :=
    affineHeightEqLogHeight_2 K (fun p : ι × ι' => x' p.1 * y' p.2)
  rw [e1, e2, e3Impl, logHeight_fun_mul_eq hx' hy', add_div]
end

def TorCondition : Type := {O : ValuationSubring AlgebraicClosureCarrier // O ≠ ⊤}
abbrev TorCondition.v (O : TorCondition) := O.1.valuation
def TorCondition.subMemSubmodule (O : TorCondition) : ℕ := sInf {n : ℕ | 0 < n ∧ O.v (n : AlgebraicClosureCarrier) < 1}
theorem valuationLeOne_94 (O : ValuationSubring AlgebraicClosureCarrier) {x : AlgebraicClosureCarrier}
    (hx : IsIntegral ℤ x) : O.valuation x ≤ 1 := by
  have h : IsIntegral O x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact O.valuation_le_one y

theorem asIdealIff_13 (K : modularFormCard) (O : TorCondition) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F),
      ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : AlgebraicClosureCarrier) < 1 := by
  have hle (a : 𝓞 K.F) : O.v ((a : K.F) : AlgebraicClosureCarrier) ≤ 1 :=
    valuationLeOne_94 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F AlgebraicClosureCarrier))
  let φ : 𝓞 K.F →+* O.1 :=
    ((algebraMap K.F AlgebraicClosureCarrier).comp (algebraMap (𝓞 K.F) K.F)).codRestrict O.1.toSubring
      fun a => (O.1.valuation_le_one_iff _).mp (hle a)
  let P : Ideal (𝓞 K.F) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hP (a : 𝓞 K.F) : a ∈ P ↔ O.v ((a : K.F) : AlgebraicClosureCarrier) < 1 := O.1.valuation_lt_one_iff (φ a)
  obtain ⟨x, hx⟩ : ∃ x : AlgebraicClosureCarrier, x ∉ O.1 := by
    by_contra! h
    exact O.2 (top_unique fun x _ => h x)
  obtain ⟨n, hn0Impl, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hlt : O.v (n : AlgebraicClosureCarrier) < 1 := by
    have h1 := valuationLeOne_94 O.1 hn
    have h2 : 1 < O.v x := by
      rw [← not_le, O.1.valuation_le_one_iff]; exact hx
    rw [zsmul_eq_mul, map_mul] at h1
    by_contra! h3
    exact absurd (h1.trans_lt' (h2.trans_le (le_mul_of_one_le_left' h3))) (lt_irrefl _)
  refine ⟨⟨P, Ideal.comap_isPrime φ _, fun h => ?_⟩, hP⟩
  have : (n : 𝓞 K.F) ∈ P := (hP _).mpr (by simpa using hlt)
  rw [h, Ideal.mem_bot] at this
  exact hn0Impl (by exact_mod_cast this)

theorem valuationIff_106 (K : modularFormCard) (O : TorCondition) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F))
    (hvImpl : ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : AlgebraicClosureCarrier) < 1) (x y : K.F) :
    O.v (x : AlgebraicClosureCarrier) ≤ O.v (y : AlgebraicClosureCarrier) ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  let w := O.1.valuation.comap (algebraMap K.F AlgebraicClosureCarrier)
  have hw (z : K.F) : w z = O.v (z : AlgebraicClosureCarrier) := rfl
  have hle (a : 𝓞 K.F) : w (algebraMap (𝓞 K.F) K.F a) ≤ 1 :=
    valuationLeOne_94 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F AlgebraicClosureCarrier))
  have hsub : (v.valuation K.F).valuationSubring ≤ w.valuationSubring := by
    intro z hz
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K.F) z hz
    have hd1Impl : w (algebraMap (𝓞 K.F) K.F d) = 1 :=
      le_antisymm (hle d) (not_lt.mp fun h => hd ((hvImpl d).mpr h))
    have h := congrArg w hnd
    rw [map_mul, hd1Impl, mul_one] at h
    show w z ≤ 1
    rw [h]
    exact hle n
  have htop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    refine (w.valuationSubring_eq_top_iff.mp h) ⟨⟨algebraMap (𝓞 K.F) K.F a, ?_, ((hvImpl a).mp ha).ne⟩⟩
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K.F) K.F)).mpr ha0
  have : Ring.KrullDimLE 1 (v.valuation K.F).valuationSubring :=
    inferInstanceAs (Ring.KrullDimLE 1 (v.valuation K.F).integer)
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub htop
  exact (((v.valuation K.F).isEquiv_iff_valuationSubring w).mpr heq x y).symm

theorem finitePlaceIffValuation_6 (K : modularFormCard) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) (x y : K.F) :
    FinitePlace.mk v x ≤ FinitePlace.mk v y ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem asIdealIff_15 (K : modularFormCard) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) :
    ∃ O : TorCondition, ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : AlgebraicClosureCarrier) < 1 := by
  let f : (v.valuation K.F).integer →+* AlgebraicClosureCarrier :=
    (algebraMap K.F AlgebraicClosureCarrier).comp (v.valuation K.F).integer.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key (a : 𝓞 K.F) : a ∈ v.asIdeal ↔ B.valuation ((a : K.F) : AlgebraicClosureCarrier) < 1 := by
    have ha : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ 1 := v.valuation_le_one a
    let b : (v.valuation K.F).integer := ⟨_, ha⟩
    rw [← v.valuation_lt_one_iff_mem (K := K.F) a]
    have h1 : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) < 1 ↔ ¬ IsUnit b := by
      rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
      exact and_iff_right ha
    have h2 : B.valuation ((a : K.F) : AlgebraicClosureCarrier) < 1 ↔ ¬ IsUnit (f.codRestrict B.toSubring hB b) := by
      change B.valuation ((f.codRestrict B.toSubring hB b : B) : AlgebraicClosureCarrier) < 1 ↔ _
      rw [← B.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2, isUnit_map_iff]
  refine ⟨⟨B, fun h => ?_⟩, key⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine (B.eq_top_iff.mp h) ⟨⟨((a : K.F) : AlgebraicClosureCarrier), ?_, ((key a).mp ha).ne⟩⟩
  rw [Valuation.ne_zero_iff]
  exact_mod_cast ha0

theorem subgroupEquivEqApp (K : modularFormCard) : ∃ ρ : TorCondition → FinitePlace K.F, Function.Surjective ρ ∧
    ∀ O (x y : K.F), ρ O x ≤ ρ O y ↔ O.v x ≤ O.v y := by
  choose v hvImpl using asIdealIff_13 K
  refine ⟨fun O => FinitePlace.mk (v O), fun w => ?_, fun O x y => ?_⟩
  · obtain ⟨O, hO⟩ := asIdealIff_15 K (FinitePlace.maximalIdeal w)
    refine ⟨O, (congrArg FinitePlace.mk ?_).trans (FinitePlace.mk_maximalIdeal w)⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => (hvImpl O a).trans (hO a).symm)
  · exact (finitePlaceIffValuation_6 K (v O) x y).trans (valuationIff_106 K O (v O) (hvImpl O) x y).symm
def modularFormCard.finrankBound (K : modularFormCard) : TorCondition → FinitePlace K.F := (subgroupEquivEqApp K).choose
theorem modularFormCard.surjectiveFinrankBound_3 (K : modularFormCard) : Function.Surjective K.finrankBound := (subgroupEquivEqApp K).choose_spec.1
theorem modularFormCard.resultantBound (K : modularFormCard) (O : TorCondition) (x y : K.F) : K.finrankBound O x ≤ K.finrankBound O y ↔ O.v x ≤ O.v y := (subgroupEquivEqApp K).choose_spec.2 O x y
theorem modularFormCard.finrankBoundIff_9 (K : modularFormCard) (O : TorCondition) (n : ℕ) :
    K.finrankBound O (n : K.F) < 1 ↔ O.v (n : AlgebraicClosureCarrier) < 1 := by
  have h := K.resultantBound O 1 (n : K.F)
  rw [map_one] at h
  have hc : (((n : K.F) : AlgebraicClosureCarrier)) = (n : AlgebraicClosureCarrier) := by simp
  have h1 : (((1 : K.F) : AlgebraicClosureCarrier)) = 1 := by simp
  rw [hc, h1, map_one] at h
  rw [← not_le, ← not_le, h]

theorem modularFormCard.finrankBoundIdentity_27 (K : modularFormCard) (O : TorCondition) : sInfProdIdentity (K.finrankBound O) = O.subMemSubmodule := by
  unfold sInfProdIdentity TorCondition.subMemSubmodule
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, modularFormCard.finrankBoundIff_9]
theorem TorCondition.valuePos_258 (O : TorCondition) : ∃ n : ℕ, 0 < n ∧ O.v (n : AlgebraicClosureCarrier) < 1 := by
  by_contra h
  push Not at h
  apply O.2
  rw [eq_top_iff]
  intro x _
  have hvImpl : ∀ n : ℕ, 0 < n → O.v (n : AlgebraicClosureCarrier) = 1 := fun n hn =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)) (h n hn)
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, hm, hint⟩ := hx.exists_integral_multiple
  have hO : IsIntegral O.1 (m • x) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  have hmxImpl : O.v (m • x) ≤ 1 := by
    rw [← hy]
    exact O.1.valuation_le_one y
  have hvm : O.v (m : AlgebraicClosureCarrier) = 1 := by
    rcases Int.natAbs_eq m with h' | h'
    · rw [h', Int.cast_natCast]
      exact hvImpl _ (Int.natAbs_pos.2 hm)
    · rw [h', Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
      exact hvImpl _ (Int.natAbs_pos.2 hm)
  rw [zsmul_eq_mul, map_mul, hvm, one_mul] at hmxImpl
  exact (O.1.valuation_le_one_iff x).1 hmxImpl

theorem TorCondition.primeIff (O : TorCondition) : O.subMemSubmodule.Prime ∧ ∀ n : ℕ, O.v (n : AlgebraicClosureCarrier) < 1 ↔ O.subMemSubmodule ∣ n := by
  have hle : ∀ n : ℕ, O.v (n : AlgebraicClosureCarrier) ≤ 1 := fun n =>
    (O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)
  have hmem : O.subMemSubmodule ∈ {n : ℕ | 0 < n ∧ O.v (n : AlgebraicClosureCarrier) < 1} :=
    Nat.sInf_mem (TorCondition.valuePos_258 O)
  have hdvd : ∀ n : ℕ, O.v (n : AlgebraicClosureCarrier) < 1 ↔ O.subMemSubmodule ∣ n := by
    intro n
    constructor
    · intro hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      have hlt : n % O.subMemSubmodule < O.subMemSubmodule := Nat.mod_lt _ hmem.1
      have hvImpl : O.v ((n % O.subMemSubmodule : ℕ) : AlgebraicClosureCarrier) < 1 := by
        have hsub : ((n % O.subMemSubmodule : ℕ) : AlgebraicClosureCarrier) = n - O.subMemSubmodule * (n / O.subMemSubmodule : ℕ) := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast Nat.mod_add_div n O.subMemSubmodule
        rw [hsub]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hmem.2
      exact (not_le.2 hlt) (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, hvImpl⟩)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle k)) hmem.2
  refine ⟨Nat.prime_iff.2 ⟨hmem.1.ne', ?_, ?_⟩, hdvd⟩
  · rw [Nat.isUnit_iff]
    intro h1
    have h2 := hmem.2
    rw [h1, Nat.cast_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro a b hab
    rw [← hdvd, Nat.cast_mul, map_mul] at hab
    rw [← hdvd, ← hdvd]
    by_contra hc
    push Not at hc
    rw [le_antisymm (hle a) hc.1, le_antisymm (hle b) hc.2, one_mul] at hab
    exact lt_irrefl _ hab
instance : Nonempty TorCondition := by
  let K : modularFormCard := modularFormCard.gen fun _ : Unit => (0 : AlgebraicClosureCarrier)
  obtain ⟨ρ, hρ, -⟩ := subgroupEquivEqApp K
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K.F)
  obtain ⟨O, -⟩ := hρ (FinitePlace.mk ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩)
  exact ⟨O⟩
theorem finitePlaceEqAlgebraMap (c : AlgebraicClosureCarrier) : ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring AlgebraicClosureCarrier, (N : AlgebraicClosureCarrier) * c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun O => ?_⟩
  have habs : IsIntegral ℤ (|y| • c) := by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hint
    · simpa [neg_smul] using hint.neg
  have hN : IsIntegral ℤ ((y.natAbs : AlgebraicClosureCarrier) * c) := by
    rwa [zsmul_eq_mul, ← Int.natCast_natAbs, Int.cast_natCast] at habs
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hN.tower_top (A := O))
  rw [← hx]
  exact x.2

def modularFormCard.wt (K : modularFormCard) (W : Finset (FinitePlace K.F)) : ℝ := (∑ w ∈ W, prodIdentity_5 w) / finrank ℚ K.F
def mvPolynomialEqSubtype (T : Set TorCondition) : ℝ≥0∞ :=
  ⨅ (K : modularFormCard) (W : Finset (FinitePlace K.F)) (_ : ∀ O ∈ T, K.finrankBound O ∈ W), ENNReal.ofReal (K.wt W)
theorem modularFormCard.mapOneNotLeEq {F : Type} [Field F] [NumberField F] {w₁ w₂ : FinitePlace F}
    (h : ∀ x y : F, w₁ x ≤ w₁ y ↔ w₂ x ≤ w₂ y) : w₁ = w₂ := by
  have hlt : ∀ x : F, w₁ x < 1 ↔ w₂ x < 1 := fun x => by
    have := h 1 x
    rw [map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have hmem : ∀ (w : FinitePlace F) (r : 𝓞 F), r ∈ w.maximalIdeal.asIdeal ↔ w (algebraMap (𝓞 F) F r) < 1 :=
    fun w r => by
      rw [← FinitePlace.norm_lt_one_iff_mem (K := F) w.maximalIdeal r, FinitePlace.norm_embedding_eq]
  rw [← FinitePlace.maximalIdeal_inj]
  ext r
  rw [hmem, hmem, hlt]

theorem modularFormCard.finrankBoundIdentity_61 {K K' : modularFormCard} (h : K.F ≤ K'.F) (W : Finset (FinitePlace K.F)) :
    ∃ W' : Finset (FinitePlace K'.F), (∀ O, K'.finrankBound O ∈ W' ↔ K.finrankBound O ∈ W) ∧ K'.wt W' = K.wt W := by
  classical
  let _ : Algebra K.F K'.F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hcoe : ∀ x : K.F, ((algebraMap K.F K'.F x : K'.F) : AlgebraicClosureCarrier) = x := fun _ => rfl
  obtain ⟨ρ, m, hm, hs⟩ := algebraMapEqFinrank_7 (F := K.F) (F' := K'.F)
  choose s hs1 hs2Impl using hs
  have hρ : ∀ O : TorCondition, ρ (K'.finrankBound O) = K.finrankBound O := fun O => by
    apply modularFormCard.mapOneNotLeEq
    intro x y
    rw [modularFormCard.resultantBound, ← hcoe x, ← hcoe y, ← modularFormCard.resultantBound, (hm _).2, (hm _).2]
    exact (pow_le_pow_iff_left₀ (apply_nonneg (ρ (K'.finrankBound O)) x) (apply_nonneg (ρ (K'.finrankBound O)) y)
      (hm _).1.ne').symm
  have valuationInProof_86 : ∀ w', prodIdentity_5 w' = m w' * prodIdentity_5 (ρ w') := fun w' => by
    have hn : ∀ n : ℕ, w' (n : K'.F) = ρ w' (n : K.F) ^ m w' := fun n => by
      rw [← map_natCast (algebraMap K.F K'.F) n, (hm w').2]
    have hch : sInfProdIdentity w' = sInfProdIdentity (ρ w') := by
      unfold sInfProdIdentity
      congr 1
      exact Set.ext fun n => and_congr_right fun _ => by
        rw [hn, pow_lt_one_iff_of_nonneg (apply_nonneg _ _) (hm w').1.ne']
    unfold prodIdentity_5
    rw [hch, hn, Real.log_pow]
    ring
  refine ⟨W.biUnion s, fun O => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, hs1]
    rw [hρ]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  · have hdisj : (W : Set (FinitePlace K.F)).PairwiseDisjoint s := fun w _ w₂ _ hNeInProof =>
      Finset.disjoint_left.2 fun w' h1 h2 => hNeInProof (((hs1 w w').1 h1).symm.trans ((hs1 w₂ w').1 h2))
    have hsum : ∑ w' ∈ W.biUnion s, prodIdentity_5 w' = finrank K.F K'.F * ∑ w ∈ W, prodIdentity_5 w := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hs2Impl w, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [valuationInProof_86, (hs1 w w').1 hw']
    have htow : finrank ℚ K.F * finrank K.F K'.F = finrank ℚ K'.F := Module.finrank_mul_finrank ℚ K.F K'.F
    have hpos : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have injectivePos_2 : (0 : ℝ) < finrank K.F K'.F := by exact_mod_cast Module.finrank_pos
    unfold modularFormCard.wt
    rw [hsum, ← htow, Nat.cast_mul]
    field_simp
theorem finrankBoundEqENNReal (K : modularFormCard) (W : Finset (FinitePlace K.F)) : mvPolynomialEqSubtype {O | K.finrankBound O ∈ W} = ENNReal.ofReal (K.wt W) := by
  apply le_antisymm
  · exact iInf₂_le_of_le K W (iInf_le_of_le (fun O hO => hO) le_rfl)
  · refine le_iInf fun K' => le_iInf fun W' => le_iInf fun hW' => ?_
    obtain ⟨U, hU, hIccMembership⟩ := modularFormCard.finrankBoundIdentity_61 (K' := K.submoduleEqTop K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
    obtain ⟨U', hU', hDigits⟩ := modularFormCard.finrankBoundIdentity_61 (K' := K.submoduleEqTop K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
    rw [← hIccMembership, ← hDigits]
    apply ENNReal.ofReal_le_ofReal
    have hsub : U ⊆ U' := by
      intro w hw
      obtain ⟨O, rfl⟩ := (K.submoduleEqTop K').surjectiveFinrankBound_3 w
      exact (hU' O).2 (hW' O ((hU O).1 hw))
    unfold modularFormCard.wt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (logLeProdIdentity w).2.2.le
theorem iInfMonoLe {T T' : Set TorCondition} (h : T ⊆ T') : mvPolynomialEqSubtype T ≤ mvPolynomialEqSubtype T' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hW => ⟨fun O hO => hW O (h hO), le_rfl⟩
theorem unionLeAdd_3 (K : modularFormCard) [DecidableEq (FinitePlace K.F)]
    (W₁ W₂ : Finset (FinitePlace K.F)) : K.wt (W₁ ∪ W₂) ≤ K.wt W₁ + K.wt W₂ := by
  unfold modularFormCard.wt
  rw [← add_div]
  gcongr
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => (logLeProdIdentity w).2.2.le)

theorem unionLeAdd_2 (T T' : Set TorCondition) : mvPolynomialEqSubtype (T ∪ T') ≤ mvPolynomialEqSubtype T + mvPolynomialEqSubtype T' := by
  classical
  simp only [mvPolynomialEqSubtype]
  refine ENNReal.le_iInf_add_iInf fun K K' => ENNReal.le_iInf_add_iInf fun W W' =>
    ENNReal.le_iInf_add_iInf fun hW hW' => ?_
  obtain ⟨W₁, hW₁, e₁⟩ := modularFormCard.finrankBoundIdentity_61 (K' := K.submoduleEqTop K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
  obtain ⟨W₂, hW₂, e₂⟩ := modularFormCard.finrankBoundIdentity_61 (K' := K.submoduleEqTop K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
  have hcover : ∀ O ∈ T ∪ T', (K.submoduleEqTop K').finrankBound O ∈ W₁ ∪ W₂ := by
    rintro O (hO | hO)
    · exact Finset.mem_union_left _ ((hW₁ O).2 (hW O hO))
    · exact Finset.mem_union_right _ ((hW₂ O).2 (hW' O hO))
  refine le_trans (iInf_le_of_le (K.submoduleEqTop K') (iInf_le_of_le (W₁ ∪ W₂) (iInf_le _ hcover))) ?_
  rw [← e₁, ← e₂]
  exact (ENNReal.ofReal_le_ofReal (unionLeAdd_3 _ W₁ W₂)).trans ENNReal.ofReal_add_le
theorem emptyEqZero_6 : mvPolynomialEqSubtype ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (modularFormCard.gen (Fin.elim0 : Fin 0 → AlgebraicClosureCarrier))).trans ?_
  refine (iInf_le _ ∅).trans ?_
  refine (iInf_le _ (fun O h => h.elim)).trans ?_
  simp [modularFormCard.wt]
theorem topDistinct_5 {N : ℕ} (h : 0 < N) : mvPolynomialEqSubtype {O | O.v (N : AlgebraicClosureCarrier) ≠ 1} ≠ ⊤ := by
  let K : modularFormCard := modularFormCard.gen (fun _ : Fin 0 => (0 : AlgebraicClosureCarrier))
  have hN : (N : K.F) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace K.F => w (N : K.F)).Finite :=
    FinitePlace.hasFiniteMulSupport hN
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K.wt hfin.toFinset)) ?_
  refine iInf_le_of_le K (iInf_le_of_le hfin.toFinset (iInf_le_of_le ?_ le_rfl))
  intro O hO
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have hNMembership : O.v ((N : K.F) : AlgebraicClosureCarrier) < 1 := by
    have hle : O.v (N : AlgebraicClosureCarrier) ≤ 1 := O.1.valuation_le_one_iff _ |>.mpr (natCast_mem O.1 N)
    simpa using lt_of_le_of_ne hle hO
  have hlt : ¬ K.finrankBound O 1 ≤ K.finrankBound O (N : K.F) := by
    rw [K.resultantBound]
    simpa using hNMembership
  rw [map_one] at hlt
  exact (ne_of_lt (lt_of_not_ge hlt))

def TorCondition.subfieldInProof_2 (O : TorCondition) : Subfield AlgebraicClosureCarrier := (aMemE_2 O.1 O.subMemSubmodule O.primeIff.1 ((O.primeIff.2 _).2 dvd_rfl)).choose
theorem TorCondition.aMemSubfield (O : TorCondition) : (∀ a ∈ O.subfieldInProof_2, O.v a < 1 → O.v a ≤ O.v (O.subMemSubmodule : AlgebraicClosureCarrier)) ∧
    ∀ (χ : Polynomial AlgebraicClosureCarrier) a, χ.Monic → (∀ i, χ.coeff i ∈ O.subfieldInProof_2 ∧ χ.coeff i ∈ O.1) → χ.eval a = 0 →
      O.v (χ.derivative.eval a) = 1 → a ∈ O.subfieldInProof_2 :=
  (aMemE_2 O.1 O.subMemSubmodule O.primeIff.1 ((O.primeIff.2 _).2 dvd_rfl)).choose_spec
theorem mulMemO_3 {O : ValuationSubring AlgebraicClosureCarrier} {M N : ℕ} {c : AlgebraicClosureCarrier}
    (hM : (M : AlgebraicClosureCarrier) * c ∈ O) (h : M ∣ N) : (N : AlgebraicClosureCarrier) * c ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (M : AlgebraicClosureCarrier), mul_assoc]
  exact mul_mem (natCast_mem O k) hM

theorem cMemO_3 {O : ValuationSubring AlgebraicClosureCarrier} {N : ℕ} {c : AlgebraicClosureCarrier}
    (hc : (N : AlgebraicClosureCarrier) * c ∈ O) (hN : O.valuation (N : AlgebraicClosureCarrier) = 1) : c ∈ O := by
  rw [← O.valuation_le_one_iff] at hc ⊢
  rwa [map_mul, hN, one_mul] at hc

theorem valuationSubringPos {ι : Type} (s : Finset ι) (c : ι → AlgebraicClosureCarrier) :
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring AlgebraicClosureCarrier), ∀ i ∈ s, (N : AlgebraicClosureCarrier) * c i ∈ O := by
  choose f rEqZero hf using finitePlaceEqAlgebraMap
  exact ⟨∏ i ∈ s, f (c i), Finset.prod_pos fun i _ => rEqZero _, fun O i hi =>
    mulMemO_3 (hf (c i) O) (Finset.dvd_prod_of_mem (fun i => f (c i)) hi)⟩

theorem aMemSubfield_3 (a : AlgebraicClosureCarrier) : ∃ N : ℕ, 0 < N ∧ ∀ O : TorCondition, O.v (N : AlgebraicClosureCarrier) = 1 → a ∈ O.subfieldInProof_2 := by
  have hint : IsIntegral ℚ a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set χ : Polynomial AlgebraicClosureCarrier := (minpoly ℚ a).map (algebraMap ℚ AlgebraicClosureCarrier) with hχ
  set d : AlgebraicClosureCarrier := χ.derivative.eval a with hd
  have hd0Impl : d ≠ 0 := by
    rw [hd, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  obtain ⟨N₁, hN₁, h₁⟩ := valuationSubringPos χ.support χ.coeff
  obtain ⟨N₂, hN₂, h₂⟩ := finitePlaceEqAlgebraMap d
  obtain ⟨N₃, hN₃, h₃⟩ := finitePlaceEqAlgebraMap d⁻¹
  refine ⟨N₁ * N₂ * N₃, by positivity, fun O hO => ?_⟩
  have hc : ∀ i, χ.coeff i ∈ O.1 := by
    intro i
    by_cases hi : i ∈ χ.support
    · exact cMemO_3 (mulMemO_3 (h₁ O.1 i hi)
        (dvd_mul_of_dvd_left (dvd_mul_right N₁ N₂) N₃)) hO
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact O.1.zero_mem
  have aevalDerivative_7 : d ∈ O.1 := cMemO_3
    (mulMemO_3 (h₂ O.1) (dvd_mul_of_dvd_left (dvd_mul_left N₂ N₁) N₃)) hO
  have hLeIInfAddIInf : d⁻¹ ∈ O.1 := cMemO_3
    (mulMemO_3 (h₃ O.1) (dvd_mul_left N₃ _)) hO
  have hvImpl : O.v d = 1 := by
    apply le_antisymm ((O.1.valuation_le_one_iff d).2 aevalDerivative_7)
    calc _ = O.v d * O.v d⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hd0Impl, map_one]
      _ ≤ O.v d * 1 := by gcongr; exact (O.1.valuation_le_one_iff _).2 hLeIInfAddIInf
      _ = O.v d := mul_one _
  refine O.aMemSubfield.2 χ a ((minpoly.monic hint).map _) (fun i => ⟨?_, hc i⟩) ?_ hvImpl
  · rw [hχ, Polynomial.coeff_map, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  · rw [hχ, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ a

def subfieldToReal (a : AlgebraicClosureCarrier) : ℝ := (mvPolynomialEqSubtype {O | a ∉ O.subfieldInProof_2}).toReal
theorem subfieldNeTop (a : AlgebraicClosureCarrier) : mvPolynomialEqSubtype {O | a ∉ O.subfieldInProof_2} ≠ ⊤ := by
  obtain ⟨N, hN, hU⟩ := aMemSubfield_3 a
  refine ne_top_of_le_ne_top (topDistinct_5 hN) (iInfMonoLe ?_)
  intro O hO h1
  exact hO (hU O h1)

theorem eNNRealEqSubfield (a : AlgebraicClosureCarrier) : ENNReal.ofReal (subfieldToReal a) = mvPolynomialEqSubtype {O | a ∉ O.subfieldInProof_2} :=
  ENNReal.ofReal_toReal (subfieldNeTop a)
theorem sumBound_167 {ι : Type} (s : Finset ι) (T : ι → Set TorCondition) :
    mvPolynomialEqSubtype (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, mvPolynomialEqSubtype (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [emptyEqZero_6]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (unionLeAdd_2 _ _).trans (add_le_add le_rfl ih)

theorem subfieldLeENNReal {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) :
    mvPolynomialEqSubtype {O | ∃ i, x i ∉ O.subfieldInProof_2} ≤ ENNReal.ofReal (∑ i, subfieldToReal (x i)) := by
  have hsetImpl : {O : TorCondition | ∃ i, x i ∉ O.subfieldInProof_2} = ⋃ i ∈ (Finset.univ : Finset ι), {O : TorCondition | x i ∉ O.subfieldInProof_2} := by
    ext O
    simp
  calc mvPolynomialEqSubtype {O | ∃ i, x i ∉ O.subfieldInProof_2}
      ≤ ∑ i, mvPolynomialEqSubtype {O | x i ∉ O.subfieldInProof_2} := hsetImpl ▸ sumBound_167 _ _
    _ = ∑ i, ENNReal.ofReal (subfieldToReal (x i)) := by simp only [eNNRealEqSubfield]
    _ = ENNReal.ofReal (∑ i, subfieldToReal (x i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
theorem sumBound_115 {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) {a : AlgebraicClosureCarrier} (h : ∀ E : Subfield AlgebraicClosureCarrier, (∀ i, x i ∈ E) → a ∈ E) :
    subfieldToReal a ≤ ∑ i, subfieldToReal (x i) := by
  have hsub : {O : TorCondition | a ∉ O.subfieldInProof_2} ⊆ {O : TorCondition | ∃ i, x i ∉ O.subfieldInProof_2} := by
    intro O hO
    by_contra hNeInProof
    exact hO (h O.subfieldInProof_2 fun i => by
      by_contra hi
      exact hNeInProof ⟨i, hi⟩)
  have hle : ENNReal.ofReal (subfieldToReal a) ≤ ENNReal.ofReal (∑ i, subfieldToReal (x i)) := by
    rw [eNNRealEqSubfield]
    exact (iInfMonoLe hsub).trans (subfieldLeENNReal x)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).1 hle
theorem cBound_10 (K : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ K] : ∃ C, ∀ a ∈ K, subfieldToReal a ≤ C := by
  let b := Module.finBasis ℚ K
  refine ⟨∑ i, subfieldToReal (b i : AlgebraicClosureCarrier), fun a ha => sumBound_115 (fun i => (b i : AlgebraicClosureCarrier)) fun E hE => ?_⟩
  have key : a = ∑ i, ((b.repr ⟨a, ha⟩ i : ℚ) : AlgebraicClosureCarrier) * (b i : AlgebraicClosureCarrier) := by
    have h := congrArg (fun y : K => (y : AlgebraicClosureCarrier)) (b.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [key]
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hE i)
theorem logLeFinrank_3 {ι : Type} [Fintype ι] (x : ι → AlgebraicClosureCarrier) : Real.log |(discr (modularFormCard.gen x).F : ℝ)| ≤
    (finrank ℚ (modularFormCard.gen x).F : ℝ) ^ 3 * ∑ i, subfieldToReal (x i) := by
  classical
  have hx : ∀ (E : Subfield AlgebraicClosureCarrier), (∀ i, x i ∈ E) → ∀ a ∈ (modularFormCard.gen x).F, a ∈ E := fun E h a ha =>
    (IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by simp)).2 (Set.range_subset_iff.2 h) ha
  generalize modularFormCard.gen x = K at hx ⊢
  have D0Impl := Int.natAbs_ne_zero.2 (discr_ne_zero K.F)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (discr K.F).natAbs.primeFactors := ⟨_, rfl⟩
  have sp : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hs ▸ h)
  have m0 := Finset.prod_pos fun p h => (sp p h).pos
  have h1 := Int.natAbs_dvd_natAbs.2 (CountingFields.EvalDistinctExpSymCondition.mapDvdIdeal K.F _ m0 fun p hp h => Finset.dvd_prod_of_mem _
    (hs ▸ Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, D0Impl⟩))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero D0Impl)) (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos m0 _) h1))
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p h => Nat.cast_ne_zero.2 (sp p h).ne_zero, ← Finset.sum_coe_sort] at h2
  choose w y e1 e2 e3Impl using fun p : s => existsFinitePlace (F := K.F) (sp p p.2)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors (hs ▸ p.2)))
  have h3 := (finrankBoundEqENNReal K (Finset.univ.image w)).ge.trans ((iInfMonoLe fun O hO => by_contra fun e => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hO
    have a1 : O.v (y p) < 1 := not_le.1 fun l => (e2 p).not_ge (by
      simpa [hp] using (K.resultantBound O 1 (y p)).2 (by simpa using l))
    have a2 := O.aMemSubfield.1 _ (hx _ (fun i => not_not.1 fun h => e ⟨i, h⟩) _ (y p).2) a1
    rw [← K.finrankBoundIdentity_27 O, ← hp, e1] at a2
    exact (e3Impl p).not_ge (hp ▸ (K.resultantBound O (y p) (p : ℕ)).2 (by simpa using a2))).trans (subfieldLeENNReal x))
  replace h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).1 h3
  rw [modularFormCard.wt, div_le_iff₀ d0,
    Finset.sum_image fun p _ q _ e => Subtype.ext (by rw [← e1 p, ← e1 q, e])] at h3
  have h4 : ∑ p : s, Real.log (p : ℕ) ≤ ∑ p, prodIdentity_5 (w p) := Finset.sum_le_sum fun p _ =>
    (by rw [← e1 p]; exact (logLeProdIdentity (w p)).2.1.trans (logLeProdIdentity (w p)).1)
  refine h2.trans ((mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [subfieldToReal]; push_cast; ring


end
end ValuationHeightToolkit
