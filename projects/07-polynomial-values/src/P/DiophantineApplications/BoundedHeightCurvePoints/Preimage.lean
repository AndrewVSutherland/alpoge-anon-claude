module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticConditionCondition
public import P.DiophantineApplications.BoundedHeightCurvePoints.IrreducibleOfMap
public import P.DiophantineApplications.CurveFunctionFields.Basis
public import P.DiophantineApplications.CurveFunctionFields.HclosedIntermediateField
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticCondition2
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.FieldTheory.RatFunc.Valuation

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial IntermediateField

namespace EvalRingHomCondition

theorem algebraMapEqAeval_33 (g : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) g = aeval (RatFunc.X : RatFunc ℚ) g := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem ratFuncEqTop_4 : ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  have h : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ := fun g => by
    rw [algebraMapEqAeval_33]
    exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ _)
  rw [← RatFunc.num_div_denom f]
  exact div_mem (h _) (h _)

theorem transcendentalRatFunc : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  convert RatFunc.transcendental_X (K := ℚ)
  exact Subsingleton.elim _ _

theorem ratFuncEqOne : ∃ δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ), δ RatFunc.X = 1 := by
  have : FiniteDimensional ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ (RatFunc ℚ) :=
    Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.mpr ratFuncEqTop_4)
  have htrImpl := CurveFunctionFields.IdealMvPolynomialCondition_26.trdegEqOne_2 (F := ℚ) RatFunc.X transcendentalRatFunc
  obtain ⟨b, hb⟩ := CurveFunctionFields.CharZeroTranscendentalCondition_5.submoduleEqLinearMap htrImpl RatFunc.X transcendentalRatFunc
  refine ⟨(b.coord ()).compDer (KaehlerDifferential.D ℚ (RatFunc ℚ)), ?_⟩
  simp [← hb]

variable {δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)}

theorem algebraMapIdentity_169 (hδ : δ RatFunc.X = 1) (g : ℚ[X]) :
    δ (algebraMap ℚ[X] (RatFunc ℚ) g) = algebraMap ℚ[X] (RatFunc ℚ) (derivative g) := by
  rw [algebraMapEqAeval_33, Derivation.map_aeval, hδ, smul_eq_mul, mul_one, algebraMapEqAeval_33]

theorem hcoordHderivMem (hδ : δ RatFunc.X = 1) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) {f : RatFunc ℚ} (hf : f ∈ O) : δ f ∈ O := by
  set N := algebraMap ℚ[X] (RatFunc ℚ) f.num
  set D := algebraMap ℚ[X] (RatFunc ℚ) f.denom
  have hD0 : D ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
  have transcendentalZMod : N / D = f := RatFunc.num_div_denom f
  have hHahnSeriesIdentity_2 : D⁻¹ ∈ O := by
    by_contra h
    have hlt : O.valuation D < 1 := by
      have h1 : 1 < O.valuation D⁻¹ := by rw [← not_le, O.valuation_le_one_iff]; exact h
      rwa [O.valuation.one_lt_val_iff (inv_ne_zero hD0), inv_inv] at h1
    have hN : O.valuation N < 1 := by
      have hf1 : O.valuation f ≤ 1 := (O.valuation_le_one_iff f).mpr hf
      have : N = f * D := by rw [← transcendentalZMod]; field_simp
      rw [this, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hf1) hlt
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
    have h1 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hab
    rw [map_add, map_mul, map_mul, map_one] at h1
    have hlt1 : O.valuation (algebraMap ℚ[X] (RatFunc ℚ) a * N + algebraMap ℚ[X] (RatFunc ℚ) b * D) < 1 := by
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO a))) hN
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO b))) hlt
    rw [h1, map_one] at hlt1
    exact lt_irrefl _ hlt1
  rw [← transcendentalZMod, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, algebraMapIdentity_169 hδ,
    algebraMapIdentity_169 hδ]
  exact O.toSubring.mul_mem (O.toSubring.pow_mem hHahnSeriesIdentity_2 2)
    (O.toSubring.sub_mem (O.toSubring.mul_mem (hO _) (hO _)) (O.toSubring.mul_mem (hO _) (hO _)))

theorem aevalEqPolynomial_3 {F : RatFunc ℚ}
    (hF : ∀ O : ValuationSubring (RatFunc ℚ), (∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) → F ∈ O) :
    ∃ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g = F := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc ℚ) F fun v => ?_
  refine (Valuation.mem_valuationSubring_iff _ _).mp (hF _ fun g => ?_)
  rw [Valuation.mem_valuationSubring_iff, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one g

theorem algebraMapMemO_10 (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ O := by
  have h : algebraMap ℚ (RatFunc ℚ) = (algebraMap ℚ[X] (RatFunc ℚ)).comp C := Subsingleton.elim _ _
  rw [h]
  exact hO _

open Classical in
def valuationSubringRatFunc_3 : ValuationSubring (RatFunc ℚ) := (RatFunc.inftyValuation ℚ).valuationSubring

open Classical in
theorem ratFuncIff_2 (f : RatFunc ℚ) : f ∈ valuationSubringRatFunc_3 ↔ RatFunc.inftyValuation ℚ f ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ _

open Classical in
theorem algebraMapMembership_45 {g : ℚ[X]} (hg : g ≠ 0) : (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ ∈ valuationSubringRatFunc_3 := by
  rw [ratFuncIff_2, map_inv₀, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ hg]
  rw [← WithZero.exp_neg, WithZero.exp_le_one_iff]
  simp

theorem ratFuncNotMem : (RatFunc.X : RatFunc ℚ) ∉ valuationSubringRatFunc_3 := by
  classical
  rw [ratFuncIff_2, RatFunc.inftyValuation.X, WithZero.exp_le_one_iff]
  simp

theorem oneLtValuation_9 : 1 < valuationSubringRatFunc_3.valuation (RatFunc.X : RatFunc ℚ) := by
  rw [← not_le, valuationSubringRatFunc_3.valuation_le_one_iff]
  exact ratFuncNotMem

theorem valuationLtOne_148 {g : ℚ[X]} (hg : g ≠ 0) :
    ¬ valuationSubringRatFunc_3.valuation (algebraMap ℚ[X] (RatFunc ℚ) g) < 1 := by
  have h0 : algebraMap ℚ[X] (RatFunc ℚ) g ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hg
  intro h
  have h1 : 1 < valuationSubringRatFunc_3.valuation (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ := by
    rwa [valuationSubringRatFunc_3.valuation.one_lt_val_iff (inv_ne_zero h0), inv_inv]
  rw [← not_le, valuationSubringRatFunc_3.valuation_le_one_iff] at h1
  exact h1 (algebraMapMembership_45 hg)

theorem algebraMapMembership_29 (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ valuationSubringRatFunc_3 := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have h : algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c := Subsingleton.elim (algebraMap ℚ (RatFunc ℚ))
    (RatFunc.C : ℚ →+* RatFunc ℚ) ▸ rfl
  rw [h, ratFuncIff_2, RatFunc.inftyValuation.C _ hc0]

theorem valuationLtOne_187 (hδ : δ RatFunc.X = 1) {f : RatFunc ℚ} (hf : f ∈ valuationSubringRatFunc_3) :
    valuationSubringRatFunc_3.valuation (δ f) < 1 := by
  rcases eq_or_ne f 0 with rfl | rEqZero
  · simp
  have hc := algebraMapMembership_29
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero rEqZero
  have differentiableOnEqExp : RatFunc.X * δ f / f ∈ valuationSubringRatFunc_3 := by
    have hsplit : f = aeval RatFunc.X f.num / aeval RatFunc.X f.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [algebraMapEqAeval_33, algebraMapEqAeval_33]
    have hP : aeval (RatFunc.X : RatFunc ℚ) f.num ≠ 0 := by
      rw [← algebraMapEqAeval_33]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hnum
    have hQ : aeval (RatFunc.X : RatFunc ℚ) f.denom ≠ 0 := by
      rw [← algebraMapEqAeval_33]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
    have heq : RatFunc.X * δ (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) /
        (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) = RatFunc.X * δ (aeval RatFunc.X f.num) /
          aeval RatFunc.X f.num - RatFunc.X * δ (aeval RatFunc.X f.denom) / aeval RatFunc.X f.denom := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [hsplit, heq]
    exact valuationSubringRatFunc_3.toSubring.sub_mem
      (CurveFunctionFields.ArithmeticCondition_277.aevalMemO_2 valuationSubringRatFunc_3 hc δ hδ oneLtValuation_9 hnum)
      (CurveFunctionFields.ArithmeticCondition_277.aevalMemO_2 valuationSubringRatFunc_3 hc δ hδ oneLtValuation_9 f.denom_ne_zero)
  have hClosedBallMembership : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have heq : δ f = (RatFunc.X * δ f / f) * f * RatFunc.X⁻¹ := by field_simp
  have hAlgebraMapIdentity_42 : valuationSubringRatFunc_3.valuation (RatFunc.X : RatFunc ℚ)⁻¹ < 1 :=
    (valuationSubringRatFunc_3.valuation.one_lt_val_iff hClosedBallMembership).mp oneLtValuation_9
  rw [heq, map_mul, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hAlgebraMapIdentity_42
  exact mul_le_one' ((valuationSubringRatFunc_3.valuation_le_one_iff _).mpr differentiableOnEqExp) ((valuationSubringRatFunc_3.valuation_le_one_iff _).mpr hf)

section Embedding
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem aevalEqAlgebraMap_11 {t : F} (ht : Transcendental k t) {p : k[X]} (hp : 0 < p.natDegree) :
    ∃ σ : k⟮t⟯ →+* RatFunc k, ∀ g : k[X], σ (aeval (AdjoinSimple.gen k t) g) =
      algebraMap k[X] (RatFunc k) (eval₂RingHom (algebraMap k k[X]) p g) := by
  let φ : k[X] →+* RatFunc k := (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p)
  have hφ : Function.Injective φ := by
    refine (RatFunc.algebraMap_injective k).comp fun a b hab => ?_
    rw [← sub_eq_zero]
    have h : (a - b).comp p = 0 := by
      rw [comp, ← algebraMap_eq]
      simpa [sub_eq_zero] using hab
    rcases comp_eq_zero_iff.mp h with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hle : nonZeroDivisors k[X] ≤ (nonZeroDivisors (RatFunc k)).comap φ := fun g hg => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff φ hφ).mpr (nonZeroDivisors.ne_zero hg)
  refine ⟨(RatFunc.liftRingHom φ hle).comp (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv.toRingHom,
    fun g => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap, φ]

theorem injectiveEqTrace (G : k[X][X]) {t y : F} (hM : Corollaries.Curves.IsModel G t y) {p q : k[X]}
    (hp : 0 < p.natDegree) (hpq : G.eval₂ (eval₂RingHom (algebraMap k k[X]) p) q = 0) :
    ∃ ι : F →+* RatFunc k, ι t = algebraMap k[X] (RatFunc k) p := by
  set E := k⟮t⟯
  obtain ⟨σ, hσ⟩ := aevalEqAlgebraMap_11 hM.transcendental hp
  let ψ : k[X] →+* E := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hψ : (algebraMap E F).comp ψ = (aeval t : k[X] →ₐ[k] F).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have injectiveInProof_269 : Function.Injective ψ := by
    intro a b hab
    have h := congrArg (algebraMap E F) hab
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at h
    exact (transcendental_iff_injective.mp hM.transcendental) h
  have hAevalIdentity_143 : aeval y (G.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hψ]
    exact hM.root
  have hn : 0 < Module.finrank E F := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional E F := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral E y := IsIntegral.of_finite E y
  obtain ⟨r, hr⟩ := minpoly.dvd E y hAevalIdentity_143
  have htop : E⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have hdegImpl : (minpoly E y).natDegree = G.natDegree := by
    rw [← adjoin.finrank hyi, htop, finrank_top', hM.natDegree_eq]
  have hNatDegreeIdentity_56 : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective injectiveInProof_269 G
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at hNatDegreeIdentity_56
    exact absurd hNatDegreeIdentity_56.symm hM.natDegree_pos.ne'
  have hReflectEqNatDegreeReflectLe : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, hNatDegreeIdentity_56, hdegImpl] at h
    omega
  have hrc : r.coeff 0 ≠ 0 := fun h => hr0 (by rw [eq_C_of_natDegree_eq_zero hReflectEqNatDegreeReflectLe, h, C_0])
  let _ : Algebra E (RatFunc k) := σ.toAlgebra
  have hAlgebraMapIdentity_55 : σ.comp ψ = (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p) :=
    RingHom.ext fun g => hσ g
  have oneLeExpExp : aeval (algebraMap k[X] (RatFunc k) q) (minpoly E y) = 0 := by
    have h1 : aeval (algebraMap k[X] (RatFunc k) q) (G.map ψ) = 0 := by
      rw [aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra, hAlgebraMapIdentity_55, ← hom_eval₂, hpq, map_zero]
    rw [hr, eq_C_of_natDegree_eq_zero hReflectEqNatDegreeReflectLe, map_mul, aeval_C, mul_eq_zero] at h1
    rcases h1 with h | h
    · exact h
    · exact absurd ((map_eq_zero_iff _ (algebraMap E (RatFunc k)).injective).mp h) hrc
  have hmem : algebraMap k[X] (RatFunc k) q ∈ (minpoly E y).aroots (RatFunc k) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hyi, oneLeExpExp⟩
  let τ : E⟮y⟯ →ₐ[E] RatFunc k := (algHomAdjoinIntegralEquiv E hyi).symm ⟨_, hmem⟩
  let ι : F →ₐ[E] RatFunc k := τ.comp ((equivOfEq htop).symm.toAlgHom.comp topEquiv.symm.toAlgHom)
  refine ⟨ι.toRingHom, ?_⟩
  change ι t = _
  rw [← AdjoinSimple.algebraMap_gen k t, ι.commutes, RingHom.algebraMap_toAlgebra]
  have h := hσ X
  rw [aeval_X] at h
  rw [h, coe_eval₂RingHom, eval₂_X]

end Embedding

variable {K : Type} [Field K] [Algebra ℚ K]

theorem algebraMapIdentity_199 (c : ℚ) (y : RatFunc ℚ) : c • y = algebraMap ℚ (RatFunc ℚ) c * y := by
  rw [RatFunc.smul_eq_C_mul]
  congr 1
  exact congrArg (· c) (Subsingleton.elim (RatFunc.C : ℚ →+* RatFunc ℚ) _)

theorem isScalarTowerImpl (ι : K →ₐ[ℚ] RatFunc ℚ) :
    letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
    IsScalarTower ℚ K (RatFunc ℚ) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  refine ⟨fun c a x => ?_⟩
  rw [algebraMapIdentity_199, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
    mul_assoc]
  congr 1
  exact ι.commutes c

def preimageImpl (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) : Ω[K⁄ℚ] →ₗ[ℚ] RatFunc ℚ :=
  letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K (RatFunc ℚ) := isScalarTowerImpl ι
  (Derivation.liftKaehlerDifferential (δ.compAlgebraMap K)).restrictScalars ℚ

theorem preimageEqMul (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (a u : K) :
    preimageImpl ι δ (a • KaehlerDifferential.D ℚ K u) = ι a * δ (ι u) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (RatFunc ℚ) := isScalarTowerImpl ι
  simp [preimageImpl, Algebra.smul_def]
  rfl

theorem coeffConditionMemSubtype (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ))
    (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (S : Submodule ℚ (RatFunc ℚ))
    (hS : ∀ a ∈ O, ∀ u ∈ O, a * δ u ∈ S) {s : Ω[K⁄ℚ]} (hs : s ∈ Corollaries.Curves.regularDifferentials ℚ K) :
    preimageImpl ι δ s ∈ S := by
  unfold Corollaries.Curves.regularDifferentials at hs
  rw [Submodule.mem_iInf] at hs
  have h := hs (O.comap (ι : K →+* RatFunc ℚ))
  rw [Submodule.mem_iInf] at h
  have h' := h fun c => by
    rw [ValuationSubring.mem_comap]
    simpa using hO c
  clear h hs
  induction h' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [preimageEqMul]
    exact hS _ (ValuationSubring.mem_comap.mp hc) _ (ValuationSubring.mem_comap.mp hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smul]; exact S.smul_mem c hx

def submoduleRatFunc_4 (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := O
  add_mem' := O.add_mem _ _
  zero_mem' := O.zero_mem
  smul_mem' c x hx := by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO c) hx

def submoduleRatFunc_5 (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := {x | O.valuation x < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Algebra.smul_def, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO c))) hx

theorem valuationIff_67 (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (x : RatFunc ℚ) :
    x ∈ submoduleRatFunc_5 O hO ↔ O.valuation x < 1 := Iff.rfl

theorem corollariesEqZero_6 (hK : Corollaries.Curves.IsCurveFunctionField ℚ K) (ι : K →ₐ[ℚ] RatFunc ℚ) {t : K} (ht : Transcendental ℚ t)
    {p : ℚ[X]} (hp : 0 < p.natDegree) (hι : ι t = algebraMap ℚ[X] (RatFunc ℚ) p) :
    Corollaries.Curves.functionFieldGenus ℚ K = 0 := by
  obtain ⟨δ, hδ⟩ := ratFuncEqOne
  obtain ⟨⟨t', ht', hfin⟩, -⟩ := hK
  have htrImpl := CurveFunctionFields.IdealMvPolynomialCondition_26.trdegEqOne_2 t' ht'
  obtain ⟨b, hb⟩ := CurveFunctionFields.CharZeroTranscendentalCondition_5.submoduleEqLinearMap htrImpl t ht
  unfold Corollaries.Curves.functionFieldGenus
  by_contra hNeInProof
  have hbot : Corollaries.Curves.regularDifferentials ℚ K ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hNeInProof
    exact hNeInProof rfl
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hsum : s = b.repr s () • KaehlerDifferential.D ℚ K t := by
    conv_lhs => rw [← b.sum_repr s]
    simp [hb]
  obtain ⟨c, hsum⟩ : ∃ c : K, s = c • KaehlerDifferential.D ℚ K t := ⟨_, hsum⟩
  have hc0 : c ≠ 0 := fun h => hs0 (by rw [hsum, h, zero_smul])
  have hF : preimageImpl ι δ s = ι c * algebraMap ℚ[X] (RatFunc ℚ) (derivative p) := by
    rw [hsum, preimageEqMul, hι, algebraMapIdentity_169 hδ]
  obtain ⟨g, hg⟩ := aevalEqPolynomial_3 (F := preimageImpl ι δ s) fun O hO =>
    coeffConditionMemSubtype ι δ O (algebraMapMemO_10 O hO) (submoduleRatFunc_4 O (algebraMapMemO_10 O hO))
      (fun a ha u hu => O.mul_mem _ _ ha (hcoordHderivMem hδ O hO hu)) hs
  have hinf : preimageImpl ι δ s ∈ submoduleRatFunc_5 valuationSubringRatFunc_3 (algebraMapMembership_29) :=
    coeffConditionMemSubtype ι δ valuationSubringRatFunc_3 algebraMapMembership_29 _ (fun a ha u hu => by
      rw [valuationIff_67, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((valuationSubringRatFunc_3.valuation_le_one_iff _).mpr ha))
        (valuationLtOne_187 hδ hu)) hs
  have hg0 : g = 0 := by
    by_contra hg0
    rw [valuationIff_67, ← hg] at hinf
    exact valuationLtOne_148 hg0 hinf
  rw [hg0, map_zero, eq_comm, hF, mul_eq_zero] at hg
  rcases hg with h | h
  · exact hc0 ((map_eq_zero_iff ι ι.toRingHom.injective).mp h)
  · have h' : derivative p = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h
    exact hp.ne' (Polynomial.derivative_eq_zero.mp h')

theorem natDegreeEqZero_3 {G : ℚ[X][X]} (hG : Irreducible G) (hG0Impl : 0 < G.natDegree) {c : ℚ} {q : ℚ[X]}
    (hpq : G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) (C c)) q = 0) : q.natDegree = 0 := by
  by_contra hq
  have hcomp : eval₂RingHom (algebraMap ℚ ℚ[X]) (C c) = C.comp (evalRingHom c) := by
    refine RingHom.ext fun g => ?_
    simp only [coe_eval₂RingHom, RingHom.comp_apply, coe_evalRingHom, algebraMap_eq]
    exact eval₂_at_apply C c
  rw [hcomp, ← eval₂_map, ← comp] at hpq
  have hmapImpl : G.map (evalRingHom c) = 0 := by
    rcases comp_eq_zero_iff.mp hpq with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      exact absurd this hq
  have hdvd : C (X - C c) ∣ G := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => dvd_iff_isRoot.mpr ?_
    have h := congrArg (coeff · i) hmapImpl
    simpa using h
  obtain ⟨H, hH⟩ := hdvd
  rcases hG.isUnit_or_isUnit hH with h | h
  · have h' := natDegree_eq_zero_of_isUnit (isUnit_C.mp h)
    rw [natDegree_X_sub_C] at h'
    exact one_ne_zero h'
  · have h' := natDegree_mul_le (p := C (X - C c)) (q := H)
    rw [← hH, natDegree_C, natDegree_eq_zero_of_isUnit h] at h'
    omega

end EvalRingHomCondition

open EvalRingHomCondition in
theorem natDegreePosOfNeZero : EvalRingHomCondition := by
  intro G g p q hG ⟨K, _, _, t, y, hM, hK, hgen⟩ hg hpq
  have hp : p.natDegree = 0 := by
    by_contra hp
    obtain ⟨ι, hι⟩ := injectiveEqTrace G hM (Nat.pos_of_ne_zero hp) hpq
    have h0 := corollariesEqZero_6 hK ι.toRatAlgHom hM.transcendental (Nat.pos_of_ne_zero hp) hι
    omega
  refine ⟨hp, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hp] at hpq
  exact natDegreeEqZero_3 (irreducibleOfMap G hG) hM.natDegree_pos hpq

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
