import P.SmallPlaneModels.PlaneModelReduction.AlgebraMapEqLog
import P.SmallPlaneModels.PlaneModelReduction.EvalRingHomNeZero
import P.SmallPlaneModels.PlaneModelReduction.EvalNeAeval
import P.SmallPlaneModels.PlaneModelReduction.ValueEqPolynomial
import P.SmallPlaneModels.PlaneModelReduction.LogLePow2
import P.SmallPlaneModels.PlaneModelReduction.PolynomialNeNatDegree
import P.SmallPlaneModels.PlaneModelReduction.AlgebraMapDivisibility
import P.SmallPlaneModels.PlaneModelReduction.AlgebraMapEqWithZero
import P.SmallPlaneModels.PlaneModelReduction.AevalToRingHom
import P.SmallPlaneModels.PlaneModelReduction.AbcStatementBound

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic.D

private theorem sizedInProof {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : SizedImpl P n Λ) (hΛ : Λ ≤ Λ') : SizedImpl P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem powLeLog (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have ha3Impl : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) ha3Impl 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have hn0Impl : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have logInProof_152 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have hLogNonneg : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have intermediateFieldIndepConditionMap : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [intermediateFieldIndepConditionMap]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have finrankInProof_24 : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem logLeAdd_24 (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have heImpl : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) heImpl
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem powBoundInProof_660 (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem valueNonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem valueEqZero_19 {K : Type} [Field K] [NumberField K] : AbcStatement.ht (0 : K) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_zero]

theorem abcStatementIdentity_3 (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : HasLargeHeight (MvPolynomial.map i G))
    (hH : ∀ m, AbcStatement.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (logMax_18 : ∀ finsuppAntidiagIffDegree, Real.log (max 1 (house ((G₀.coeff finsuppAntidiagIffDegree : 𝓞 K) : K))) ≤ L) :
    ∃ (M : ModelInProof K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω)
        (C : MvPolynomialPolynomialConstBallData Ω)
      (y : Ω) (g : ℕ), M.FilterCondition i C y ∧ C.PlaceExpCondition ∧ 2 ≤ g ∧ Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, valueImpl (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, hsmoothInProof⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hfdefImpl
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with hArgIdentity
  have hFeqImpl : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [hArgIdentity, hfdefImpl, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have hFirrImpl : Irreducible F := by
    rw [hFeqImpl]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have hMvPolynomialEqMapMul : MvPolynomial.aeval ![x, y] F = 0 := by rw [hFeqImpl, map_mul, hxy, mul_zero]
  have hasLargeHeightMvPolynomial : HasLargeHeight (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨hFirrImpl, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, hMvPolynomialEqMapMul, hg2, hsmoothInProof⟩
  have hNpos : 0 < (polynomialInProof_6 G₀).natDegree := by
    have h := natDegreePos_2 hasLargeHeightMvPolynomial
    rwa [mvPolynomialEqMapRingHom, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have nonnegativeGt : (polynomialInProof_6 F).natDegree = (polynomialInProof_6 G₀).natDegree := by
    rw [hArgIdentity, mvPolynomialEqMapRingHom, natDegree_map_eq_of_injective hfK]
  have hValueNonneg : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have hNatDegreeBound_2 : (polynomialInProof_6 G₀).natDegree ≤ δ := (natDegreeLeTotalDegree G₀).trans hValueNonneg
  have hδ1 : 1 ≤ δ := hNpos.trans_le hNatDegreeBound_2
  have hH0 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, valueEqZero_19] at h
  obtain ⟨e, he, hlead, hsep⟩ := evalNeAeval G₀ i δ hValueNonneg hFirrImpl hNpos
  obtain ⟨C, hCt, connectedComponentInInProof_2⟩ := isAdmissibleEqRange F x y (e : AlgebraicNumbers) hx hgen hMvPolynomialEqMapMul hFirrImpl
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap AlgebraicNumbers Ω) e]
    exact isAlgebraic_algebraMap _
  have hMapNatCastIdentity_2 : C.t = (x - (e : Ω))⁻¹ := by rw [hCt, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [hMapNatCastIdentity_2]; exact mul_inv_cancel₀ hxe
  set g := polynomialNatDegree δ (e : 𝓞 K) G₀ with hgdef
  have hmonImpl : g.Monic := monicInProof_11 δ _ G₀
  have hCoeffLeN : g.natDegree = (polynomialInProof_6 G₀).natDegree := natDegreeEqPolynomial_3 δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := coeffLeNatDegree_3 _ hValueNonneg
  have hsize := logLePow_28 G₀ hValueNonneg hL logMax_18 he
  set algebraMapAlgebraicNumbers_7 : K →+* Ω := (algebraMap AlgebraicNumbers Ω).comp i with hφ
  have hLeadingCoeffNeLeadingCoeffNeZero : (polynomialInProof_6 G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt hNpos)
  have hLeadingCoeffIdentity_2 : (polynomialInProof_6 G₀).leadingCoeff.eval₂ (algebraMapAlgebraicNumbers_7.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((polynomialInProof_6 G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have hLeadingCoeffDistinct_2 : (polynomialInProof_6 G₀).leadingCoeff.eval₂ (algebraMapAlgebraicNumbers_7.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [hLeadingCoeffIdentity_2]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr hLeadingCoeffNeLeadingCoeffNeZero, h⟩
  set a : Ω := (polynomialInProof_6 G₀).leadingCoeff.eval₂ (algebraMapAlgebraicNumbers_7.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with hAEqAdd_2
  have ha0 : a ≠ 0 := mul_ne_zero hLeadingCoeffDistinct_2 (pow_ne_zero _ (by rw [hMapNatCastIdentity_2]; exact inv_ne_zero hxe))
  have hax : a ∈ AlgebraicNumbers⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [hLeadingCoeffIdentity_2]; exact algebra_adjoin_le_adjoin AlgebraicNumbers {x} (aeval_mem_adjoin_singleton AlgebraicNumbers x)
    · rw [hMapNatCastIdentity_2]; exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers x)
          (IntermediateField.natCast_mem _ e))
  have logHeightLeFinrank : MvPolynomial.eval₂ (algebraMapAlgebraicNumbers_7.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (algebraMapAlgebraicNumbers_7.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, hArgIdentity, MvPolynomial.eval₂_map]; rfl
    rw [← h, hMvPolynomialEqMapMul]
  have hvalImpl : valueImpl algebraMapAlgebraicNumbers_7 C.t (a * y) g = 0 := by
    rw [valueEqPolynomial algebraMapAlgebraicNumbers_7 G₀ hValueNonneg hNpos e x y C.t htx, logHeightLeFinrank, mul_zero]
  have hadj : AlgebraicNumbers⟮C.t, a * y⟯ = ⊤ := by
    have h := algebraicNumbersEqTop x y a (e : AlgebraicNumbers) hgen ha0 hax
    rwa [← hCt] at h
  have htrImpl : Function.Injective (aeval C.t : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (algebraMapAlgebraicNumbers_7.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hfdefImpl, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact hvalImpl
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.transcendentalEqFinrank := by
    rw [natDegree_map_eq_of_injective hfK, hCoeffLeN, connectedComponentInInProof_2, nonnegativeGt]
  have hMapRingHomIdentity_3 := aevalToRingHom C (g.map (mapRingHom f)) (hmonImpl.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at hMapRingHomIdentity_3
  obtain ⟨realInProof_47, finrankInProof_24, h1, h2, h3⟩ := powLeLog δ hδ1 L hL
  obtain ⟨B, Δ, hrootsInProof_8, hΔ, hDerivationDim, hNatDegreeEqBy_2⟩ := polynomialNeNatDegree g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) realInProof_47 hmonImpl
    (by rw [hCoeffLeN]; exact hNpos) (by rw [hCoeffLeN]; exact hNatDegreeBound_2) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), htrImpl.comp hfK, hMapRingHomIdentity_3⟩
  obtain ⟨R, hMapRingHom_8, toExtInProof_20, hMapRingHom_7⟩ := algebraMapDivisibility Δ (2 * δ ^ 3) _ finrankInProof_24 hΔ hNatDegreeEqBy_2
  have hLe_108 : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hSizedEqBy : SizedImpl g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [hCoeffLeN]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [hCoeffLeN]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, hmonImpl, by rw [hCoeffLeN]; exact hNatDegreeBound_2, hw, hrootsInProof_8, hΔ, hMapRingHom_8, toExtInProof_20,
    ⟨hSizedEqBy, sizedInProof hDerivationDim h2, sizedInProof hNatDegreeEqBy_2 h2, sizedInProof hMapRingHom_7 h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨hvalImpl, hadj, connectedComponentInInProof_2.trans (nonnegativeGt.trans hCoeffLeN.symm)⟩,
        ?_, hg2, hsmoothInProof, ?_⟩
  ·
    intro v hvImpl
    have hv' : v.1 (x - algebraMap AlgebraicNumbers Ω e) < 1 := by
      rw [hCt, map_inv₀] at hvImpl; exact (one_lt_inv_iff₀.mp hvImpl).2
    have hLeadingCoeffDistinct : (polynomialInProof_6 F).leadingCoeff.eval (e : AlgebraicNumbers) ≠ 0 := by
      rw [hArgIdentity, mvPolynomialEqMapRingHom, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have hEvalRingHomEqBy : ((polynomialInProof_6 F).map (evalRingHom (e : AlgebraicNumbers))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [hArgIdentity, mvPolynomialEqMapRingHom, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hfdefImpl]
    have h := algebraMapEqWithZero F x y (e : AlgebraicNumbers) hgen hMvPolynomialEqMapMul hLeadingCoeffDistinct hEvalRingHomEqBy v hv'
    rw [hCt, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have hptImpl := abcStatementBound_2 G δ H hδ hH P hP (evalRingHomNeZero hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : AbcStatement.ht (P 0) ≤ 2 * δ + 2 := by
        have h := abcStatementBound_5 e (0 : K)
        rw [inv_zero, add_zero, valueEqZero_19, zero_add] at h
        rw [hPe]; linarith [logLeAdd_24 e δ he]
      exact hptImpl.trans (powBoundInProof_660 δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (polynomialInProof_6 G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have hMvPolynomialIdentity_10 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show valueImpl (RingHom.id K) _ _ g = 0
        rw [valueEqPolynomial (RingHom.id K)        G₀ hValueNonneg hNpos e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            hMvPolynomialIdentity_10, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : AbcStatement.ht (P 0) ≤ AbcStatement.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := abcStatementBound_5 e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [logLeAdd_24 e δ he]
        have hA : 1 ≤ H + 1 + AbcStatement.ht (P 0 - e)⁻¹ := by linarith [valueNonneg_2 (P 0 - e)⁻¹]
        calc AbcStatement.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + AbcStatement.ht (P 0)) := hptImpl
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + AbcStatement.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := powBoundInProof_660 δ hA le_rfl

end ExplicitBounds.PlaneModelReduction
