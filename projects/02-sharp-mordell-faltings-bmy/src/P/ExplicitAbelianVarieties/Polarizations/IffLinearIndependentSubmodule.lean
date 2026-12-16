import P.ExplicitAbelianVarieties.GoodReduction.LogHeightLeCard
import P.ExplicitAbelianVarieties.GoodReduction.IsAdmissible
import P.ExplicitAbelianVarieties.GoodReduction.IsAlgebraicEvalIdentity
import P.ExplicitAbelianVarieties.GoodReduction.ExistsIsThetaCastSmulEqNsmul

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module NumberField Height

theorem vMemSubmodule (e : algebraicClosureInProof →+* ℂ) {ι : Type} {v : ι → algebraicClosureInProof} {S : Set (ι →
    algebraicClosureInProof)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span algebraicClosureInProof S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap algebraicClosureInProof ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → algebraicClosureInProof) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span algebraicClosureInProof S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      exact fun c => h.elim fun y q =>
        q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem encEqA {K : Type} [Field K] [NumberField K] (i : K →+* algebraicClosureInProof) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) :
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H :=
    hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mulHeightLePow (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, memPowIdealOfVarsIff, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_,
    natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (memPowIdealOfVarsIff.trans hx) ((normLeMulHeight_2 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (memPowIdealOfVarsIff.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem WittVectorMvPolynomialCondition.gEqZero_3 {g N M r : ℕ} {Ω} {F : FinInProof (Fin g) →
    ℂ} (hF : WittVectorMvPolynomialCondition N Ω r F) (h : IsSymmPosDefCondition Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : FactorialCarrier (Fin g) (N * M),
      F (nNeValuation M (valuationInteger l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.evalNeZero_3 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := valuationIntegerIdentity_2 (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show valuationInteger (0 : FactorialCarrier (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (nNeValuation M (valuationInteger a))
  rw [z, expDifferentiable, show nNeValuation M (valuationInteger a) + _ = nNeValuation M l by
    rw [hq, nNeValuation, nNeValuation, addIdentity_14, explicitBoundsEq, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : intermediateFieldAlgebraicClosure_2} {A : OverSpecGrpData K} {e : algebraicClosureInProof →+* ℂ} {g k : ℕ}
    {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (AdditiveOverSpecCarrier A (e.comp (algebraMap K algebraicClosureInProof))) (subgroupRingAut_2 (e '' K))}

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.expKer (c : F.ChartMvPolynomialChartAtSourceData X) : ValuationSubringRegularOnCondition F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have powEqU (m : ComplexCarrier g → ℤ) :
      explicitBounds_3 X.Ω (explicitBounds_2 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, explicitBounds_3]
    rfl
  refine ⟨X.pNeEval, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (powEqU (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (powEqU m)).symm.trans
      ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.actionIdentity_2 (c : F.ChartMvPolynomialChartAtSourceData X) {σ : subgroupRingAut_2 (e '' K)}
    {γ : explicitBoundsDimCondition K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : AlgebraMapCarrier_2 A) :
    X.action σ (AdditiveOverSpecCarrier.toFunAdditive A e rfl P) = AdditiveOverSpecCarrier.toFunAdditive A e rfl (γ • P) := by
  refine AdditiveOverSpecCarrier.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (specInProof_5 e) P.specInProof_2) =
    CategoryTheory.CategoryStruct.comp (specInProof_5 e)
      (CategoryTheory.CategoryStruct.comp (specInProof_5 (γ.1 : algebraicClosureInProof →+* algebraicClosureInProof))
        P.specInProof_2)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : algebraicClosureInProof →+* algebraicClosureInProof) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext
    fun z => (h z).symm]

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.isLocalRingIdentity (c : F.ChartMvPolynomialChartAtSourceData X) {ψ} (h : ∀ σ,
    X.ComplexCondition_3 σ ψ ψ) {x} (hx : X.map x = 0) {z : algebraicClosureInProof}
    (hz : e z = ψ (4 • x)) (s : explicitBoundsDimCondition K) (fix : ∀ P : AlgebraMapCarrier_2 A, 4 ^ 2 • P = 0 →
      s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := existsRingAut e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.distBound_37 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by
    rw [← map_nsmul, o, hx])
  let τ : subgroupRingAut_2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.actionIdentity_2 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem algebraMapAlgebraicNumbers_2 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K,
    PrimeAlgebraicNumbersCondition_2 n z)
    (good : ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), n < E.p →
      RangePointsCondition A w) {z : algebraicClosureInProof}
    (h : ∀ s : explicitBoundsDimCondition K, (∀ P : AlgebraMapCarrier_2 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) :
      PrimeAlgebraicNumbersCondition_2 n z := by
  intro p _ ι γ lt fr
  let E : SubalgebraValuationCondition (PlaceImpl.heightOneSpectrum_5 (ι.comp (algebraMap K algebraicClosureInProof))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  let s : explicitBoundsDimCondition K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ PrimeSubmoduleDepCondition_3 (PlaceImpl.heightOneSpectrum_5 (ι.comp (algebraMap K algebraicClosureInProof)))
    (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.iffAboveAlgebraicClosure _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow
      (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open CategoryTheory in
theorem SpacePtsConditionCondition.DenMinpolyCondition.originPoints {m : ℕ} {C : SpacePtsConditionCondition g k m} {A' : OverSpecGrpData K}
    (h : C.DenMinpolyCondition A')
    (i : IsomorphicImpl A A') : C.DenMinpolyCondition A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : AlgebraMapCarrier_2 A, (φ P).specInProof_2 = P.specInProof_2 ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨MatrixLinearIndependentCondition.comapSubmodule c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [MatrixLinearIndependentCondition.comapSubmoduleIff_5 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.overSpec_3 ≫ f.inv), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).2 ?_⟩
    have : P.specInProof_2 = ((P.overSpec_3 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : AlgebraicClosureCarrier →+* ℂ}

def mkInProof (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ FinInProof (Fin g) :=
  .mk' explicitBounds_2 addIdentity_14

noncomputable def quotientAddGroupMk (h : IsSymmPosDefCondition Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g →
    ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : UniformlyEncardCondition g k (FinInProof (Fin g) ⧸ L.map (mkInProof g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  pNeEval := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (mkInProof g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨expInProof_6 Ω, h.isOpenUnivDifferentiableOnConst, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.expDifferentiableEqPow _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem isAlgebraicValuationIdentity (h : IsSymmPosDefCondition Ω) (infinitePlaceInProof : κ ≠ 0) (alg : ∀ b,
    IsAlgebraic ℚ (intermediateFieldInProof_3 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : FactorialCarrier (Fin g) N) :
      IsAlgebraic ℚ (valuationIdentity_4 N Ω (nNeValuation M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := valuationIdentityEqPow h M₀ hM l b
  rw [q, mul_div_assoc, ← expIdentity_17]
  refine IsAlgebraic.mul (by simpa using isAlgebraicExp (n * (1 / M ^ (2 : ℕ))))
    (isAlgebraicInProof_15 (α := FactorialCarrier (Fin g) 2) (y := fun s => intermediateFieldInProof_3 M Ω s / κ) (fun s =>
      ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := isOfFinOrderEqIntermediateField h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (expInProof_5 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (expNeZero _)).2 (intermediateFieldEqExp h (t d)), mul_div_assoc]
    exact (isAlgebraicExp _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (intermediateFieldInProof_3 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace UniformlyEncardCondition

variable {C : Type} [AddCommGroup C] {X : UniformlyEncardCondition g k C ⊥}

theorem AddSubmonoidModelCondition.subsingletonElimInProof {F : FinInProof (Fin g) → ℂ} (h : X.AddSubmonoidModelCondition F) (σ) :
    X.ComplexCondition_3 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := UniformlyEncardCondition.existsSingleFstSum e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.addIdentity_207 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [mulIdentity_189] at hz
  rw [mulIdentity_255, mulIdentity_189]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem existsIsAlgebraic_2 (infinitePlaceInProof : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (intermediateFieldInProof_3 8 X.Ω b / κ)) {w : FactorialCarrier (Fin g) (16 * k * M) →
      FactorialCarrier (Fin g) (16 * k) → AlgebraicClosureCarrier}
    (hw : ∀ l b, valuationIdentity_4 (16 * k) X.Ω (nNeValuation M (valuationInteger l)) b = κ * e (w l b)) {v : Fin m → _ →
      AlgebraicClosureCarrier}
    (span : Submodule.span AlgebraicClosureCarrier (Set.range v) =
      Submodule.span AlgebraicClosureCarrier ((fun b l =>
        w l b) '' {b | DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 b)})) :
    ∃ ψ : Fin m → FinInProof (Fin g) → ℂ, X.IsThetaGenEvalIdentityActionData ψ ∧
      (∀ i l, ψ i (nNeValuation M (valuationInteger l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.AddSubmonoidModelCondition F) (h' : X.AddSubmonoidModelCondition G) : X.AddSubmonoidModelCondition (F + G) :=
    ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.AddSubmonoidModelCondition 0 := by simpa using (UniformlyEncardCondition.integralCastSmulEqNsmul (X := X)).smul 0
  have value {b} (hb : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 b)) (x) :
    X.evalIdentity_10 b x = valuationIdentity_4 (16 * k) X.Ω x b := by
    rw [evalIdentity_10, ite_eq_left hb, valuationIdentityIdentity_8 X.pNeEval]
  have lift : ∀ u ∈ Submodule.span AlgebraicClosureCarrier (Set.range v), ∃ F, X.AddSubmonoidModelCondition F ∧
    (∀ l, F (nNeValuation M (valuationInteger l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (evalIdentity_36 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ infinitePlaceInProof]
      · obtain ⟨l, hl⟩ := X.integral _ (valueEqZero_119 hx (dvd_mul_left n M))
        obtain rfl : x = nNeValuation (M * n) l := by
          rw [nNeValuation, ← hl, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact isAlgebraicValuationIdentity X.pNeEval infinitePlaceInProof alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by
        simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).subsingletonElimInProof σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 b)
  swap
  · rw [evalIdentity_10, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ :=
    (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (evalIdentity_36 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ =>
    add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).formInProof.gEqZero_3 X.pNeEval
      (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum,
          mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem IdealMvPolynomialCutMoveData.sumIff {ψ : Fin m → FinInProof (Fin g) → ℂ} {f Λ} (h : X.IdealMvPolynomialCutMoveData ψ f Λ)
    (s : X.IsThetaGenEvalIdentityActionData ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * denseInProof g (16 * k) ∣ M) {v : Fin m → FactorialCarrier (Fin g) (16 * k * M) →
      AlgebraicClosureCarrier}
    (val : ∀ i l, ψ i (nNeValuation M (valuationInteger l)) = e (v i l))
      {S : Set ((Fin (denseInProof g (16 * k)) → Fin m) → AlgebraicClosureCarrier)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span AlgebraicClosureCarrier S) {y : Fin m →
      ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (denseInProof g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ (μ j)) _
    have sec := WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).formInProof) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.gEqZero_3 X.pNeEval (Even.mul_right (by
      decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.isHomogeneousIffClosure s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := ModelTranscendentalCondition.finsuppMemSupport _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize denseInProof g (16 * k) = d at *
    refine ne ((CompletionCondition.sumEqZero_9 e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j,
      v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by
        simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end UniformlyEncardCondition

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g k m n : ℕ} {K : intermediateFieldInProof_5}

theorem addSubgroupIff_7 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ addSubgroupInProof_3 Ω ↔ ∃ l, explicitBounds_3 Ω (explicitBounds_2 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      explicitBounds_3 Ω (explicitBounds_2 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [explicitBounds_3, explicitBounds_2, explicitBounds_5, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hvImpl⟩ => ⟨_, (e v).symm.trans hvImpl⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem valuationIntegerIdentity_3 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    (b : FactorialCarrier (Fin g) r) :
    ∃ b' : FactorialCarrier (Fin g) t, valuationInteger b' = s • valuationInteger b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [valuationInteger, f]⟩

namespace SpacePtsConditionCondition

variable (c : SpacePtsConditionCondition g k m)

def iffLinearIndependentSubmodule : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) :=
  .closure {x | ∃ a ∈ c.classes, ∃ t, x = valuationInteger a + k • t}

theorem iffCastNeZeroSym (k₀ : k ≠ 0) (b : FactorialCarrier (Fin g) (16 * k)) :
    c.ClassesCondition b ↔ DetIdentityCondition (c.iffLinearIndependentSubmodule.map (mkInProof g)) ((16 : ℝ) • explicitBounds_4 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, explicitBounds ((16 : ℝ) • explicitBounds_4 b) (mkInProof g l) = z) ↔
    (k : ℤ) ∣ (valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1 := by
    rw [valuationIntegerIdentity, smul_smul, explicitBoundsIdentity,
      show mkInProof g l = explicitBounds_2 l from rfl, subIdentity_5,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
      dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q =>
    simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p =>
    simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end SpacePtsConditionCondition

end ExplicitAbelianVarieties

end
