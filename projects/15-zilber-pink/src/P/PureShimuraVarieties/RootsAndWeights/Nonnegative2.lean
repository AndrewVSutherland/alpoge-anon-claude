import P.PureShimuraVarieties.RootsAndWeights.SubmoduleCenCondition
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.FactorialBoundSubset
import P.PureShimuraVarieties.RootsAndWeights.ElimRep
import P.PureShimuraVarieties.RootsAndWeights.Matrix2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.ContainsSpecialLinearCardCondition_8
open PureShimura Matrix Finset AckLeAckLtAckRightTheory K K.P Module IntermediateField
open PureShimura.Lie (FiniteDimensionalStarCondition)
open PureShimura.Top (dualNumber)
open PureShimura.LT.M (SchemeBranchSmoothCurveIntegralData)

section
variable {s : K.Sc} {i j : ℕ} {x y : ℂ}
theorem up (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 i) x) (l : i ≤ j := by omega) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x := subringMono h (s.up l)
theorem evalGtIdentity (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x) (h' : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) y) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 1)) (x * y) := subringMono (subringCard_2 h h' (starIdentity (s.factorialBoundIdentity j))) (s.mulEqDiagonal j 4)
theorem natDegreeNeEval_2 (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x) (h' : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) y) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 1)) (x + y) := subringMono (subringCard_3 h h' (starIdentity (s.factorialBoundIdentity j))) (s.mulEqDiagonal j 4)
theorem smImpl {ι : Type} {t : Finset ι} {f : ι → ℂ} (c : #t ≤ s.mvPolynomialInProof_3 j) (h : ∀ a ∈ t, IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) (f a)) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 1)) (∑ a ∈ t, f a) :=
  subringMono (sumMembership_3 c h) (s.mulEqDiagonal j 4)
theorem zzImpl {c : ℤ} (h : |c| ≤ s.mvPolynomialInProof_3 j) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) (c : ℂ) := subringInProof_14 h (starIdentity (s.factorialBoundIdentity j))
theorem nonnegativeInProof {c : ℕ} (h : c ≤ s.mvPolynomialInProof_3 j) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) (c : ℂ) := Int.cast_natCast (R := ℂ) c ▸ zzImpl (by simpa using h)
theorem oneMemPow : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) (1 : ℂ) := Nat.cast_one (R := ℂ) ▸ nonnegativeInProof (starIdentity (s.factorialBoundIdentity j))
theorem starIdentitySubEqAddNeg : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) (0 : ℂ) := subringCard (starIdentity (s.factorialBoundIdentity j))
theorem constantCoeffEqAdd (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x) (h' : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) y) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 2)) (x - y) := by
  simpa [sub_eq_add_neg] using natDegreeNeEval_2 (up h) (evalGtIdentity (zzImpl (c := -1) (by simpa using starIdentity (s.factorialBoundIdentity j) (k := 1))) h')
theorem mulEqDiagonal {R : ℕ} (h : IsAlgebraicSubringCondition R x) : IsAlgebraicSubringCondition R (star x) := algebraMapIff_2 (starRingEnd ℂ) h
theorem mvPolynomialEqX {n : ℕ} (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x) (c : n ≤ s.mvPolynomialInProof_3 j) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 1)) (x ^ n) := by
  simpa using subringMono (prodIffFilter (s := range n) (f := fun _ => x) ((card_range n).trans_le c) fun _ _ => h) (s.mulEqDiagonal j 4)
end
variable {F G : Sc} {R : ℕ} {E : dualNumber}
theorem fin (h : WithTopCondition F G) (b : ContainsSpecialLinearImpl R) (j : ℕ) (l : j ≤ 99 := by omega) : (monoMvPolynomial h.1 b).mvPolynomialInProof_3 j ≤ G R := ((monoMvPolynomial h.1 b).up l).trans (h.2 R)
theorem hasDerivAtGtAeval (g : submoduleCompletion F) (R : ℕ) : A 1 R ≤ F R := powBoundInProof_5 g (j := 1) (n := 1) (by omega) R
theorem SubringMonoCondition.up {R' : ℕ} (h : SubringMonoCondition R E) (l : R ≤ R') : SubringMonoCondition R' E := h.trans (adjoin.mono _ _ _ fun _ a => ⟨a.1, subringMono a.2 l⟩)

theorem gen (b : ContainsSpecialLinearImpl R) (h : SubringMonoCondition R E) : ∃ ζ, IsAlgebraicSubringCondition (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧ adjoin ℚ {ζ} = E ∧ FiniteDimensional ℚ E ∧
    finrank ℚ E ≤ A 1 R := by
  obtain ⟨-, -, ζ, z1Impl, z2Impl, powMemAddSubmonoid, -, finCasesExacts⟩ := CastNeZeroValInjectiveTheory.factorialBoundSubset OptMemAlgebraicClosureIffTheory.denIsIntegral R {z ∈ E | IsAlgebraicSubringCondition R z} b fun _ => And.right
  rw [show adjoin ℚ {z ∈ E | IsAlgebraicSubringCondition R z} = E from le_antisymm (adjoin_le_iff.2 fun _ => And.left) h] at powMemAddSubmonoid finCasesExacts
  have : FiniteDimensional ℚ E := powMemAddSubmonoid ▸ adjoin.finiteDimensional z2Impl.tower_top
  have := NumberField.of_module_finite ℚ E
  exact ⟨ζ, z1Impl, z2Impl, powMemAddSubmonoid, inferInstance, finCasesExacts.1⟩
theorem finrankIdentity_123 [FiniteDimensional ℚ E] (β : Basis (Fin (finrank ℚ E)) ℚ E) : ∃ K : SchemeBranchSmoothCurveIntegralData E, K.d = finrank ℚ E ∧ ∀ k, ∃ j, K.a k = β j := by
  choose s hs using fun φ : E →ₐ[ℚ] ℂ =>
    (SiegelModularVarieties.F.cardinalInProof E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 φ.toRingHom
  replace hs : ∀ φ (x : E), s φ x = φ x := hs
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)
  have tr : ∀ x : E, ∑ t, s (o.symm t) x = (Algebra.trace ℚ E x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp E.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩, rfl, fun k => ⟨k, rfl⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp E.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
theorem sumStrictBound {X : ℕ} (K : SchemeBranchSmoothCurveIntegralData E) (d : K.d ≤ X) (a : submoduleInProof_32 X K.a) (b : submoduleInProof_32 X K.b) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (ε : Fin K.d → ℝ)
    (e : ∀ t, |ε t| = 1) : ∃ q : Fin K.d → ℤ, (∀ k, |q k| ≤ (finrankEqSubmodule (finrankEqSubmodule X) : ℕ)) ∧ ∀ t, 0 < ε t * (K.s t (∑ k, q k * K.a k)).re := by
  obtain ⟨c, h⟩ := K.sumIdentity_195 re ε
  have finrankEqProd : ∀ t z, IsAlgebraicSubringCondition X z → ‖K.s t z‖ ≤ X + 1 := fun t z u => (OptMemAlgebraicClosureIffTheory.denIsIntegral X _ (algebraMapIff_2 (K.s t).toRingHom u)).1
  have dX : (K.d : ℝ) ≤ X := Nat.cast_le.2 d
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have sl : ∀ f : Fin K.d → ℝ, (∀ k, f k ≤ X + 1) → ∑ k, f k ≤ X * (X + 1) := fun f u =>
    (sum_le_card_nsmul _ _ _ fun k _ => u k).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have cbImpl : ∀ k, |c k| ≤ X * (X + 1) := fun k => by
    have : (c k : ℂ) = ∑ t, K.s t (K.b k) * ε t := by
      simp only [← h, mul_sum, mul_left_comm _ (c _ : ℂ)]
      rw [sum_comm]
      simp [← mul_sum, K.du]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact (norm_sum_le _ _).trans (sl _ fun t => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, mul_one]; exact finrankEqProd t _ (b k))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = X * (X + 1) + 1 := ⟨_, rfl⟩
  have inlInr_2 : 0 < N := by rw [hN]; positivity
  refine ⟨fun k => round (N * c k), fun k => ?_, fun t => ?_⟩
  · have u : N ≤ finrankEqSubmodule X := le_trans (by rw [hN]; push_cast; nlinarith) (Nat.cast_le.2 (idealLeValuationBound X))
    have v : ((finrankEqSubmodule X : ℝ) + 2) * (finrankEqSubmodule X + 2) ≤ finrankEqSubmodule (finrankEqSubmodule X) := by exact_mod_cast idealLeValuationBound (finrankEqSubmodule X)
    have w := abs_sub_abs_le_abs_sub (round (N * c k) : ℝ) (N * c k)
    rw [abs_sub_comm, abs_mul, abs_of_pos inlInr_2] at w
    have := abs_sub_round (N * c k)
    have := mul_le_mul u ((cbImpl k).trans (by linarith : _ ≤ (finrankEqSubmodule X : ℝ))) (abs_nonneg _) (by positivity)
    refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    nlinarith
  · have u : (K.s t (∑ k, (round (N * c k) : ℤ) * K.a k)).re = N * ε t - ∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re := by
      have := congrArg Complex.re (h t)
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simp [← this, mul_sum, sub_mul, mul_assoc]
    have v : |∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re| ≤ X * (X + 1) := (abs_sum_le_sum_abs _ _).trans (sl _ fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
        ((Complex.abs_re_le_norm _).trans (finrankEqProd t _ (a k))))
    rw [u]
    obtain ⟨v1, v2⟩ := abs_le.1 v
    rcases eq_or_eq_neg_of_abs_eq (e t) with q | q <;> rw [q] <;> linarith

section
variable (g : submoduleCompletion F) (lin : CardCondition_2 F) (b : ContainsSpecialLinearImpl R) {j : ℕ} (h : SubringMonoCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 j) E)
include lin h
theorem evalEqPow : ∃ K : SchemeBranchSmoothCurveIntegralData E, K.d ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 (j + 3) ∧ submoduleInProof_32 ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 3)) K.a ∧ submoduleInProof_32 ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 3)) K.b := by
  classical
  obtain ⟨ζ, z1Impl, z2Impl, rfl, _, finCasesExacts⟩ := gen ((monoMvPolynomial g b).factorialBoundIdentity j) h
  have l : A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 j) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 (j + 1) := (hasDerivAtGtAeval g _).trans ((monoMvPolynomial g b).succImpl j).ge
  let p := adjoin.powerBasis (K := ℚ) z2Impl.tower_top
  obtain ⟨K, d, a⟩ := finrankIdentity_123 (p.basis.reindex (finCongr p.finrank.symm))
  replace d := d.le.trans (finCasesExacts.trans l)
  replace a : submoduleInProof_32 ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 2)) K.a := fun k => by
    obtain ⟨i, e⟩ := a k
    rw [e, Basis.reindex_apply, p.basis_eq_pow]
    exact (congrArg _ (IntermediateField.coe_pow _ _ _)).mpr (mvPolynomialEqX (subringMono z1Impl l) (i.2.le.trans (finCasesExacts.trans l)))
  refine ⟨K, d.trans (monoMvPolynomial g b).up, fun k => up (a k), fun k => ?_⟩
  obtain ⟨y, y1Impl, y2, -⟩ := ((lin _ _ _ (of fun l t => K.s t (K.a l)) (fun l => if l = k then 1 else 0) ⊤ ((monoMvPolynomial g b).factorialBoundIdentity (j + 2))
    ((Fintype.card_fin _).trans_le (d.trans (monoMvPolynomial g b).up)) (fun l t => algebraMapIff_2 (K.s t).toRingHom (a l))
    fun l => by dsimp only; split_ifs; exacts [oneMemPow, starIdentitySubEqAddNeg]).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 (fun t => K.s t (K.b k))
    (funext fun l => K.symm.du l k)
  have e : ∑ l, (∑ u, K.s u (K.a l) * y u) * K.s k (K.b l) = y k := K.symm.natDegreeNeEval y k
  replace y1Impl : ∀ l, ∑ u, K.s u (K.a l) * y u = if l = k then 1 else 0 := congrFun y1Impl
  simp only [y1Impl, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at e
  exact ((monoMvPolynomial g b).succImpl (j + 2)).symm ▸ memLiftsLiftsIffCoeffLifts (K.s k).toRingHom (e.symm ▸ y2 k :)
theorem mulEqSubmonoid (K : SchemeBranchSmoothCurveIntegralData E) (w : Fin K.d → ℝ) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (n : ∀ t, w t ≠ 0) :
    ∃ x ∈ E, IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 6)) x ∧ ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨K', d, a, a'⟩ := evalEqPow g lin b h
  choose c hc using fun t => K.evalEqFderiv (K'.s t)
  obtain ⟨q, q1Impl, q2Impl⟩ := sumStrictBound K' d a a' (fun t x m => hc t x m ▸ re _ x m) (fun t => w (c t) / |w (c t)|) fun t => by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (n _))]
  have m : ∑ k, q k * K'.a k ∈ E := sum_mem fun k _ => mul_mem (intCast_mem E _) (K'.mem k).1
  refine ⟨_, m, smImpl (by simpa using d.trans (monoMvPolynomial g b).up) fun k _ => evalGtIdentity (zzImpl ((q1Impl k).trans (Int.ofNat_le.2 ((monoMvPolynomial g b).mulEqDiagonal _ 2))))
    (up (a k)), fun t => ?_⟩
  obtain ⟨u, e⟩ := K'.evalEqFderiv (K.s t)
  obtain rfl : t = c u := SchemeBranchSmoothCurveIntegralData.submoduleEqM fun x v => (e x v).trans (hc u x v)
  have := q2Impl u
  rwa [hc u _ m, div_mul_eq_mul_div, div_pos_iff_of_pos_right (abs_pos.2 (n _))] at this
variable (cm : FiniteDimensionalStarCondition E)
include cm
theorem pderivGt (E' : dualNumber) (e : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) : SubringMonoCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 4)) E' := fun x m => by
  obtain ⟨K, -, a, -⟩ := evalEqPow g lin b h
  obtain ⟨q, -, u⟩ := K.exp ((e x).1 m).1
  have : x = ∑ k, (q k / 2 : ℚ) * (K.a k + star (K.a k)) := by
    have v := congrArg star u
    rw [((e x).1 m).2] at v
    simp only [star_sum, star_mul', star_ratCast] at v
    simp only [Rat.cast_div, Rat.cast_ofNat, div_mul_eq_mul_div, ← sum_div, mul_add, sum_add_distrib, u, v]
    ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨(e _).2 ⟨add_mem (K.mem k).1
    (LT.A.yMemSubmoduleMatrix cm (K.mem k).1), by rw [star_add, star_star, add_comm]⟩, natDegreeNeEval_2 (a k) (mulEqDiagonal (a k))⟩)
theorem mvPolynomialIffValuation : ∃ θ ∈ E, IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 7)) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : valuationSubringArithmeticAction, σ θ = ρ θ → LT.A.valuationSubringInProof E σ ρ) ∧
    ∃ T : Finset valuationSubringArithmeticAction, #T ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 (j + 7) ∧ (∀ ρ : valuationSubringArithmeticAction, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  classical
  have := cm.1
  obtain ⟨E', -, e⟩ := LT.M.finiteDimensionalIffStar E
  have h' := pderivGt g lin b h cm E' e
  obtain ⟨K, d, -⟩ := evalEqPow g lin b h'
  obtain ⟨θ, z1Impl, z2Impl, powMemAddSubmonoid, -⟩ := gen ((monoMvPolynomial g b).factorialBoundIdentity _) h'
  have m : θ ∈ E' := powMemAddSubmonoid ▸ mem_adjoin_simple_self ℚ θ
  have k : ∀ σ ρ : valuationSubringArithmeticAction, σ θ = ρ θ → ∀ x ∈ E', σ x = ρ x := fun σ ρ u => (powMemAddSubmonoid.ge.trans (adjoin_simple_le_iff.2 u) :
    E' ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q => (map_ratCast σ q).trans (map_ratCast ρ q).symm)
  refine ⟨θ, ((e θ).1 m).1, up (subringMono z1Impl ((hasDerivAtGtAeval g _).trans ((monoMvPolynomial g b).succImpl _).ge)), z2Impl, ((e θ).1 m).2,
    fun σ ρ u x v w => k σ ρ u x ((e x).2 ⟨v, w⟩), univ.image K.s, card_image_le.trans (by simpa using d),
    fun ρ => (K.evalEqFderiv ρ).elim fun t u => ⟨_, mem_image_of_mem _ (mem_univ t), (u θ m).symm⟩, fun σ u ρ v w => ?_⟩
  obtain ⟨⟨t, -, rfl⟩, t', -, rfl⟩ := And.intro (mem_image.1 u) (mem_image.1 v)
  exact congrArg _ (SchemeBranchSmoothCurveIntegralData.submoduleEqM (k _ _ w))
theorem monicEqAlgebraMap : ∃ α ∈ E, IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 9)) α ∧ star α = -α ∧ ∀ σ τ : valuationSubringArithmeticAction, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  classical
  obtain ⟨K, d, a, -⟩ := evalEqPow g lin b h
  obtain ⟨θ, hEMembership_2, hStarIdentity, -, valuationSubringInProof_117, hLinInProof, -⟩ := mvPolynomialIffValuation g lin b h cm
  have smImpl := fun x => LT.A.yMemSubmoduleMatrix cm (a := x)
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ ≠ 0, δ ∈ E ∧ star δ = -δ ∧ IsAlgebraicSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 (j + 5)) δ := by
    obtain ⟨x, m, n⟩ := cm.2.1
    obtain ⟨q, -, rfl⟩ := K.exp m
    obtain ⟨k, u⟩ := not_forall.1 fun u : ∀ k, K.a k - star (K.a k) = 0 => n (Complex.conj_eq_iff_im.1 (show star _ = _ by
      simp only [star_sum, star_mul', star_ratCast, ← sub_eq_zero.1 (u _)]))
    exact ⟨_, u, sub_mem (K.mem k).1 (smImpl _ (K.mem k).1), by simp, constantCoeffEqAdd (a k) (mulEqDiagonal (a k))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (K.d * K.d + 1)).image (Nat.cast : ℕ → ℂ))
    (s := univ.image fun p : Fin K.d × Fin K.d => (K.s p.1 δ * K.s p.1 θ - K.s p.2 δ * K.s p.2 θ) / (K.s p.2 δ - K.s p.1 δ))
    (card_image_le.trans_lt (by simp [card_image_of_injective _ Nat.cast_injective]))
  obtain ⟨N, n, rfl⟩ := mem_image.1 u
  refine ⟨δ * (θ + N), mul_mem d1 (add_mem hEMembership_2 (_root_.natCast_mem E N)), evalGtIdentity (up d3) (natDegreeNeEval_2 hStarIdentity (nonnegativeInProof ((Nat.lt_succ_iff.1 (mem_range.1 n)).trans
    ((mulLeMax d d).trans (((monoMvPolynomial g b).mulEqDiagonal _ 1).trans (monoMvPolynomial g b).up))))), by simp [d2, valuationSubringInProof_117], fun σ τ e x m => ?_⟩
  simp only [map_mul, map_add, map_natCast] at e
  have e1 : τ δ = σ δ := by_contra fun z => by
    obtain ⟨⟨t, p⟩, t', p'⟩ := And.intro (K.evalEqFderiv σ) (K.evalEqFderiv τ)
    refine v (mem_image.2 ⟨(t, t'), mem_univ _, ?_⟩)
    rw [← p δ d1, ← p θ hEMembership_2, ← p' δ d1, ← p' θ hEMembership_2, div_eq_iff (sub_ne_zero.2 z)]
    linear_combination e
  have z := (map_ne_zero σ).2 d0
  have p := hLinInProof σ τ (add_right_cancel (mul_left_cancel₀ z (e1 ▸ e)))
  have p1 := p _ (add_mem m (smImpl x m)) (by rw [star_add, star_star, add_comm])
  have p2 := p _ (mul_mem d1 (sub_mem m (smImpl x m))) (by rw [star_mul', star_sub, star_star, d2]; ring)
  simp only [map_mul, map_add, map_sub, e1] at p1 p2
  linear_combination (p1 + mul_left_cancel₀ z p2) / 2
end

theorem jumpInProof_10 (h : WithTopCondition F G) (lin : CardCondition_2 F) : ProConditionCharPCondition G := fun R E b u => by
  obtain ⟨-, -, -, -, f, d⟩ := gen b u
  replace u : SubringMonoCondition ((monoMvPolynomial h.1 b).mvPolynomialInProof_3 0) E := u
  refine ⟨f, d.trans ((hasDerivAtGtAeval h.1 R).trans (fin h b 1)), (evalEqPow h.1 lin b u).imp fun K k => ⟨k.1.trans (fin h b _), fun i => subringMono (k.2.1 i) (fin h b _),
    fun i => subringMono (k.2.2 i) (fin h b _)⟩, fun K w p q => (mulEqSubmonoid h.1 lin b u K w p q).imp fun x k => ⟨k.1, subringMono k.2.1 (fin h b _), k.2.2⟩,
    fun cm => ⟨fun E' e => SubringMonoCondition.up (pderivGt h.1 lin b u cm E' e) (fin h b _), (monicEqAlgebraMap h.1 lin b u cm).imp fun x k => ⟨k.1, subringMono k.2.1 (fin h b _), k.2.2⟩,
      (mvPolynomialIffValuation h.1 lin b u cm).imp fun x ⟨k1Impl, k2Impl, k3, k4, k5, T, k6, frameInProof_6⟩ => ⟨k1Impl, subringMono k2Impl (fin h b _), k3, k4, k5, T, k6.trans (fin h b _), frameInProof_6⟩⟩⟩

theorem mvPolynomialIff_4 : ContainsSpecialLinearSubmodule := fun R E K ι _ _ b u v => by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    ⟨fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩, fun p j => ?_, fun j p => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.isUnitDet] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
  · rw [of_apply]; split_ifs; exacts [u _, subringCard (starIdentity b)]
  · rw [of_apply]; split_ifs; exacts [v _, subringCard (starIdentity b)]
end PureShimuraBounds.ComplexityBounds.ContainsSpecialLinearCardCondition_8
