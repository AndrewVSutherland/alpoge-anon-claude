import P.VarietiesOverNumberFields.PlacesAndVarieties.AtlasAdjoinRange
import P.VarietiesOverNumberFields.LocalHeightSums.LogGt
import P.VarietiesOverNumberFields.LocalHeightSums.AddGt
import P.VarietiesOverNumberFields.LocalHeightSums.Data

noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties Variety
open Arithmetic.V.SchemeSetting (RegAt NumberFieldCharZeroCondition)

theorem boundedDegree_18 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (le : e ≤ e') (h : Bounded e H) : Bounded e' H :=
  ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem mvPolynomialBoundedDegree_6 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded e H}.Finite := by
  classical
  have box : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have small {H : MvPolynomial σ ℤ} (hH : Bounded e H) (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
    by_cases hs : s ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      simp [hs]
  have low {H : MvPolynomial σ ℤ} (hH : Bounded e H) {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i < e + 1 :=
    Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1))
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (box.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    refine abs_le.1 ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast small hH _
  · intro H hH H' hHImpl statement_eq_proof_type
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have h := congrFun statement_eq_proof_type fun i => ⟨s i, hs.elim (low hH · i) (low hHImpl · i)⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

section
variable {k : Type} [Field k] {V : Variety k}

theorem regAtEqMvPolynomial {F : Type} [Field F] [Algebra k F] (P : V.Point F) {σ : Type} (τ : σ → V.K)
    (hτ : ∀ j, RegAt P.pt (τ j)) (H : MvPolynomial σ ℤ) : RegAt P.pt (MvPolynomial.aeval τ H) ∧
      P.value (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ regAtAlgebraMap _ _, ?_⟩
    rw [h, P.schemeIdentity]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.valueIdentity_2 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRingImpl P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.mulDistinct hp.1 (hτ j), hp.2]
    exact ⟨(localRingImpl P.pt).mul_mem hp.1 (hτ j), rfl⟩

theorem isOpenInProof_22 (f : V.K) : IsOpen {x : V.X | IsUnitAt x f} := isOpen_iff_forall_mem_open.2 fun x hx => by
  obtain ⟨U, hU, h⟩ := genericPointMemRegAt hx.2.1
  obtain ⟨U', hU', h'⟩ := genericPointMemRegAt hx.2.2
  exact ⟨U ∩ U', fun y hy => ⟨hx.1, h y hy.1, h' y hy.2⟩, U.isOpen.inter U'.isOpen, hU, hU'⟩

theorem isClosedSupportIdentity (D : V.Divisor) : IsClosed D.supportIdentity_2 :=
  ⟨isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := D.locally x
    refine ⟨U ∩ {y | IsUnitAt y (D.eqn x)}, fun y hy no => no ?_, U.isOpen.inter (isOpenInProof_22 _), hU, not_not.1 hx⟩
    have unit := (h y hy.1).fderivIdentity.mul hy.2
    rwa [inv_div, div_mul_cancel₀ _ (D.eqnNeZero x)] at unit⟩

theorem genericPointInProof_2 {f : V.K} (h : f ≠ 0) : IsUnitAt (genericPoint V.X) f :=
  ⟨h, regAtGenericPoint _, regAtGenericPoint _⟩

variable [NumberField k] {K D A : V.Divisor} {g : ℕ}

theorem equivFinIdentity (atlas : NumberFieldEqnConditionCondition) (factorialBound : NumberFieldCondition_9) (dual : NumberFieldDimCondition) (rank : RankDimCondition)
    (form : NumberFieldCharZeroCondition) (hK : K.IsHomogeneousEvalCondition) (hA : A.AtTopDimCondition) : ∃ g, Nonempty (Data K D A g) := by
  classical
  obtain ⟨m, σ, hσ⟩ := factorialBound k V A hA
  obtain ⟨q, s, 𝒜, nonempty, eqn⟩ := atlas k V (Fin 3) ![K, D, A]
  choose f hf using eqn
  obtain ⟨φ, hφ⟩ := ArithmeticCondition_9.existsDim_2 rank dual form K hK 𝒜.τ 𝒜.independent
  choose sz heightLeFinrank using (dual k V 𝒜.τ 𝒜.independent).1
  obtain ⟨b, hb⟩ := (Set.finite_range (sz ∘ Sum.elim (fun x : Fin (q + 1) × Fin s => 𝒜.t x.1 x.2)
    (Sum.elim (fun x : Fin 3 × Fin (q + 1) => f x.1 x.2) σ))).bddAbove
  have small {y : V.K} (le : sz y ≤ q + s + m + sz φ + b) : AlgOfSize (q + s + m + sz φ + b) 𝒜.τ y := by
    obtain ⟨H, ne, size, zero⟩ := heightLeFinrank y
    exact ⟨H, ne, boundedDegree_18 le size, zero⟩
  have all (x) := small ((hb ⟨x, rfl⟩).trans (Nat.le_add_left b _))
  exact ⟨_, ⟨⟨q, s, 𝒜, φ, f 0, f 1, f 2, m, σ, nonempty, ⟨by omega, fun i j => all (.inl (i, j))⟩,
    ⟨hφ, small (by omega)⟩, fun i => ⟨⟨hf 0 i, all (.inr (.inl (0, i)))⟩, ⟨hf 1 i, all (.inr (.inl (1, i)))⟩,
      hf 2 i, all (.inr (.inl (2, i)))⟩, hσ, by omega, fun l => all (.inr (.inr l))⟩⟩⟩

theorem normEqLog (S : Finset (Place k)) : ∃ R : ℕ+, (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) ∧
    Real.log (R : ℕ) = Real.log 2 + ∑ v ∈ S, v.logNorm := by
  let p : Place k → ℕ := Sum.elim (fun _ => 1) fun v => Ideal.absNorm v.maximalIdeal.asIdeal
  have pos (v : Place k) : 0 < p v := by
    cases v with
    | inl _ => exact one_pos
    | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have all : 0 < ∏ v ∈ S, p v := Finset.prod_pos fun v _ => pos v
  refine ⟨⟨2 * ∏ v ∈ S, p v, by omega⟩, fun v hvImpl => ?_, ?_⟩
  · rw [PNat.mk_coe]
    cases v with
    | inl v =>
      change v _ ^ v.mult ≠ 1
      rw [InfinitePlace.map_natCast]
      exact (one_lt_pow₀ (Nat.one_lt_cast.2 (by omega)) InfinitePlace.mult_ne_zero).ne'
    | inr v =>
      obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem p hvImpl).mul_left 2
      refine ne_of_lt ?_
      change v _ < 1
      rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
        Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · rw [PNat.mk_coe, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 all.ne'), Nat.cast_prod,
      Real.log_prod fun v _ => Nat.cast_ne_zero.2 (pos v).ne', Nat.cast_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    cases v with
    | inl _ => simp [p, Place.logNorm]
    | inr _ => rfl

namespace Data
variable (Δ : Data K D A g)

theorem isClosedImpl (e : ℕ) : IsClosed (Δ.exceptionalDivisor e) := by
  refine (((isClosedSupportIdentity K).union (isClosedSupportIdentity D)).union (isClosedSupportIdentity A)).union
    ((IsClosed.union ?_ (isOpenInProof_22 _).isClosed_compl).union ?_)
  · rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => (Δ.atlas.U i).1.isOpen.isClosed_compl
  · convert ((mvPolynomialBoundedDegree_6 (Fin V.dim) e).subset (t := {H | H ≠ 0 ∧ Bounded e H}) fun _ h => h.2).isClosed_biUnion
      fun H _ => (isOpenInProof_22 (MvPolynomial.aeval Δ.atlas.τ H)).isClosed_compl using 1
    ext x
    simp [and_assoc]

theorem exceptionalDivisorNeUniv (e : ℕ) : Δ.exceptionalDivisor e ≠ Set.univ := fun all => by
  have mem : genericPoint V.X ∈ Δ.exceptionalDivisor e := all ▸ Set.mem_univ _
  rcases mem with ((h | h) | h) | (⟨i, h⟩ | h) | ⟨H, ne, -, h⟩
  · exact h (genericPointInProof_2 (K.eqnNeZero _))
  · exact h (genericPointInProof_2 (D.eqnNeZero _))
  · exact h (genericPointInProof_2 (A.eqnNeZero _))
  · exact h (genericPoint_mem (Δ.nonempty i).choose_spec)
  · exact h (genericPointInProof_2 Δ.sections.1.2.1)
  · refine h (genericPointInProof_2 fun zero => ne ?_)
    have zero' : MvPolynomial.aeval Δ.atlas.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, zero]
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
      ((algebraicIndependent_iff.1 Δ.atlas.independent _ zero').trans (map_zero _).symm)

theorem mono {e e' : ℕ} (le : e ≤ e') : Δ.exceptionalDivisor e ⊆ Δ.exceptionalDivisor e' :=
  Set.union_subset_union_right _ (Set.union_subset_union_right _ fun _ ⟨H, ne, size, h⟩ =>
    ⟨H, ne, boundedDegree_18 le size, h⟩)

theorem atlasLeExceptional {F : Type} [Field F] [Algebra k F] {P : V.Point F} {e : ℕ} (off : P.pt ∉ Δ.exceptionalDivisor e) :
    (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧ P.pt ∉ K.supportIdentity_2 ∧ P.pt ∉ D.supportIdentity_2 ∧ P.pt ∉ A.supportIdentity_2 ∧
      IsUnitAt P.pt (Δ.σ 0) ∧ ∀ e' ≤ e, ¬ Exceptional e' (P.value ∘ Δ.atlas.τ) := by
  have all (i) : P.pt ∈ (Δ.atlas.U i).1 := by_contra fun h => off (.inr (.inl (.inl ⟨i, h⟩)))
  refine ⟨all, fun h => off (.inl (.inl (.inl h))), fun h => off (.inl (.inl (.inr h))), fun h => off (.inl (.inr h)),
    by_contra fun h => off (.inr (.inl (.inr h))), fun e' le ⟨H, ne, size, zero⟩ =>
      off (.inr (.inr ⟨H, ne, boundedDegree_18 le size, fun unit => P.valueIff.2 unit ?_⟩))⟩
  exact (regAtEqMvPolynomial P Δ.atlas.τ (fun l => (Δ.atlas.coordinates 0 _).2
    (Algebra.subset_adjoin (R := k) (Set.mem_range_self (Δ.atlas.base l))) P.pt (all 0)) H).2.trans zero

theorem monicIffSum {G : ℕ → ℕ} (powMemO : NumberFieldPointCondition G) (ε : ℝ) {hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight}
    (hK : K.IsWeilFunction hXIdentity_3) (hD : D.IsWeilFunction logDiscr) (hA : A.IsWeilFunction submoduleSubfield_3) :
    ∃ N, Δ.IsModulus (G g) ε hXIdentity_3 logDiscr submoduleSubfield_3 N := by
  obtain ⟨SubfieldAlgebraicIndependent_2, toAffinePoint_10⟩ := swapAbsurdPos k V _ _ Δ.atlas K Δ.κ hXIdentity_3 (factorial (G g)) hK fun i => (Δ.equations i).1.1
  obtain ⟨PolynomialEvalCondition, explicitBounds_10⟩ := swapAbsurdPos k V _ _ Δ.atlas D Δ.h logDiscr (factorial (G g)) hD fun i => (Δ.equations i).2.1.1
  obtain ⟨MulIdentityElimBoundCondition, iterateAttributeLe⟩ := swapAbsurdPos k V _ _ Δ.atlas A Δ.a submoduleSubfield_3 (factorial (G g)) hA fun i => (Δ.equations i).2.2.1
  obtain ⟨M, hM⟩ := ArithmeticCondition_9.placeBound normIdentityNormNonneg (adjoinInductionMem normIdentityNormNonneg) Δ.atlas A
    Δ.a (fun i => (Δ.equations i).2.2.1) Δ.m (Δ.σ 0) (Δ.sections.1.2.2.1 0) (factorial (G g))
  refine ⟨SubfieldAlgebraicIndependent_2 * (PolynomialEvalCondition * (MulIdentityElimBoundCondition * (MulIdentityElimBoundCondition * (M * M)))), toAffinePoint_10 _, mul_left_comm PolynomialEvalCondition SubfieldAlgebraicIndependent_2 _ ▸ explicitBounds_10 _, ?_, fun _ F _ _ _ P off => ?_⟩
  · rw [mul_left_comm PolynomialEvalCondition, mul_left_comm SubfieldAlgebraicIndependent_2]
    exact iterateAttributeLe _
  obtain ⟨all, -, -, hRangeEmbedding, unit, specIdentity⟩ := Δ.atlasLeExceptional off
  have small := (powMemO g k V _ _ Δ.atlas Δ.size F P all).resolve_left (specIdentity _ le_rfl)
  choose c hc using ArithmeticCondition_9.exists_isMaxOrderIndexSet Δ.atlas P ⟨0, all 0⟩
  obtain ⟨finite, low⟩ := hM F P c (fun w => all _) hRangeEmbedding unit fun w => small w _ (hc w)
  have isOpenMemTarget := (abs_le.1 (ArithmeticCondition_9.supportLeFinrank normIdentityNormNonneg MulIdentityElimBoundCondition (submoduleSubfield_3 F P) _ finite fun w => by
    rw [sub_neg_eq_add]
    simpa only [mul_one] using iterateAttributeLe 1 F P w (c w) (all _) hRangeEmbedding (small w _ (hc w))).2).1
  have nonneg (N : ℕ+) : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  have mul (N N' : ℕ+) : Real.log ((N * N' : ℕ+) : ℕ) = Real.log (N : ℕ) + Real.log (N' : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N.ne_zero) (Nat.cast_ne_zero.2 N'.ne_zero)]
  have pos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have one : (1 : ℝ) ≤ Δ.m := Nat.one_le_cast.2 Δ.sections.1.1
  generalize ∑ᶠ w : Place F, -Real.log (w.norm (P.value (Δ.a (c w)))) = x at low isOpenMemTarget
  have optionEquivLeftNeAeval : -(2 * finrank ℚ F * Real.log (M : ℕ)) ≤ x := by
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 (mul_nonneg (by positivity) (nonneg M))).trans h
    · exact low.trans (mul_le_of_one_le_left h one)
  unfold LocalHeight.height
  rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank, le_div_iff₀ pos, mul, mul, mul, mul, mul]
  nlinarith [mul_nonneg (nonneg SubfieldAlgebraicIndependent_2) pos.le, mul_nonneg (nonneg PolynomialEvalCondition) pos.le]

theorem schemeInProof_16 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (bound : NumberFieldDimCondition_7 G e err)
    (hD : D.IsClosedPresheafCondition) {ε : ℝ} (pos : 0 < ε) {hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight} {N : ℕ+}
    (hN : Δ.IsModulus (G g) ε hXIdentity_3 logDiscr submoduleSubfield_3 N) (S : Finset (Place k)) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.Point F} {B : ℕ} (off : P.pt ∉ Δ.exceptionalDivisor (max (G g) B)) {X Y : ℝ} (last : X + weilTerm S ε N ≤ Y)
    (le : ∀ j ≤ ⌊ε⁻¹⌋₊, e g j (finrank ℚ F) ≤ B ∧
      err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ finrank ℚ F * X) : NumberFieldSmoothCurveCondition_6 hXIdentity_3 logDiscr submoduleSubfield_3 S ε P Y := by
  obtain ⟨all, hAlgebraicClosureIdentity_3, valuationAeval_2, hRangeEmbedding, -, specIdentity⟩ := Δ.atlasLeExceptional off
  obtain ⟨R, unit, hR⟩ := normEqLog S
  have nonneg : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  obtain ⟨j, hj, addBound_20⟩ : ∃ j ≤ ⌊ε⁻¹⌋₊, 1 / ((j : ℝ) + 1) * (submoduleSubfield_3.height P / finrank ℚ k) ≤
      ε * (submoduleSubfield_3.height P / finrank ℚ k) + ε * Real.log (N : ℕ) := by
    have low := fun h => hN.2.2.2 h F P fun mem => off (Δ.mono (le_max_left _ _) mem)
    generalize submoduleSubfield_3.height P / finrank ℚ k = x at low ⊢
    rcases le_total 0 x with h | h
    · refine ⟨_, le_rfl, (mul_le_mul_of_nonneg_right ?_ h).trans (le_add_of_nonneg_right (by positivity))⟩
      rw [one_div]
      exact inv_le_of_inv_le₀ pos (Nat.lt_floor_add_one _).le
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
      rcases le_or_gt ε 1 with h₁ | h₁
      · nlinarith [mul_nonneg pos.le nonneg]
      · nlinarith [low h₁]
  have main := ((bound g j k V _ _ Δ.atlas K D A Δ.φ Δ.κ Δ.h Δ.a Δ.m Δ.σ Δ.size Δ.form.1 Δ.form.2
    (fun i => (Δ.equations i).1) hD (fun i => (Δ.equations i).2.1) Δ.sections.1 Δ.sections.2.1 Δ.sections.2.2
    (fun i => (Δ.equations i).2.2) F P all hAlgebraicClosureIdentity_3 valuationAeval_2 hRangeEmbedding).resolve_left
      (specIdentity _ (le_max_left _ _))).resolve_left (specIdentity _ ((le j hj).1.trans (le_max_right _ _)))
    hXIdentity_3 logDiscr submoduleSubfield_3 S N R hN.1 hN.2.1 hN.2.2.1 unit
  have n : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have small : err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F / finrank ℚ k ≤ X := by
    rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank,
      div_le_iff₀' (Nat.cast_pos.2 finrank_pos)]
    exact (le j hj).2
  have main' := div_le_div_of_nonneg_right main n.le
  rw [add_div, add_div, add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ n.ne', hR] at main'
  unfold weilTerm at last
  unfold NumberFieldSmoothCurveCondition_6
  linarith
end Data

theorem valueNonneg_311 (S : Finset (Place k)) {ε : ℝ} (pos : 0 < ε) (N : ℕ+) : 0 ≤ weilTerm S ε N :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (mul_nonneg two_pos.le
    (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun v _ => ((normIdentityNormNonneg k).2.1 v 1 1).2.2.1)))
end

theorem logBound_483 {d x c : ℝ} (B : ℕ) (one : 1 ≤ d) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    B * ((1 + Real.log d) ^ B + x) + c ≤ 2 ^ B * (B + c) * Real.log (2 * d) ^ B * (1 + x) := by
  have nonneg := Real.log_nonneg one
  have base : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have le : (1 + Real.log d) ^ B ≤ (2 * Real.log (2 * d)) ^ B := pow_le_pow_left₀ (by positivity) base B
  have factorialBound : 1 ≤ (2 * Real.log (2 * d)) ^ B := (one_le_pow₀ (by linarith)).trans le
  rw [mul_right_comm (2 ^ B), ← mul_pow]
  generalize (2 * Real.log (2 * d)) ^ B = y at le factorialBound
  generalize (1 + Real.log d) ^ B = u at le
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left le hB, mul_nonneg (sub_nonneg.2 factorialBound) hc,
    mul_nonneg (sub_nonneg.2 factorialBound) (mul_nonneg hB hx), mul_nonneg (zero_le_one.trans factorialBound) (mul_nonneg hc hx)]

theorem atlasFactorialBound (atlas : NumberFieldEqnConditionCondition) (factorialBound : NumberFieldCondition_9) (dual : NumberFieldDimCondition) (rank : RankDimCondition)
    (form : NumberFieldCharZeroCondition) {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (mono : ∀ b b' j j', b ≤ b' → j ≤ j' → T b j ≤ T b' j') (powMemO : NumberFieldPointCondition G)
    (elimInProof_3 : NumberFieldDimCondition_7 G (fun g j d => T (g + d) j) fun g j d L => L + T (g + d) j)
    (all : NumberFieldDimCondition_7 G (fun g j _ => T g j) fun g j d L => T g j * (d * (1 + Real.log d) ^ T g j + L)) :
    VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  refine ⟨equivFinIdentity atlas factorialBound dual rank form hK hA, fun g Δ => ⟨fun e => ⟨Δ.isClosedImpl e, Δ.exceptionalDivisorNeUniv e⟩,
    fun ε pos hXIdentity_3 logDiscr submoduleSubfield_3 => ⟨Δ.monicIffSum powMemO ε, fun N hN S F _ _ _ P B off => ?_⟩⟩⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have L : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have root : finrank ℚ F * logRoot F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun r hr hB => Δ.schemeInProof_16 elimInProof_3 hD pos hN S off (add_assoc _ _ _).le fun j hj => ?_, fun hB =>
    Δ.schemeInProof_16 all hD pos hN S off (logBound_483 B one (div_nonneg L (by positivity)) (valueNonneg_311 S pos N))
      fun j hj => ?_⟩
  · have le : T (g + finrank ℚ F) j ≤ B := hB ▸ mono _ _ _ _ (Nat.add_le_add_left (by
      rw [← finrank_mul_finrank ℚ k F, mul_comm]
      exact Nat.mul_le_mul_right _ hr) g) hj
    refine ⟨le, ?_⟩
    rw [mul_add, root]
    exact add_le_add le_rfl ((Nat.cast_le.2 le).trans (le_mul_of_one_le_left (Nat.cast_nonneg B) one))
  · have le : T g j ≤ B := hB ▸ mono _ _ _ _ le_rfl hj
    refine ⟨le, ?_⟩
    have base : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_nonneg one)
    rw [mul_left_comm, mul_add (finrank ℚ F : ℝ), root]
    exact mul_le_mul (Nat.cast_le.2 le) (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base le)
      (by positivity)) le_rfl) (by positivity) (Nat.cast_nonneg B)

theorem posClosed_2 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (h : VojtaExplicitWith G T) : VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε pos
  obtain ⟨⟨g, ⟨Δ⟩⟩, h⟩ := h k V K D A hK hD hA
  obtain ⟨closed, h⟩ := h g Δ
  have ne (e) : (⟨_, (closed e).1⟩ : Closeds V.X) ≠ ⊤ := fun top => (closed e).2 (congrArg Closeds.carrier top)
  refine ⟨fun r => ⟨_, ne (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S hXIdentity_3 logDiscr submoduleSubfield_3 wK mvPolynomialWittVector_3 hToOverEqSpecIdentity => ?_⟩, _, T g ⌊ε⁻¹⌋₊, ne (max (G g) (T g ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S hXIdentity_3 logDiscr submoduleSubfield_3 wK mvPolynomialWittVector_3 hToOverEqSpecIdentity => ?_⟩
  all_goals obtain ⟨N, hN⟩ := (h ε pos hXIdentity_3 logDiscr submoduleSubfield_3).1 wK mvPolynomialWittVector_3 hToOverEqSpecIdentity
  · exact ⟨_, fun F _ _ _ hr P off => ((h ε pos hXIdentity_3 logDiscr submoduleSubfield_3).2 N hN S F P _ off).1 r hr rfl⟩
  · exact ⟨_, fun F _ _ _ P off => ((h ε pos hXIdentity_3 logDiscr submoduleSubfield_3).2 N hN S F P _ off).2 rfl⟩

open Arithmetic.V.SharpForm

theorem towerAbcStatementLe (b b' j j' : ℕ) (hb : b ≤ b') (hj : j ≤ j') : threeFold b j ≤ threeFold b' j' := by
  have towerImpl (h : ℕ) {x y : ℕ} (le : x ≤ y) : AbcStatement.tower h x ≤ AbcStatement.tower h y := by
    induction h with
    | zero => exact le
    | succ h ih => exact Nat.pow_le_pow_right two_pos ih
  exact towerImpl 3 ((Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 5)))))

open Arithmetic.V.SchemeSetting in
theorem vojtaExplicit : VojtaExplicitWith fiveExponentials threeFold :=
  have atlas := hprimHcoord existsPrimitiveElementOneNeZero constantsToAlgebra rangeFromSpec
    (adjoinRange_2 rangeFromSpec)
  atlasFactorialBound atlas (isAlgebraicIsAlgebraicDef (finiteDimensionalIntermediateField ofFiniteIsAlgebraic valuationSubringValuation_2) atlas
    basisAdjoinRange.dual hOScheme) basisAdjoinRange.dual smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear towerAbcStatementLe
    adjoinRange.2 addGt_81 logGt_11

theorem vojtaBothDegrees : VojtaBothDegrees := posClosed_2 vojtaExplicit

end Arithmetic.TowerBounds
