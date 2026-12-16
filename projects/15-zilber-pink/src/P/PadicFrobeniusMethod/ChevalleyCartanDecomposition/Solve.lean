import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LogBound
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.DetLeSubgroup
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.subalgebraInProof_2
open Matrix PureShimura PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A PureShimura.PadicEtaleCharts.SplitTorusWeights PureShimura.PadicFrobenius AckLeAckLtAckRightTheory
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n N l l₀ R b p : ℕ} {H : SingleSubmoduleSpanCoprimeData N l} {H₀ : SingleSubmoduleSpanCoprimeData n l₀}

def ContainsSpecialLinearPrimeCondition (R : ℕ) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (g : subgroupInProof_12 D C) : Prop := ContainsSpecialLinearImpl R ∧ Sc R g.s.L ∧ Sc R g.H₀.L ∧ ∀ i j, IsAlgebraicSubringCondition R (g.P₀ i j)
def SubgroupTopCondition_3 (F : ℕ → ℕ) (X : Prop) {P : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} (_ : X = SubgroupTopCondition_2 P) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : subgroupInProof_12 D C), Top.CastAddCondition D → ∀ R, ContainsSpecialLinearPrimeCondition R g → ∃ c ≤ F R, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : padicAlgCl D C p), e.tosubgroupInProof_12 = g → c < p → P e c
theorem ContainsSpecialLinearPrimeCondition.logHeightLeFinrank_2 {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {g : subgroupInProof_12 D C} (h : ContainsSpecialLinearPrimeCondition R g) : Sc R g.H.L := g.hH.2.1 ▸ h.2.1
def submoduleInProof_12 (R k : ℕ) : ℕ := finrankEqSubmodule^[k] R
theorem submoduleIdentity_83 (k) : finrankEqSubmodule (submoduleInProof_12 R k) = submoduleInProof_12 R (k + 1) := (Function.iterate_succ_apply' _ _ _).symm
theorem submoduleIdentity_85 (j k) : finrankEqSubmodule^[j] (submoduleInProof_12 R k) = submoduleInProof_12 R (j + k) := (Function.iterate_add_apply _ _ _ _).symm
theorem powBoundInProof_11 (k) : finrankEqSubmodule R ≤ submoduleInProof_12 R (k + 1) := powBoundInProof_27 (k := 1) le_add_self R
theorem subgroupSubmodule (h : 99 ≤ R) {k} (a : k ≤ 99 := by omega) : subgroupInProof R k ≤ submoduleInProof_12 R 2 :=
  derivIdealSheafIterate_pow_le (x := finrankEqSubmodule R) ((bLePow_2 R).trans le_self_add) ((derivIdealSheafIterate_pow_le le_self_add (by omega)).trans le_self_add)
theorem ofIsomorphicEquiv (h : 99 ≤ R) (k) : 99 * submoduleInProof_12 R k ≤ submoduleInProof_12 R (k + 1) := (mulLeMax (h.trans (xLePow_2 k R)) le_rfl).trans (submoduleIdentity_83 k).le
theorem sumLeSubmodule {f : Fin n × Fin n → ℕ} (c : n ≤ R) {k} (a : ∀ s, f s ≤ submoduleInProof_12 R (k + 1)) : ∑ s, f s ≤ submoduleInProof_12 R (k + 2) :=
  (Finset.sum_le_card_nsmul _ _ _ fun s _ => a s).trans ((mulLeMax (by simpa using (mulLeMax c c).trans (powBoundInProof_11 k)) le_rfl).trans (submoduleIdentity_83 _).le)
theorem analyticAtEqSum (h : ContainsSpecialLinearImpl R) : 99 ≤ R ∧ R ≤ submoduleInProof_12 R 30 ∧ subgroupInProof R 3 ≤ submoduleInProof_12 R 30 ∧ subgroupInProof R 5 ≤ submoduleInProof_12 R 30 ∧ subgroupInProof R 6 ≤ submoduleInProof_12 R 30 ∧ 99 * submoduleInProof_12 R 30 ≤ submoduleInProof_12 R 31 ∧
    99 * submoduleInProof_12 R 31 ≤ submoduleInProof_12 R 32 ∧ 99 * submoduleInProof_12 R 32 ≤ submoduleInProof_12 R 33 :=
  have a := rBound_8 h
  have b : submoduleInProof_12 R 2 ≤ submoduleInProof_12 R 30 := powBoundInProof_27 (by omega) R
  ⟨a, xLePow_2 _ _, (subgroupSubmodule a).trans b, (subgroupSubmodule a).trans b, (subgroupSubmodule a).trans b, ofIsomorphicEquiv a _, ofIsomorphicEquiv a _, ofIsomorphicEquiv a _⟩

open Polynomial in
theorem aIdentity_117 {a : ℂ} (h : IsAlgebraicSubringCondition R a) (r : 2 ≤ R) {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V} (k : PadicEtaleCharts.GMemOfEqOfMemTheory.PrimeIsAdicCompleteIdealInjData p ι)
    (c : submoduleInProof_12 R 13 < p) : ∃ w, (ι w : ℂ) = a := by
  have i := (K.OptMemAlgebraicClosureIffTheory.denIsIntegral R a h).2.2.2.2.1
  have r' : ∀ j, 2 ≤ submoduleInProof_12 R j := fun j => r.trans (xLePow_2 j R)
  have h1 : IsAlgebraicSubringCondition (submoduleInProof_12 R 5) (R.factorial * a) := submoduleIdentity_85 4 1 ▸ subringCard_2 (by
    simpa using subringInProof_14 (K := ℂ) (c := R.factorial) (R := submoduleInProof_12 R 1) (by simpa using (isUnitFactorial R).trans (powBoundInProof_11 0)) (one_le_two.trans (r' 1))) (subringMono h (bLePow_2 R)) (r' 1)
  obtain ⟨u, hu⟩ := (k.int (m := R.factorial) fun z => (((xLePow_2 13 R).trans_lt c).trans_le
    (k.hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 z))).false).exists_left_inv
  suffices ∃ w, (ι w : ℂ) = R.factorial * a from let ⟨w, e⟩ := this; ⟨u * w, by
    have := congrArg (V.subtype.comp ι) hu
    rw [map_mul, map_intCast, map_one, Int.cast_natCast] at this
    exact (map_mul (V.subtype.comp ι) u w).trans ((congrArg _ e).trans (by rw [← mul_assoc, this, one_mul]))⟩
  generalize R.factorial * a = s at *
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have b0Impl : aeval s (minpoly ℤ s).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ s)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : (aeval s (minpoly ℤ s).derivative)⁻¹ ∈ V := by
    classical
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ s))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t, v, rfl⟩ := Multiset.mem_map.1 u
    have h2 : IsAlgebraicSubringCondition (submoduleInProof_12 R 5) t := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v)))⟩
    have h3 := subringCard_3 (subringMono h1 (xLePow_2 4 _)) (subringCard_2 (subringInProof_14 (c := -1) (by simpa using one_le_two.trans (r' 5)) (one_le_two.trans (r' 5))) h2 (r' 5))
      ((r' 5).trans (xLePow_2 4 _))
    rw [submoduleIdentity_85, submoduleIdentity_85, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (K.OptMemAlgebraicClosureIffTheory.denIsIntegral _ _ (K.OptMemAlgebraicClosureIffTheory.subringFderivIdentity h3)).2.2.2.2.2.1 p k.hp c V (by
      simpa using (V.valuation_lt_one_iff _).1 ((k.mem p).1 dvd_rfl))
  exact k.pNeNatDegree ((minpoly.monic i).map (Int.castRingHom W)) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z =>
      .of_mul_eq_one ⟨_, bi⟩ (Subtype.ext ((map_mul V.subtype _ _).trans (by
        rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]
        exact (congrArg (aeval · (minpoly ℤ s).derivative * _) z).trans (mul_inv_cancel₀ b0Impl))))
theorem submoduleDet {P : FlipCondition n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, IsAlgebraicSubringCondition R (P i j)) : IsAlgebraicSubringCondition (submoduleInProof_12 R 12) P.det := by
  have r' := r.trans (xLePow_2 4 R)
  rw [det_apply', ← submoduleIdentity_85 4 8]
  refine sumMembership_3 (by simpa [Fintype.card_perm] using ((Nat.factorial_le c).trans (isUnitFactorial R)).trans (powBoundInProof_11 7))
    fun σ _ => submoduleIdentity_85 4 4 ▸ subringCard_2 (subringInProof_14 ?_ (one_le_two.trans r')) (prodIffFilter (by simpa using c) fun i _ => a _ _) r'
  rw [Int.abs_eq_natAbs, Int.units_natAbs]
  exact_mod_cast one_le_two.trans r'
theorem detIdentity_27 (w : SubringCountableCondition) {P : FlipCondition n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, IsAlgebraicSubringCondition R (P i j)) :
    (∃ c : Fin n × Fin n → ℕ, ∑ s, c s ≤ submoduleInProof_12 R 30 ∧ ∀ s p (e : Loc p), c s < p → ∃ w, (e.ι w : ℂ) = P s.1 s.2) ∧
      ∃ c ≤ submoduleInProof_12 R 30, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = P.det⁻¹ :=
  ⟨⟨fun _ => submoduleInProof_12 R 13, sumLeSubmodule c fun _ => powBoundInProof_27 (by omega) R, fun _ _ e => aIdentity_117 (a _ _) r (PadicEtaleCharts.GMemOfEqOfMemTheory.isSaturatedComapDistinct w e)⟩, _,
    (submoduleIdentity_85 13 12).le.trans (powBoundInProof_27 (by omega) R), fun _ e => aIdentity_117 (K.OptMemAlgebraicClosureIffTheory.subringFderivIdentity (submoduleDet c r a)) (r.trans (xLePow_2 _ _)) (PadicEtaleCharts.GMemOfEqOfMemTheory.isSaturatedComapDistinct w e)⟩

def MvPolynomialIsHomogeneousCondition_2 (b : ℕ) {σ τ : Type} (M : Matrix σ τ ℂ) : Prop := ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ b ∧ ∀ i j, D * M i j ∈ (Int.castRingHom ℂ).range
theorem submoduleEqM_2 (w : SubringCountableCondition) {ι σ τ : Type} (T : ι → Matrix σ τ ℂ → Prop) (h : ∀ i M, T i M → MvPolynomialIsHomogeneousCondition_2 b M) :
    ∃ c ≤ b, ∀ p (e : Loc p), c < p → ∀ i M, T i M → ∃ M₀ : Matrix σ τ e.W, M₀.map (submoduleInProof_37 e) = M := ⟨b, le_rfl, fun p e l i M t => by
  obtain ⟨D, d0, d1, d2⟩ := h i M t
  choose z hz using d2
  obtain ⟨u, hu⟩ := ((PadicEtaleCharts.GMemOfEqOfMemTheory.isSaturatedComapDistinct w e).int fun q => d0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (d1.trans_lt l))).exists_left_inv
  refine ⟨of fun i j => u * z i j, Matrix.ext fun i j => ?_⟩
  rw [map_apply, of_apply, map_mul, map_intCast, show (z i j : ℂ) = _ from hz i j, ← mul_assoc, ← map_intCast (submoduleInProof_37 e), ← map_mul, hu, map_one, one_mul]⟩
theorem castRingHomIdentity_8 (L : LieLattice n) : isKillingDistinct L ℂ = (Int.castRingHom ℂ).mapMatrix (isKillingDistinct L ℤ) := Matrix.ext fun _ _ => by simp [isKillingDistinct]
theorem solve {L : LieLattice n} {x : MatrixMvPolynomialCondition n ℂ} (h : ∀ i, (isKillingDistinct L ℂ *ᵥ x) i ∈ (Int.castRingHom ℂ).range) (i) :
    (isKillingDistinct L ℤ).det * x i ∈ (Int.castRingHom ℂ).range := by
  have := aMembership_26 (M := (isKillingDistinct L ℂ).adjugate) (fun i j => by rw [castRingHomIdentity_8, ← RingHom.map_adjugate]; exact ⟨_, rfl⟩) h i
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, castRingHomIdentity_8, ← RingHom.map_det] at this
theorem detNeZero_47 (σ : Std H) : (isKillingDistinct H.L ℤ).det ≠ 0 := fun z => detBound σ (by rw [detIdentity_10, z, Int.cast_zero])
variable {Q : Matrix (Fin N) (Fin n) ℂ} (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R)
include s h
theorem subgroupInProof_67 (σ : Std H) {J : Finset (Fin N)} {π} (a : subalgebraInProof_5 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ evalIdentity i = if i ∈ J then evalIdentity i else 0) : MvPolynomialIsHomogeneousCondition_2 (subgroupInProof R 3) π := by
  refine ⟨_, detNeZero_47 σ, le_of_add_le_left (valuationBound_19 σ s h), fun i j => ?_⟩
  rw [show π i j = (π *ᵥ evalIdentity j) i by simp]
  by_cases f : H.wt j = 0
  swap
  · refine mul_mem (intCast_mem _ _) ?_
    rw [e j f, ite_apply, evalIdentity, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have c : π *ᵥ evalIdentity j ∈ MatrixConditionCondition H := xMembership_18 σ fun y m => by rw [← a.r, valueEqZero_151 σ m (singleMemSubmodule_3 (S := {0}) f), mulVec_zero]
  refine solve (fun t => ?_) i
  rw [← single_one_dotProduct t (_ *ᵥ _), traceIdentity, diagonalIdentity_3 c, derivativeEqCoeff]
  refine sum_mem fun i _ => ?_
  rw [diag_apply, mul_diagonal]
  refine mul_mem (intCast_mem _ _) ((em (H.wt i = 0)).elim (fun z => ?_) fun z => ?_)
  · rw [coeffGtEqZero σ c z]; exact zero_mem _
  have := congrFun ((evalIdentityEqCoeffGt c i).symm.trans ((a.natDegreeEqQ _ _).symm.trans (a.r _ _))) i
  rw [e i z, Pi.smul_apply, show evalIdentity i i = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one] at this
  rw [this]
  split_ifs
  exacts [by simp [fderivIdentityEvalEq, derivativeEqCoeff], by simp]
include s₀
theorem subgroupInProof_65 (q : MatrixStdSurjectiveProjectionData H H₀ Q) {b : Fin l → Fin N} {t : Fin l → Fin n} (hb : ∀ k, H.wt (b k) = Pi.single k 1) (e : ∀ k, Q (b k) (t k) = 1) : MvPolynomialIsHomogeneousCondition_2 (subgroupInProof R 5) Q := by
  choose r u using q.row
  obtain ⟨V, w⟩ := q.sigmaInProof
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 → r i = j := fun i j a c => H₀.one _ _ ((w _ _ (u i)).trans (w i j c).symm) (q.countableInProof (u i) a)
  obtain ⟨D, δ, a, -, c⟩ := den q.σ s s₀ h r
  obtain ⟨c, d⟩ := c ℂ Q ⟨(mvPolynomialInProof_10 q.σ).2, q.hm, fun i f => ⟨q.countableInProof (u i) f, u i, fun a g => not_not.1 fun z => g (H.one _ _ (q.xIdentityCountableEq (u i) z rfl) f).symm,
    fun j g => not_not.1 fun z => g (k i j f z).symm⟩, fun a j f g => not_not.1 fun z => q.valueNeZero_45 z g f, fun i j f => by
      obtain rfl := H.one i (b j) (f.trans (hb j).symm) (by simp [f])
      rw [k _ (t j) (by simp [f]) (e j ▸ one_ne_zero), e]⟩
  exact ⟨D, Int.cast_ne_zero.1 c, a, fun i j => ⟨_, congrFun₂ d i j⟩⟩
omit s in
theorem subgroupInProof_64 (q : MatrixStdSurjectiveProjectionData H H₀ Q) (d : MvPolynomialIsHomogeneousCondition_2 (subgroupInProof R 5) Q) {S : Matrix (Fin n) (Fin N) ℂ} (e : Q * S = 1) (c : subalgebraInProof_5 H₀.L (S * Q)) : MvPolynomialIsHomogeneousCondition_2 (subgroupInProof R 6) S := by
  obtain ⟨D, d0, d1, d2⟩ := d
  refine ⟨_, mul_ne_zero (detNeZero_47 q.σ₀) d0, (Int.natAbs_mul _ _).trans_le ((Nat.mul_le_mul ((le_of_add_le_left (valuationBound_19 q.σ₀ s₀ h)).trans
    (ackBound_9 h (by omega))) d1).trans ((sq _).symm.trans_le (subgroupBound_2 (e := 1) h (by rw [pow_one]; omega)))), fun i j => ?_⟩
  have k : ad H₀.L ℂ (S *ᵥ evalIdentity j) = S * ad H.L ℂ (evalIdentity j) * Q := ext_iff_mulVec.2 fun v => by
    rw [← fderivIdentityEvalEq, ← Matrix.mul_one S, ← e, ← Matrix.mul_assoc, ← mulVec_mulVec, ← c.natDegreeEqQ, ← mulVec_mulVec, q.colIdentity, mulVec_mulVec (evalIdentity j), e, one_mulVec,
      Matrix.mul_assoc S, e, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, fderivIdentityEvalEq]
  have := solve (L := H₀.L) (x := (D : ℂ) • S *ᵥ evalIdentity j) (fun t => by
    rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct t (_ *ᵥ _), traceIdentity, k, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, q.hm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, e, Matrix.one_mul, ← traceIdentity, ← smul_dotProduct, castRingHomIdentity_8]
    exact sum_mem fun a _ => mul_mem (by rw [mulVec_single_one]; exact d2 a t) ⟨isKillingDistinct H.L ℤ a j, by simp⟩) i
  rw [mulVec_single_one] at this
  rw [Int.cast_mul, mul_assoc]
  exact this
omit s₀
theorem logHeightLeLog {z : ℤ} (a : BoundedDegreeCondition_3 R (3 + (3 + 1) * R + 1) z) : 2 ^ z.natAbs ≤ submoduleInProof_12 R 3 :=
  (derivIdealSheafIterate_pow_le le_add_self (((a.mapDomainEqDegree (k := 2) h (by nlinarith)).trans (subgroupSubmodule h)).trans le_self_add)).trans (submoduleIdentity_83 2).le
theorem natAbsNeZero (σ : Std H) : ∃ ν, ∑ t : Fin N × Fin N, 2 ^ (H.wt t.1 ⬝ᵥ ν - H.wt t.2 ⬝ᵥ ν).natAbs ≤ submoduleInProof_12 R 30 ∧
    ∀ t : {t : Fin N × Fin N // H.wt t.1 ≠ H.wt t.2}, (H.wt t.1.1 - H.wt t.1.2) ⬝ᵥ ν ≠ 0 := (vEqAdd h ((lLeN σ).trans s.1) 3).imp fun ν a =>
  have b := fun i j => a (H.wt i - H.wt j) fun k => ((s.wt σ i k).intermediateFieldGt h (s.wt σ j k)).le h
  ⟨sumLeSubmodule s.1 fun t => (logHeightLeLog s h (sub_dotProduct _ _ ν ▸ (b t.1 t.2).2)).trans (powBoundInProof_27 (by omega) R), fun t => mt (b _ _).1 (sub_ne_zero.2 t.2)⟩
theorem mvPolynomialNeOne (σ : Std H) {op : Fin N → Fin N} {m : Fin N → ℤ} {ν : Fin N → Fin l → ℤ} (c : ∀ o, H.wt o ≠ 0 → EvalDistinctExpSymCondition H o (op o) (m o) (ν o)) : ∃ ν₁, ∃ c ≤ submoduleInProof_12 R 30, ∀ t, mvPolynomialInProof_9 H ν t ≠ 0 →
    ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 → (2 : F) ^ (mvPolynomialInProof_9 H ν t ⬝ᵥ ν₁) ≠ 1 := by
  obtain ⟨μ, a⟩ := vEqAdd h ((lLeN σ).trans s.1) 3
  refine ⟨μ, submoduleInProof_12 R 3, powBoundInProof_27 (by omega) R, fun t f F _ p q d z e => ?_⟩
  obtain ⟨u, v⟩ := a (mvPolynomialInProof_9 H ν t) fun k => by
    have w := fun i => ((heightLogHeight σ i).2 k).le.trans s.1
    have : (∑ o ∈ t.2.2.1, (1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o * H.wt o k).natAbs ≤ R * (2 * 4 * R) :=
      (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (em (H.wt o = 0)).elim (fun z => by simp [z]) fun z => by
        have := (c o z).valuationLePow t.1
        have := (c o z).valuationLePow t.2.1
        have := Int.units_natAbs (t.2.2.2 o)
        rw [Int.natAbs_mul, Int.natAbs_mul, sub_dotProduct]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (w o)).trans
          (Nat.mul_le_mul_right _ (t.2.2.1.card_le_univ.trans (by simpa using s.1))))
    have := w t.1
    have := w t.2.1
    have : 4 * R + R * (2 * 4 * R) ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul h h]
    simp only [BoundedDegreeCondition_3, mvPolynomialInProof_9, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    omega
  have g := logHeightLeLog s h v
  generalize mvPolynomialInProof_9 H ν t ⬝ᵥ μ = r at *
  have o := one_lt_pow₀ (one_lt_two (α := ℤ)) (Int.natAbs_ne_zero.2 (mt u f))
  refine valueNeZero_142 q z (sub_ne_zero.2 o.ne') (by zify at g d ⊢; rw [abs_lt]; omega) ?_
  rcases r.natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e

end PureShimuraBounds.subalgebraInProof_2
