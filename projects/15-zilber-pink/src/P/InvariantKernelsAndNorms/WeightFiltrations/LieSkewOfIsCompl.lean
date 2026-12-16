import P.InvariantKernelsAndNorms.WeightFiltrations.UncurryCastEqZero
import P.InvariantKernelsAndNorms.WeightFiltrations.SmulLieLieSkew

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
open N.A (submoduleInProof_323 subalgebraInProof_22 ev jMemSubmoduleMatrix addSubgroupToAffine ConstVarSaturationData SubalgebraInsertCondition recInl)
open Module (finrank)
variable {n : ℕ} {D : Dt} {x u E w h : MatrixMvPolynomialCondition D.n ℝ} {P : memPts D.n} {T : ℝ} {S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)}

theorem traceDivisibility {f : Module.End ℝ (MatrixMvPolynomialCondition D.n ℝ)} (k : ∀ v ∈ laurentSeries D.n, f v ∈ laurentSeries D.n) : ∃ m : ℤ, LinearMap.trace ℝ _ f = m := by
  choose m hm using fun i => elimEqM (P := 1) (k _ (elimMemLaurentSeries (P := 1) i)) i
  exact ⟨∑ i, m i, by simp only [LinearMap.trace_eq_matrix_trace ℝ (elimInProof_5 1), trace, diag, LinearMap.toMatrix_apply, hm, Int.cast_sum]⟩

theorem continuousLinearMapProj (r : recInl (N.endInProof.matrixZMod D) S) : ∃ π : Module.End ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ v ∈ laurentSeries D.n, π v ∈ laurentSeries D.n) ∧
    ∀ v, π v ∈ S ∧ (v ∈ S → π v = v) := by
  obtain ⟨S', c⟩ := S.exists_isCompl
  obtain ⟨q, hq⟩ : ∃ q : MatrixMvPolynomialCondition D.n ℤ →ₗ[ℤ] MatrixMvPolynomialCondition D.n ℝ, ∀ a, q a = 0 ↔ cardIdentity_2 a ∈ S :=
    ⟨((LinearMap.ofIsCompl c 0 S'.subtype).toAddMonoidHom.comp (mkCardIdentity _)).toIntLinearMap, fun a => by
      obtain ⟨s, p, t, p', e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := cardIdentity_2 a)))
      show LinearMap.ofIsCompl c 0 S'.subtype (cardIdentity_2 a) = 0 ↔ _
      rw [← e, map_add, LinearMap.ofIsCompl_apply_left c ⟨s, p⟩, LinearMap.ofIsCompl_apply_right c ⟨t, p'⟩, add_mem_cancel_left p,
        LinearMap.zero_apply, zero_add]
      exact ⟨fun z => (show t = 0 from z) ▸ zero_mem _, fun z => Submodule.disjoint_def.1 c.1 t z p'⟩⟩
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨A, e⟩ : ∃ A : FlipCondition D.n ℤ, ∀ a, A *ᵥ a = a - g (q.rangeRestrict a) :=
    ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ q.rangeRestrict), fun a => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩
  refine ⟨(A.map (Int.cast : ℤ → ℝ)).mulVecLin, fun _ => laurentSeriesMembership_3 A, fun v => ⟨?_, fun m =>
    (submoduleIff (W := LinearMap.eqLocus _ LinearMap.id)).2 (fun b p => ?_) ((N.endInProof.submoduleEqS_2 r).ge m)⟩⟩
  · rw [← (elimInProof_5 1).sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, elimEqCardIdentity, mulVecLin_apply, ← cardIdentityCast, e]
    exact Submodule.smul_mem _ _ ((hq _).1 ((map_sub _ _ _).trans (sub_eq_zero.2
      (congrArg Subtype.val (LinearMap.congr_fun hg (q.rangeRestrict _))).symm)))
  · obtain ⟨B, k⟩ := matrixIdentity_153 (t := of fun i _ => b i) (q := ∏ i, (b i).den) fun i _ =>
      Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
    have k1Impl : cardIdentity_2 B.diag = ((∏ i, (b i).den : ℕ) : ℝ) • isAdicCompleteIdeal b := funext fun i => (cardIdentityIdentity_2 _ i).trans (congrFun₂ k i i)
    have k2Impl := cardIdentityCast A B.diag
    rw [e, show q.rangeRestrict B.diag = 0 from Subtype.ext ((hq _).2 (k1Impl ▸ S.smul_mem _ p)), map_zero, sub_zero, k1Impl,
      mulVec_smul] at k2Impl
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (b i).den_ne_zero)) k2Impl).symm

variable (D) in
def subgroupInProof_8 (x : MatrixMvPolynomialCondition D.n ℝ) (A : ℝ) (S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) : Prop :=
  ∃ s : Set (MatrixMvPolynomialCondition D.n ℝ), (∀ v ∈ s, v ∈ laurentSeries D.n ∧ 𝐐[D, x] v v ≤ A) ∧ S = Submodule.span ℝ s
theorem subgroupInProof_8.mono {A B : ℝ} (g : subgroupInProof_8 D x A S) (l : A ≤ B) : subgroupInProof_8 D x B S :=
  g.imp fun _ a => ⟨fun v m => (a.1 v m).imp_right l.trans', a.2⟩
theorem subgroupInProof_8.map (t : 2 ≤ T) {f : Module.End ℝ (MatrixMvPolynomialCondition D.n ℝ)} {i j : ℕ} (g : subgroupInProof_8 D x (T ^ i) S)
    (k : ∀ v ∈ laurentSeries D.n, f v ∈ laurentSeries D.n ∧ 𝐐[D, x] (f v) (f v) ≤ T ^ j * 𝐐[D, x] v v) (N : ℕ) :
    subgroupInProof_8 D x (T ^ (i + j * N)) (S.map (f ^ N)) := by
  obtain ⟨s, a, rfl⟩ := g
  refine ⟨_, Set.forall_mem_image.2 fun v m => ?_, Submodule.map_span _ _⟩
  induction N with
  | zero => exact a v m
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨(k _ ih.1).1, (k _ ih.1).2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩

def e3Impl (n : ℕ) : ℕ := 1 + (4 * n + 5 + eeImpl n + 1 + 1) * n * 4
theorem gen {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ} (Z : TotalDegreeCondition (mvPolynomialIff D) (matrixGtEval D x) (elimInProof_5 P) a ψ h γ) (B : MatrixEncardCondition D x P T) (l : D.n ≤ n)
    (R : ConstVarSaturationData (matrixGtEval D x) x E w) (i : subalgebraInProof_22 w) (st : ∀ z ∈ submoduleInProof_29 (elimInProof_5 P) a 0, SubalgebraInsertCondition z (ev w 2)) (finrankIdentity_2 : recInl (N.endInProof.matrixZMod D) (ev w 2)) (m : ℤ) :
    subgroupInProof_8 D x (T ^ e3Impl n) (submoduleInProof_323 w m) := by
  have M := (denProdPos D).existsFiniteDimensionalFinrank x B.1
  have C := Z.C
  have t := B.2.1
  obtain ⟨φ, r⟩ := N.endInProof.rtImpl (D := D)
  choose π p1 p2 using fun m => continuousLinearMapProj (N.A.recInlSubmodule M R i r (fun φ ψ u x z => (TorCondition.mulVecDotProductEq_3 _ _).trans (by
    rw [traceIdentityTraceMulCommEq, matrixMatrixEq_4, show mvPolynomialIff D (isAdicCompleteIdeal (ψ ∘ u)) x = 0 from z, map_zero, Rat.cast_zero])) finrankIdentity_2 m)
  have finsuppStrictBound : submoduleInProof_29 (elimInProof_5 P) a 0 ≤ submoduleInProof_323 w 0 := fun z k => (N.A.submoduleIff_38 M R i).2 (st z k)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin D.n), ∀ j, j ∈ s ↔ 0 ≤ a (some j) := ⟨Finset.univ.filter fun j => 0 ≤ a (some j), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j ∈ s, mvPolynomialIff D (elimInProof_5 P j) w • totalDegreeEqElim P j := ⟨_, rfl⟩
  have u1 : u ∈ laurentSeries D.n := hu ▸ sum_mem fun j k => laurentSeriesMembership_2 (by
    rw [N.A.linearMapIdentity_19 M R i p2 (finsuppStrictBound (antitoneSubmodule ((hs j).1 k) (submoduleMembership_8 j)))]
    exact traceDivisibility fun v q => laurentSeriesMembership (elimMemLaurentSeries j) (sub_mem (sub_mem (add_mem (add_mem (add_mem (p1 2 v q) (p1 1 v q)) (p1 0 v q))
      (p1 (-1) v q)) q) q)) (cardIdentityMemLaurentSeries _)
  have primrecGtUnpair : u - matrixIdentity_10 D • w ∈ submoduleInProof_29 (elimInProof_5 P) a 1 := by
    rw [N.A.sumIdentity_337 C (matrixIdentityIdentity_6 (P := P)), ← Finset.sum_add_sum_compl s, hu, sub_add_cancel_left, neg_mem_iff]
    exact sum_mem fun j k => Submodule.smul_mem _ _ (antitoneSubmodule (by have := mt (hs j).2 (Finset.mem_compl.1 k); omega) (submoduleMembership_55 Z j))
  have ofRealIdentity_5 := (R.ofRealIdentity_5 M).trans ((negMulNegMulAssocLe (yMemPts B.1)).trans (powBoundInProof_40 l t))
  have univPiFinset : (-4) ^ 2 ≤ T ^ 4 := by linarith [pow_le_pow_left₀ zero_le_two t 4]
  have hPowEqMapPow : 𝐐[D, x] w w ≤ T ^ (4 + (n + n)) := by
    rw [R.eq, matrixIdentity_39]
    exact forallFinTwoSignIdentityMap t univPiFinset ((C.mvPowerSeriesDvdDiagonal _ _).trans (forallFinTwoSignIdentityMap t ofRealIdentity_5 ((C.matrixIdentity_166 _ _).trans_le ofRealIdentity_5) (C.valueNonneg_12 _))) (C.valueNonneg_12 _)
  have wittVector : 𝐐[D, x] u u ≤ T ^ (4 * n + 5 + eeImpl n) := hu ▸ (C.matrixLeCard_4 fun j _ => (matrixIdentity_39 _ _).trans_le (forallFinTwoSignIdentityMap t ((C.matrixInProof_58 _ _).trans
    (forallFinTwoSignIdentityMap t (B.ackMembership j) hPowEqMapPow (C.valueNonneg_12 _))) ((B.evalIdentity_3 l).2 j) (C.valueNonneg_12 _))).trans ((forallFinTwoSignIdentityMap t (powBoundInProof_67 t (Nat.cast_nonneg _)
      (powBoundInProof_40 ((Finset.card_le_univ s).trans ((Fintype.card_fin _).trans_le l)) t)) le_rfl (by positivity)).trans (idealBound t (by omega)))
  obtain ⟨v1, v2, -⟩ := N.A.submoduleIdentity_81 M R i
  have top : subgroupInProof_8 D x (T ^ 1) ⊤ := ⟨_, Set.forall_mem_range.2 fun j => ⟨elimMemLaurentSeries j, B.ackMembership j⟩, (elimInProof_5 P).span_eq.symm⟩
  have step : ∀ k : ℕ, k ≤ 4 → subgroupInProof_8 D x (T ^ (1 + (4 * n + 5 + eeImpl n + 1 + 1) * n * k)) (submoduleInProof_323 w (k - 2)) := fun k q => by
    induction k with
    | zero => exact (v2 ((0 : ℕ) - 2) (by norm_num)).symm ▸ top
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 2 = k - 2 + 1 by omega, (N.A.submoduleDual_2 M R i).1.evalDistinct (N.A.submoduleInProof_356 i) matrixIdentityNeZero_2 (finsuppStrictBound (antitoneSubmodule zero_le_one primrecGtUnpair))
        (Z.F.aevalEqZero_2 fun b v m => antitoneSubmodule (add_comm b 1).le (Z.F.colIdentity _ _ _ primrecGtUnpair _ m)), add_sub_cancel]
      refine ((ih (by omega)).map t (j := 4 * n + 5 + eeImpl n + 1 + 1) (fun v m => ?_) _).mono (idealBound t ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LieAlgebra.ad_apply]
        refine ⟨sub_mem (laurentSeriesMembership u1 m) (laurentSeriesMembership_2 ⟨(k - 2) * (isKillingDistinct D.L ℤ).det, by rw [Int.cast_mul, matrixIdentity_10]⟩ m), (C.matrixGt_4 _ _).trans ?_⟩
        have k4 : (k : ℝ) ≤ 4 := by exact_mod_cast k.le_succ.trans q
        have d := linearMapAddApply t wittVector (((mul_pow ((k - 2 : ℤ) : ℝ) _ 2).trans_le (forallFinTwoSignIdentityMap t (le_trans (by
          push_cast; nlinarith [k.cast_nonneg (α := ℝ)]) univPiFinset) (B.evalIdentity_3 l).1 (sq_nonneg _))).trans (idealBound t (by omega)))
        rw [matrixIdentity_39]
        linarith [mul_le_mul_of_nonneg_right (linearMapAddApply t d d) (C.valueNonneg_12 v), C.mvPowerSeriesDvdDiagonal u v]
      · rw [Module.finrank_fin_fun, mul_add_one, add_assoc 1]
        gcongr
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ (m + 2).toNat ≤ 4 ∧ m = (m + 2).toNat - 2) with q | q | ⟨q, e⟩
  · exact ⟨∅, by simp, (v1 m q).trans Submodule.span_empty.symm⟩
  · exact v2 m q ▸ top.mono (idealBound t (Nat.le_add_right _ _))
  · rw [e]
    exact (step _ q).mono (idealBound t (by rw [e3Impl]; gcongr))

theorem existsBallG (m : x ∈ D.X) (l : D.n ≤ n) (t : 2 ≤ T) {e : ℕ} (g : subgroupInProof_8 D x (T ^ e) S) (k : u ∈ S) : ∃ (m : ℕ) (N : Fin m → MatrixMvPolynomialCondition D.n ℤ),
    LinearIndependent ℤ N ∧ S = Submodule.span ℝ (Set.range fun j => cardIdentity_2 (N j)) ∧
      ∀ j, 𝐐[D, x] (cardIdentity_2 (N j) - u) (cardIdentity_2 (N j) - u) ≤ T ^ (2 + (n + n + e) + 1 + 1) := by
  obtain ⟨s, a, rfl⟩ := g
  obtain ⟨f, f1, f2, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨μ, b⟩ := addNotMemInsert m (fun j => (a _ (f1 j)).2) (Submodule.smul_mem _ (2 : ℝ)⁻¹ (f2.ge k))
  choose N hN using fun j => add_mem (laurentSeriesMembership_2 (c := 2) ⟨2, by norm_num⟩ (sum_mem (t := Finset.univ) fun i _ =>
    laurentSeriesMembership_2 ⟨μ i, rfl⟩ (a _ (f1 i)).1)) (a _ (f1 j)).1
  replace hN : ∀ j, cardIdentity_2 (N j) = _ := hN
  have li : LinearIndependent ℝ fun j => cardIdentity_2 (N j) := Fintype.linearIndependent_iff.2 fun g z => by
    have k1Impl := Fintype.linearIndependent_iff.1 f3Impl (fun i => (∑ j, g j) * (2 * μ i) + g i) (by
      simpa only [hN, smul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul] using z)
    have k2Impl : (∑ j, g j) * ((2 * ∑ i, μ i + 1 : ℤ) : ℝ) = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => k1Impl i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      push_cast
      linarith
    simpa only [(mul_eq_zero.1 k2Impl).resolve_right (Int.cast_ne_zero.2 (by omega)), zero_mul, zero_add] using k1Impl
  have C := addBound_2 m
  refine ⟨_, N, .of_comp (mkCardIdentity _).toIntLinearMap (li.restrict_scalars' ℤ), (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card li).trans (Fintype.card_fin _))).symm, fun j => ?_⟩
  · rw [hN]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f1 i))))
      (Submodule.subset_span (f1 j))
  · have d := linearMapAddApply t (forallFinTwoSignIdentityMap t (pow_le_pow_left₀ zero_le_two t 2) (b.trans (forallFinTwoSignIdentityMap t (powBoundInProof_67 t (Nat.cast_nonneg _) (powBoundInProof_40 ((Fintype.card_fin _).trans_le
      ((Submodule.finrank_le _).trans ((Module.finrank_fin_fun ℝ).trans_le l))) t)) le_rfl (by positivity))) (C.valueNonneg_12 _))
      ((a _ (f1 j)).2.trans (idealBound t (by omega)))
    rw [hN, show (2 : ℝ) • ∑ i, (μ i : ℝ) • f i + f j - u = (2 : ℝ) • (∑ i, (μ i : ℝ) • f i - (2 : ℝ)⁻¹ • u) + f j by module]
    refine (C.addIdentity_46 _ _).trans ?_
    rw [matrixIdentity_39]
    linarith [linearMapAddApply t d d]

def differentiableOnIdentity_2 {W : ℤ → Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (m0 : x ∈ D.X) (R : ConstVarSaturationData (matrixGtEval D x) x E w) (F : dualNumber W) (F' : Dual (mvPolynomialIff D) W)
    (st : ∀ z ∈ W 0, SubalgebraInsertCondition z (ev w 2)) {m : ℕ} {ν : Fin m → MatrixMvPolynomialCondition D.n ℤ} (li : LinearIndependent ℤ ν)
    (hN : ∀ j, cardIdentity_2 (ν j) ∈ addSubgroupToAffine (mvPolynomialIff D) (matrixGtEval D x) x w 0) : D.IsCompactIndLinearIndependentYData :=
  ⟨m, ν, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, li, N.endInProof.mvPolynomialNeAeval (denProdPos D) m0 R hN,
    ((denProdPos D).algebIdentity m0 R F F' st).elim fun _ valuationLtOne => N.endInProof.aIdentity (denProdPos D) m0 R hN valuationLtOne N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity, 0, fun _ _ _ h => h.elim⟩

theorem mulPosCastPos : MatrixConditionLieCondition := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + e3Impl n) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g isHomogeneousIdentity => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := elimEqInl g
  have M := (denProdPos D).existsFiniteDimensionalFinrank x B.1
  have C := Z.C
  have t := B.2.1
  have g0Impl := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.endInProof.rtImpl (D := D)
  obtain ⟨_, e, b, -, O, F, -, b1Impl, b2Impl, b3Impl⟩ := (denProdPos D).fieldIdentity r Z.F Z.D
    (fun b => submoduleIdentity_40 (P := P) a b ▸ fun φ _ m => submoduleMembership (toRMemSubmodule.1 m φ)) B.1
  obtain ⟨st, finrankIdentity_2⟩ := b3Impl Finset.univ (by simp)
  have R := O.triImpl M F Finset.univ
  have submoduleInProof_59 := F.submoduleInProof_59 Finset.univ
  have e1 : ∑ i, e i ∈ submoduleInProof_29 (elimInProof_5 P) a 1 := sum_mem fun i _ => antitoneSubmodule (b1Impl i).1 (b1Impl i).2.2.1
  replace b2Impl := b2Impl.1
  rw [Finset.sum_add_distrib, ← map_sum] at b2Impl
  generalize ∑ i, e i = E, N.A.frameInProof.submoduleSubmodule e (matrixGtEval D x ∘ e) Finset.univ = w at R submoduleInProof_59 st finrankIdentity_2 e1 b2Impl
  have mvPolynomialInProof : ∀ j, matrixGtEval D x (κ j) = -κ j := fun j => lieIff_2.1 (isHomogeneousIdentity.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.vEqZero M (τ := τ) mvPolynomialInProof (fun j => by
    have := (isHomogeneousIdentity.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) isHomogeneousIdentity.killingFormEqZero
  rw [← isHomogeneousIdentity.sum] at f1 f2
  have key : ∀ g, N.IsUnitCondition D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.toPIdentity C Z.F Z.D ?_ e1 (Z.evalGt g0Impl ?_) b2Impl
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.aIdentity (by rw [← mulVec_smul, ← (f1 j).1, colIdentityVecMulTransposeEq u, q]) (isHomogeneousIdentity.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [colIdentityVecMulTransposeEq u, q, mulVec_zero, mulVec_sub, mulVec_add, ← mulVecAddMulVecSmulEq u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, matrixGtEval D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact iffMatrixAddMulVec.1 p
  have mvPolynomialIff : matrixGtEval D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, mvPolynomialInProof, Finset.sum_neg_distrib]
  have e2 : E - matrixGtEval D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have analyticAtInProof := (R.analyticAtInProof M (jMemSubmoduleMatrix.2 R.top)).2
    have l1 := congrArg (matrixGtEval D x) analyticAtInProof
    have l2Impl := sq _ mvPolynomialIff
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, analyticAtInProof, l1] at l2Impl
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • l2Impl
  have G := gen Z B l R submoduleInProof_59 st finrankIdentity_2
  have evalEqSuccAbove : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [jMemSubmoduleMatrix, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, finrankEqProd⟩ := existsBallG B.1 l t ((N.A.submoduleIdentity_81 M R submoduleInProof_59).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (jMemSubmoduleMatrix.2 R.top))
  rw [← hδ] at finrankEqProd
  have matrixLog := (negMulNegMulAssocLe (yMemPts B.1)).trans (powBoundInProof_40 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, cardIdentity_2 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (forallFinTwoSignIdentityMap t t2 (forallFinTwoSignIdentityMap t (finrankEqProd j) matrixLog (C.valueNonneg_12 _)) (mul_nonneg (C.valueNonneg_12 _) (C.valueNonneg_12 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have quantitativeInProof_4 : ∀ j, 𝐐[D, x] (cardIdentity_2 (ν j)) (cardIdentity_2 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := linearMapAddApply t (i := 2 * δ + 3 * n + 8) ((finrankEqProd j).trans (idealBound t (by omega))) ((forallFinTwoSignIdentityMap t (forallFinTwoSignIdentityMap t t2 (powBoundInProof_67 t p.le le_rfl) (sq_nonneg _))
      ((R.ofRealIdentity_5 M).trans matrixLog) (C.valueNonneg_12 _)).trans (idealBound t (by omega)))
    have := C.addIdentity_46 (cardIdentity_2 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, matrixIdentity_39, mul_pow, neg_sq] at this
    linarith [linearMapAddApply t d d]
  refine ⟨fun j => (Z.aIdentity (f1 j).1 (isHomogeneousIdentity.pos j).1).2 fun z => (isHomogeneousIdentity.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨differentiableOnIdentity_2 B.1 R Z.F Z.D st li fun j => (N.A.xDistinct_4 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (iffMulVecLinApplyMulVecNeg (yMemPts B.1)).2 mvPolynomialIff⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using isHomogeneousIdentity.subalgebraGt 1, fun v => (evalEqSuccAbove v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (matrixIdentity_37 _ _).trans_le ((quantitativeInProof_4 j).trans (idealBound t (by omega)))⟩, fun α s0 u primrecGtUnpair ⟨q, q0, q1Impl, d⟩ wittVector u4 => ?_⟩
  · rw [← sq _ (mvPolynomialInProof j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨cardIdentity_2 ⁻¹' S, fun v m => (matrixIdentity_37 _ _).trans_le ((s1 _ m).2.trans (idealBound t (by omega))), (N.A.submoduleIdentity_94 submoduleInProof_59 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := cardIdentity_2) fun v m => (s1 v m).1]
  · have k1Impl := (evalEqSuccAbove E).1 (jMemSubmoduleMatrix.2 R.top)
    have k2Impl := C.lieNegLieEq mvPolynomialIff (k1Impl.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, k1Impl, k2Impl, neg_one_smul, lie_neg, neg_neg]
  replace wittVector : matrixInProof_6 α *ᵥ x = x := wittVector
  have a1 := key _ u.1 wittVector u4
  have a2 : ∀ v, 𝐐[D, x] (v + matrixInProof_6 α *ᵥ v) (v + matrixInProof_6 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := idealIdentityMulVecMulVecEq u.1 x v v
    rw [wittVector] at this
    linarith [C.addIdentity_46 v (matrixInProof_6 α *ᵥ v)]
  have a3 : matrixInProof_6 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, colIdentityVecMulTransposeEq u.1, ← mulVecAddMulVecSmulEq u.1, wittVector, a1]
  have subalgebraInProof_4 : E ≠ 0 := fun z => (isHomogeneousIdentity.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have k1Impl := (isHomogeneousIdentity.pos ⟨0, s0⟩).2.2.2
    have k2Impl := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at k2Impl
    replace k2Impl := k2Impl.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (isHomogeneousIdentity.killingFormEqZero ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at k1Impl
    rw [← sq _ (mvPolynomialInProof _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from k1Impl, ← k2Impl, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => subalgebraInProof_4 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (jMemSubmoduleMatrix.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (laurentSeriesMembership_2 (c := q) ⟨q, rfl⟩ (cardIdentityMemLaurentSeries (ν j))) (matrixMemLaurentSeries d (cardIdentityMemLaurentSeries (ν j)))
  replace hV : cardIdentity_2 V = (q : ℝ) • (cardIdentity_2 (ν j) + matrixInProof_6 α *ᵥ cardIdentity_2 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : cardIdentity_2 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (jMemSubmoduleMatrix.2 (by
    rw [← mulVec_smul, ← jMemSubmoduleMatrix.1 (nm j), colIdentityVecMulTransposeEq u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.xDistinct_4 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = cardIdentity_2 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show cardIdentity_2 V - _ = (q : ℝ) • (z + matrixInProof_6 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, matrixIdentity_39]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.valueNonneg_12 x)) (sq_nonneg (q : ℝ))])
  refine ⟨differentiableOnIdentity_2 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 subalgebraInProof_4
    ((congrArg cardIdentity_2 z).trans (map_zero (mkCardIdentity _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show matrixInProof_6 α *ᵥ cardIdentity_2 V = cardIdentity_2 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← matrixIdentity_125, primrecGtUnpair, show matrixInProof_6 1 = 1 from matrixEqOne, one_mulVec, add_comm]
  have gLePow : cardIdentity_2 V ∈ submoduleInProof_29 (elimInProof_5 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.submoduleDual_2 M R submoduleInProof_59).2 0 z).1
    ((N.A.submoduleIff_38 M R submoduleInProof_59).2 (st z k)) _ (N.A.xMemSubmodule_6 (by norm_num) (jMemSubmoduleMatrix.1 v1)))
  have isDedekindDomainHeightOneSpectrum := totalDegreeIffEval Z gLePow fun i k => (Z.completionIdentity i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (cardIdentity_2 V) (cardIdentity_2 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, matrixIdentity_39]
    exact (forallFinTwoSignIdentityMap t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 q1Impl) 2) ((a2 _).trans (forallFinTwoSignIdentityMap t (i := 2) (by linarith) (quantitativeInProof_4 j) (C.valueNonneg_12 _)))
      (C.valueNonneg_12 _)).trans (idealBound t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at isDedekindDomainHeightOneSpectrum
  refine le_trans ?_ (isDedekindDomainHeightOneSpectrum.trans v6)
  rw [matrixIdentity_37]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((addBound_2 ((denProdPos D).mem _ _ B.1)).valueNonneg_12 _)

theorem lieSkew : FilterSubsemiringDepCondition := fun _ _ => mulPosCastPos

end PureShimura.InvariantKernel.U
