import P.MixedShimuraVarieties.MixedSiegelBounds.WithReducibleToRows
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec
import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ProjectiveVarietiesImpl
open Matrix Complex MvPolynomial Filter Topology
open SiegelModularVarieties OptimalSubvarieties SiegelModularVarieties.MumfordTateBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}

def AevalMatrixCondition (M : ℕ) (P : MvPolynomial (elimAddCases g r M) ℂ) : Set (W g r) := {w | ∃ T, ValuationSubmonoidCondition w T ∧ eval (OptimalSubvarieties.co M T) P = 0}

theorem ValuationSubmonoidCondition.eq (h1 : coefficientNormImpl) (expLeNorm : MorGtIsSymmCondition) {w : W g r} {ε : ℝ} (c : addSubgroupLam ε w.1) {T T'} (h : ValuationSubmonoidCondition w T) (h' : ValuationSubmonoidCondition w T') : T' = T := by
  rw [← ((expLeNorm g r).1 T h.1).1, ← ((expLeNorm g r).1 T' h'.1).1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2,
    isUnitMulLeftCancelEq h1 h.2.1.1 h'.2.1.1 (existsIsUnitFactorial_5 h1 c h.2.1 h'.2.1.2)]

theorem isOpenMemTarget {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : ∀ᶠ T' in 𝓝 T, T'ᵀ = T' → T' ∈ detEqUniv g r :=
  ((((continuous_id.matrix_submatrix (Fin.castAdd r) (Fin.castAdd r)).matrix_map continuous_im).tendsto T).eventually
    (matrixPosDef_4 h.2.2)).mono fun _ k s => ⟨s, IsSymm.submatrix s _, k ((IsSymm.submatrix s _).map _)⟩

theorem analyticAtGtMatrix (b1Impl : B1Impl) (P : MvPolynomial (elimAddCases g r M) ℂ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F : α → Pt (g + r)} {x : α} (hF : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (h : F x ∈ detEqUniv g r) :
    AnalyticAt ℂ (fun y => eval (OptimalSubvarieties.co M (F y)) P) x :=
  (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (f := fun y => OptimalSubvarieties.co M (F y)) (analyticAt_pi_iff.2 fun _ =>
    (((b1Impl g r).1 _ h).2.2.1 _).comp (f := fun y i j => F y i j) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hF i)))

theorem evalIff_37 {𝒯} (b : OffMonoBaseVarTData g r M 𝒯) {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) {P : MvPolynomial (elimAddCases g r M) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) : ∃ P' : MvPolynomial (elimAddCases g r M) ℂ, P'.IsHomogeneous e ∧ ∀ T ∈ detEqUniv g r,
      arithmeticActionImpl γ.1 T ∈ detEqUniv g r → (eval (OptimalSubvarieties.co M (arithmeticActionImpl γ.1 T)) P' = 0 ↔ eval (OptimalSubvarieties.co M T) P = 0) := by
  obtain ⟨n, n0, H⟩ := b.mono
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  refine ⟨aeval (fun k => C (ζ k)⁻¹ * X (k.1, π k.1 k.2)) P, by
    simpa using hP.aeval _ fun k => (isHomogeneous_X ℂ _).C_mul _, fun T hT hT' => ?_⟩
  obtain ⟨s, -, hs⟩ := H T hT
  obtain ⟨c, hc⟩ := (b.off _ hT').2 none
  have s0 : s ≠ 0 := fun e => hc (by simpa [e] using hs (none, (π none).symm c))
  rw [← mul_eq_zero_iff_left (b := eval _ P) (pow_ne_zero e s0), ← linearIndependentGtSubmodule hP, aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁,
    aeval_eq_eval]
  refine Eq.congr_left (congrArg (eval · P) (funext fun k => ?_))
  have : ζ k ≠ 0 := fun e => by simpa [e, n0.ne'] using z k
  simp only [map_mul, eval_C, eval_X, aeval_eq_eval, hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem smulEqZeroIffRightSubNeZero {w u : W g r} {T} {a b : ℝ} (n : a ≠ b) (h : ValuationSubmonoidCondition (w + a • u) T) (h' : ValuationSubmonoidCondition (w + b • u) T) (s : ℝ) :
    ValuationSubmonoidCondition (w + s • u) T := by
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {x y : V}, x + a • y = x + b • y → y = 0 := fun e =>
    (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 (by rw [sub_smul, add_left_cancel e, sub_self])
  have k1Impl := k (h.2.2.1.symm.trans h'.2.2.1)
  have k2Impl := k (Matrix.map_injective ofReal_injective (h.2.2.2.symm.trans h'.2.2.2))
  have e : ∀ c : ℝ, ofRealIdentity (rankLeMinpoly T) * (w + c • u).1 = (w + c • u).1 * ofRealIdentity (rankLeMinpoly T) ↔
      ofRealIdentity (rankLeMinpoly T) * w.1 - w.1 * ofRealIdentity (rankLeMinpoly T) + c • (ofRealIdentity (rankLeMinpoly T) * u.1 - u.1 * ofRealIdentity (rankLeMinpoly T)) = 0 := fun c => by
    rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have k3 := k (((e a).1 h.2.1.2).trans ((e b).1 h'.2.1.2).symm)
  exact ⟨h.1, ⟨h.1.2, (e s).2 (by simpa [k3] using (e a).1 h.2.1.2)⟩, by simpa [k1Impl] using h.2.2.1, by
    simpa [k2Impl] using h.2.2.2⟩

variable (f : MumfordTateBounds.Frame) (expLeNorm : MorGtIsSymmCondition) (b1Impl : B1Impl) (withReducibleInProof_6 : SiegelOptimalBounds.AnalyticAtNhdsCondition)
include f expLeNorm b1Impl withReducibleInProof_6

theorem addMembership_23 {P : MvPolynomial (elimAddCases g r M) ℂ} {w u : W g r} {ε : ℝ} (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, addSubgroupLam ε (w + s • u).1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ s' in 𝓝 s, w + s' • u ∈ AevalMatrixCondition M P) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ AevalMatrixCondition M P := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (f := fun s : ℝ =>
    ((Fintype.card (idealMvPowerSeries_2 g) : ℝ) - ((w.1 + s • u.1) * (w.1 + s • u.1)).trace) / (2 * ε))
    ((continuous_const.sub (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  let Φ : ℝ × Pt g → Pt (g + r) := fun p => mvPolynomialEqAeval p.2 (w + p.1 • u).2.1 (matrixInProof_12 (w + p.1 • u).2.2)
  have actionInProof_14 : Continuous Φ := (expLeNorm g r).2.2.2.2.2.1.comp (f := fun p : ℝ × Pt g => (p.2, (w + p.1 • u).2.1,
    matrixInProof_12 (w + p.1 • u).2.2)) (continuous_snd.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.matrix_map (by fun_prop) continuous_ofReal)))
  have cm : Continuous (algebraMapLeMul (G := g + r)) := continuous_matrix fun i j => continuous_apply _
  have K := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (existsValuationSubringAlgebraMap f.hL1Impl b)).inter_right
    (isClosed_eq actionInProof_14.matrix_transpose actionInProof_14)).image (f := fun p => Sum.elim (fun _ : Unit => (p.1 : ℂ)) (padicIntIffValuation (Φ p)))
    (continuous_pi (by
      rintro (_ | q)
      exacts [continuous_ofReal.comp continuous_fst, actionInProof_14.matrix_elem _ _]))
  refine intermediateFieldIdentity (Z := {s | w + s • u ∈ AevalMatrixCondition M P}) (fun s _ H => ?_) hs h
  refine (famInProof_23 withReducibleInProof_6 (.inl ()) (U := {x | algebraMapLeMul x ∈ detEqUniv g r}) (f := fun x => eval (OptimalSubvarieties.co M (algebraMapLeMul x)) P) (cutOutInWeightInl w u) K ?_
    (H.mono ?_)).mono fun s' ⟨x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ => ⟨_, (bifIffProdIdentity f.hL1Impl expLeNorm w u s' x1).1 (x2Impl ▸ powBoundInProof_2), powBoundInProof_8⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : Φ p ∈ detEqUniv g r := ⟨hp.2, by convert hp.1.2.1; ext; simp [Φ, mvPolynomialEqAeval]⟩
    exact ⟨analyticAtGtMatrix b1Impl P (fun i j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : subringMvPolynomial (g + r) => ℂ)
      (.inr (i, j))).analyticAt _) m,
      ((cm.tendsto' _ (Φ p) rfl).eventually (isOpenMemTarget m)).mono fun y hy z => hy z.2.1⟩
  · rintro s' ⟨⟨T, h1, h2⟩, h3⟩
    have h4 := Set.Ioo_subset_Icc_self h3
    have e : Φ (s', rankLeMinpoly T) = T := by
      simp only [Φ, ← h1.2.2.1, ← h1.2.2.2]; exact ((expLeNorm g r).1 T h1.1).1
    refine ⟨_, ⟨(s', rankLeMinpoly T), ⟨⟨h4, h1.1.2, le_trans ((le_div_iff₀' (by linarith [(c s' h4).1])).2
      (mul_assoc 2 ε _ ▸ (c s' h4).valuationLePow f.hL1Impl h1.2.1)) (hb ⟨s', h4, rfl⟩)⟩, by
        show (Φ (s', rankLeMinpoly T))ᵀ = Φ (s', rankLeMinpoly T)
        rw [e]; exact h1.1.1⟩, rfl⟩, rfl, ?_⟩
    beta_reduce
    rw [e]
    exact ⟨(bifIffProdIdentity f.hL1Impl expLeNorm w u s' h1.1).2 h1, h2⟩

attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

omit expLeNorm in
theorem addMembership_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (cn : SubringMvPolynomialCondition_5) {R : ℕ} (lv : subringInProof 6 g M) (finiteTypeEqSpec : repEqTop g r M R) (A : SiegelOptimalBounds.ValuationCondition g M R) {𝒯}
    (b : OffMonoBaseVarTData g r M 𝒯) {P : MvPolynomial (elimAddCases g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R) {w u : W g r}
    (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, addSubgroupLam 1 (w + s • u).1 ∧ (∀ i j, |(w + s • u).1 i j| ≤ R) ∧
      (∀ i j, |(w + s • u).2.1 i j| ≤ R) ∧ ∀ i j, |(w + s • u).2.2 i j| ≤ R) {Q : ℕ} (hQ : SiegelOptimalBounds.E 14 R ≤ Q)
    (h : ∀ k : ℕ, k ≤ Q * Q → w + (k / (Q * Q : ℕ) : ℝ) • u ∈ AevalMatrixCondition M P) : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ AevalMatrixCondition M P := by
  classical
  have expLeNorm := l.extInProof_8
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR A
  obtain ⟨Γ, g1, g2⟩ := valuationIdentity_6 f l.extInProof_10 expLeNorm (A.mono (SiegelOptimalBounds.rBound 1 R)) (SiegelOptimalBounds.cardLeMinpoly 1 ((Nat.le_add_left r g).trans finiteTypeEqSpec.2))
  rw [SiegelOptimalBounds.addIdentity_3] at g1
  obtain ⟨C, hC, c1⟩ : ∃ C, C = SiegelOptimalBounds.iteratedTower (Fintype.card Unit + 40) (R + 2 + Fintype.card Unit + SiegelOptimalBounds.E 9 R) ∧
      Γ.card * C ≤ Q := ⟨_, rfl, le_trans (SiegelOptimalBounds.polynomialIdentity_2 (k := 13) hR ((SiegelOptimalBounds.Le.subInProof_2 g1).mul fun h =>
    (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by simp) _).trans (SiegelOptimalBounds.succPowLePowRightLe 98 (SiegelOptimalBounds.polynomialIdentity_2 (k := 12) hR (by
      rw [Fintype.card_unit]; have := SiegelOptimalBounds.rBound 12 R; have := SiegelOptimalBounds.up (k := 12) (le_refl (SiegelOptimalBounds.E 9 R)); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))))) hQ⟩
  have IsNoetherianRingIsAlgebraicCondition : 0 < Q := lt_of_lt_of_le (show 0 < 65536 by norm_num) ((hR.E 14).mono hQ)
  have LatticeSubmoduleCondition : 0 < Q * Q := Nat.mul_pos IsNoetherianRingIsAlgebraicCondition IsNoetherianRingIsAlgebraicCondition
  obtain ⟨N, hN⟩ : ∃ N, N = Q * Q := ⟨_, rfl⟩
  rw [← hN] at h LatticeSubmoduleCondition
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 LatticeSubmoduleCondition
  have I : ∀ k : ℕ, k ≤ N → (k / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg inlInr_2.le, div_le_one_of_le₀ (Nat.cast_le.2 hk) inlInr_2.le⟩
  choose! T t1 t2 using h
  choose! γ a1 a2 a3 using fun k (hk : k ≤ N) => g2 (T k) (t1 k hk).1 (by
    have k1Impl := (c _ (I k hk)).1.valuationLePow f.hL1Impl (t1 k hk).2.1
    have k2Impl := (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => spanLeCard_2 (c _ (I k hk)).2.1 (c _ (I k hk)).2.1 i i))
    have k3 := ((f.hL1Impl g).1 _ (t1 k hk).1.2).2.2.1.posSemidef.trace_nonneg
    rw [nsmul_eq_mul, Finset.card_univ] at k2Impl
    refine le_trans ?_ ((add_le_add_right k2Impl (Fintype.card (idealMvPowerSeries_2 g))).trans (SiegelOptimalBounds.xBound_8 hR (by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := le_refl R; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)))
    exact le_trans (by linarith! [k3]) (k1Impl.trans_eq (sub_eq_add_neg _ _)))
    (fun i j => (t1 k hk).2.2.1 ▸ SiegelOptimalBounds.xBound_4 1 ((c _ (I k hk)).2.2.1 i j))
    fun i j => (t1 k hk).2.2.2 ▸ SiegelOptimalBounds.xBound_4 1 ((c _ (I k hk)).2.2.2 i j)
  obtain ⟨δ, -, hδ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range (N + 1)) (t := Γ)
    (f := γ) (n := C * Q) (fun k hk => a1 k (Finset.mem_range_succ_iff.1 hk)) (by
      rw [Finset.card_range, hN, ← mul_assoc]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ c1))
  generalize hS : (Finset.range (N + 1)).filter (γ · = δ) = S at hδ
  replace hS : ∀ k ∈ S, k ≤ N ∧ baseVarInProof δ ∧ MorGtSubringCondition (arithmeticActionImpl δ.1 (T k)) := fun k hk => by
    obtain ⟨x, rfl⟩ := Finset.mem_filter.1 (hS ▸ hk)
    have := Finset.mem_range_succ_iff.1 x
    exact ⟨this, a2 k this, a3 k this⟩
  obtain ⟨k₀, mvPolynomialInProof⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hδ)
  have i := (hS _ mvPolynomialInProof).2.1
  by_cases inj : Set.InjOn (fun k => arithmeticActionImpl δ.1 (T k)) S
  swap
  · simp only [Set.InjOn, not_forall] at inj
    obtain ⟨k, hk, k', hk', e, n⟩ := inj
    have := congrArg (arithmeticActionImpl δ⁻¹.1) e
    rw [arithmeticActionIdentity_2 G l i (t1 k (hS k hk).1).1, arithmeticActionIdentity_2 G l i (t1 k' (hS k' hk').1).1] at this
    exact fun s _ => ⟨_, smulEqZeroIffRightSubNeZero (by simpa [div_left_inj' inlInr_2.ne'] using n) (t1 k (hS k hk).1)
      (this ▸ t1 k' (hS k' hk').1) s, t2 k (hS k hk).1⟩
  obtain ⟨w', u', mv⟩ := move f l.extInProof_10 expLeNorm i w ((N : ℝ)⁻¹ • u)
  simp only [smul_smul, ← div_eq_mul_inv] at mv
  obtain ⟨P', p1, p2⟩ := evalIff_37 b i hP
  have back : ∀ (s : ℝ), ∀ T' ∈ detEqUniv g r, MvPolynomialTotalDegreeCondition_2 w' u' s T' → ∃ T₀, T' = arithmeticActionImpl δ.1 T₀ ∧ ValuationSubmonoidCondition (w + (s / N) • u) T₀ :=
    fun s T' m q => by
      have m' := arithmeticActionMembership G l (baseVarInProof_3 l i) m
      have e := arithmeticActionIdentity_2 G l (baseVarInProof_3 l i) m
      rw [inv_inv] at e
      exact ⟨_, e.symm, (mv s _ m').1 (e.symm ▸ (bifIffProdIdentity f.hL1Impl expLeNorm _ _ s m).1 q)⟩
  choose! κ realInProof_50 hPowEqMulLeMulLeft using fun p (hp : p ∈ S.image fun k => arithmeticActionImpl δ.1 (T k)) => Finset.mem_image.1 hp
  obtain ⟨p, -, p', hp, T', d, r1, r2, addBound, zMod_4, -, ⟨z, z1Impl, z2Impl⟩, hboundaryEq⟩ := cn g M lv r R finiteTypeEqSpec R 2 Unit
    {F : MvPolynomial (subringMvPolynomial (g + r)) ℂ // F.totalDegree ≤ 3 ∧ ∀ y, MvPolynomialTotalDegreeCondition_2 w' u' (y (.inl ())) (algebraMapLeMul y) → eval y F = 0} Unit N _
    (fun p _ => κ p) (fun _ => P') (·.1) two_pos (Nat.one_le_cast.2 LatticeSubmoduleCondition) (fun _ => ⟨⟨e, he, p1⟩, fun _ => trivial⟩)
    (fun F => F.2.1.trans (le_trans (by norm_num) hR)) (fun p hp => by
      obtain ⟨x, -, y⟩ := hS _ (realInProof_50 p hp)
      have q := (bifIffProdIdentity f.hL1Impl expLeNorm _ _ _ y.1).2 ((mv _ _ (t1 _ x).1).2 (t1 _ x))
      have q' := (p2 _ (t1 _ x).1 y.1).2 (t2 _ x)
      rw [hPowEqMulLeMulLeft p hp] at y q q'
      exact ⟨⟨y.1, p, y, fun i j => by simp⟩, fun _ => q', fun F => F.2.2 _ q, fun _ => by simpa using x⟩) (by
      rw [Finset.card_image_of_injOn inj, ← hC, hN, one_div, Nat.cast_mul, ← sq,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) two_ne_zero]
      exact_mod_cast hδ)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomialTotalDegreeCondition_2 w' u' (d t ()) (T' t) := fun t ht =>
    cutOutInWeightInl w' u' (Sum.elim (d t) (padicIntIffValuation (T' t))) fun F a b => (hboundaryEq t ht).2 ⟨F, a, b⟩
  have d0 : d 0 () = ((κ p' : ℝ) : ℂ) := congrFun zMod_4 ()
  have x := I _ (hS _ (realInProof_50 p' hp)).1
  have := constantCoeffEqAlgebraMap (p := fun y => ∃ T₁ ∈ detEqUniv g r, MvPolynomialTotalDegreeCondition_2 w' u' y T₁ ∧ eval (OptimalSubvarieties.co M T₁) P' = 0) ((r2 ()).analyticAt B) d0
    (eventually_of_mem B fun t ht => ⟨_, r1.2 t ht, q t ht, (hboundaryEq t ht).1 ()⟩) fun H => z2Impl (by
      have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
      have e := ((r2 ()).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected o H z1Impl
      obtain ⟨T₀, e0, y0Impl⟩ := back _ _ (r1.2 0 o) (d0 ▸ q 0 o)
      obtain ⟨T₁, e1, y1Impl⟩ := back _ _ (r1.2 z z1Impl) ((show d z () = _ from e.trans d0) ▸ q z z1Impl)
      rw [← addBound, e0, e1, ValuationSubmonoidCondition.eq f.hL1Impl expLeNorm (c _ x).1 y0Impl y1Impl])
  refine addMembership_23 f expLeNorm b1Impl withReducibleInProof_6 (fun s hs => (c s hs).1) x ((((continuous_mul_const (N : ℝ)).tendsto' _ _
    (div_mul_cancel₀ _ inlInr_2.ne')).eventually this).mono fun s ⟨T₁, m, q, y⟩ => ?_)
  obtain ⟨T₀, rfl, y0Impl⟩ := back _ _ m q
  rw [mul_div_cancel_right₀ _ inlInr_2.ne'] at y0Impl
  exact ⟨_, y0Impl, (p2 _ y0Impl.1 m).1 y⟩

end MixedSiegelBounds.ProjectiveVarietiesImpl
