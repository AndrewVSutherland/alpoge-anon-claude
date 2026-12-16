import P.MixedShimuraVarieties.AlgebraicSpecialization.SumElimOfTowerAlgebraicIndependent
import P.SiegelModularVarieties.TangentSpaceHeights.NatAddGerm
import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
import P.SiegelThetaBounds.ThetaMapImages.SpanBoundSubmodule

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.K
open MvPolynomial Finset SiegelModularVarieties SiegelModularVarieties.IntegralClosureBounds OptimalSubvarieties OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition Matrix
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
open OptimalSubvarieties.ThetaGaloisOrbits (tendstoGtAtTop_2)
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34)
open DimFinrankCondition_2 (aevalLeMul)

variable {g r M : ℕ}

theorem valueNeZero_633 (h2 : 2 ∣ M) (h : 0 < M) {τ : Pt g} (hτ : τ ∈ pNeEval g) (z : Fin g → ℂ) : ∃ c, tendstoGtAtTop_2 M τ c z ≠ 0 := by
  obtain ⟨q, rfl⟩ := h2
  obtain ⟨m, hm⟩ := OptimalSubvarieties.InrInlCondition.intermediateFieldNeZero_8 hτ ((((2 * q : ℕ) : ℂ))⁻¹ • ThetaGaloisAction.zeroLocusGt 0) z
  rw [← OptimalSubvarieties.InrInlCondition.mulMemOfReal (by omega)] at hm
  obtain ⟨p, k, -, e⟩ := OptimalSubvarieties.InrInlCondition.polynomialIdentity h (0 + (q : ℤ) • m)
  rw [OptimalSubvarieties.InrInlCondition.wittVectorIdentity_23]
  exact ⟨p, right_ne_zero_of_mul ((e τ z).symm.trans_ne hm)⟩

theorem mvPolynomialDistinct_36 (h4 : 4 ∣ M) (h : 0 < M) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (h0 : ∀ c, OptimalSubvarieties.co M T (none, c) = spanBound M (rankLeMinpoly T) c)
    {N d : ℕ} (inlInr_2 : 0 < N) (hz : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ N = 1) (hd : N + 4 + 2 ^ (g + g) ≤ d) {s : ℂ} (s0 : s ≠ 0)
    {S : Option (elimAddCases g r M) → ℂ} (S0 : S none = ThetaGaloisOrbits.mvPolynomialInProof_7 M) (S1 : ∀ k, S (some k) = s * OptimalSubvarieties.co M T k) (p : matrixInProof_34 r)
    (e : p.1.1 ≠ p.1.2) : (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × toLexInProof g M)) ℤ, submoduleInProof_10 A d (2 ^ d) ∧ submoduleInProof_10 Q d (2 ^ d) ∧ aeval (S ∘ triImpl p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ triImpl p) A) = aeval (S ∘ triImpl p) Q := by
  have h2 : 2 ∣ M := .trans ⟨2, rfl⟩ h4
  have d0 := le_of_add_le_left hd
  have hτ : rankLeMinpoly T ∈ pNeEval g := hT.2
  have v0 : ∀ c, S (triImpl p (some (0, c))) = s * spanBound M (rankLeMinpoly T) c := fun c => (S1 _).trans (congrArg _ (h0 c))
  have v : ∀ o c, S (some (o, c)) = s * (tendstoGtAtTop_2 M (rankLeMinpoly T) c (valueNonpos T o) * ex (oneIdentity_25 T o)) := fun o c => by rw [S1, addIdentity_11 hT.1]
  have v1 : ∀ c, S (triImpl p (some (1, c))) = _ := v (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have v2 : ∀ c, S (triImpl p (some (2, c))) = _ := v (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have v3 := v (some p)
  have gLePow : S (triImpl p none) = ThetaGaloisOrbits.mvPolynomialInProof_7 M := S0
  rw [show valueNonpos T (some p) = valueNonpos T (some ⟨(p.1.1, p.1.1), le_rfl⟩) + valueNonpos T (some ⟨(p.1.2, p.1.2), le_rfl⟩) by
    rw [valueNonpos, valueNonpos, valueNonpos, ← mulVec_add]
    refine congrArg _ (_root_.funext fun j => ?_)
    by_cases a : j = p.1.1
    · simp [comapIffValuation_3, OptimalSubvarieties.inlIdentity, a, e]
    · simp [comapIffValuation_3, OptimalSubvarieties.inlIdentity, a]] at v3
  have x := fun o => ThetaGaloisAction.valueNeZero (oneIdentity_25 T o)
  have x1 := x (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have x2Impl := x (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have powBoundInProof_2 := x (some p)
  clear x v
  generalize ex (oneIdentity_25 T (some p)) = expLeNorm, ex (oneIdentity_25 T (some ⟨(p.1.1, p.1.1), le_rfl⟩)) = l1,
    ex (oneIdentity_25 T (some ⟨(p.1.2, p.1.2), le_rfl⟩)) = l2Impl, valueNonpos T (some ⟨(p.1.1, p.1.1), le_rfl⟩) = z,
    valueNonpos T (some ⟨(p.1.2, p.1.2), le_rfl⟩) = w at *
  obtain ⟨b, hb⟩ := valueNeZero_633 h2 h hτ (z - w)
  obtain ⟨q, hq, -⟩ := OptimalSubvarieties.InrInlCondition.idealInclusion h4 h hτ 0
  refine ⟨(valueNeZero_633 h2 h hτ (z + w)).imp fun c a => (v3 c).trans_ne (mul_ne_zero s0 (mul_ne_zero a powBoundInProof_2)),
    2 ^ g * tendstoGtAtTop_2 M (rankLeMinpoly T) b (z - w) * (s * l1 ^ 2 * l2Impl ^ 2 / expLeNorm), mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hb)
      (div_ne_zero (mul_ne_zero (mul_ne_zero s0 (pow_ne_zero _ x1)) (pow_ne_zero _ x2Impl)) powBoundInProof_2), fun c => ?_⟩
  obtain ⟨u, hu, u1⟩ := OptimalSubvarieties.InrInlCondition.idealInclusion h4 h hτ (OptimalSubvarieties.InrInlCondition.subringInProof_20 c + OptimalSubvarieties.InrInlCondition.subringInProof_20 b + OptimalSubvarieties.InrInlCondition.subringInProof_20 q)
  obtain ⟨n, y, hy⟩ := OptimalSubvarieties.InrInlCondition.uniformBoundsAddApply g M h4 h c b q u fun i => by
    have := u1 i
    simp only [Pi.add_apply, OptimalSubvarieties.InrInlCondition.subringInProof_20] at this
    omega
  refine ⟨X (some (0, q)) * X (some (0, u)), ∑ η, X none ^ (n η % N) * (X (some (1, y η 0)) * X (some (1, y η 1)) *
    X (some (2, y η 2)) * X (some (2, y η 3))), ((submoduleInProof_10.X _).mul (submoduleInProof_10.X _)).mono (by omega) (by
      rw [mul_one]; exact one_le_pow₀ one_le_two), (submoduleInProof_10.mprInProof univ (D := d) (B := 1) fun η _ => (((submoduleInProof_10.X _).pow _).mul
      ((((submoduleInProof_10.X _).mul (submoduleInProof_10.X _)).mul (submoduleInProof_10.X _)).mul (submoduleInProof_10.X _))).mono (by have := Nat.mod_lt (n η) inlInr_2; omega) (by simp)).mono
      le_rfl ?_, ?_, ?_⟩
  · rw [mul_one]
    have : (univ : Finset (idealMvPowerSeries_2 g → Fin 2)).card ≤ 2 ^ d :=
      le_trans (le_of_eq (by simp)) ((le_of_add_le_right hd).trans Nat.lt_two_pow_self.le)
    exact_mod_cast this
  · simp only [map_mul, aeval_X, Function.comp_apply, v0]
    exact mul_ne_zero (mul_ne_zero s0 hq) (mul_ne_zero s0 hu)
  · simp only [map_sum, map_mul, map_pow, aeval_X, Function.comp_apply, v0, v1, v2, v3, gLePow, ← pow_eq_pow_mod _ hz]
    have := congrArg (s ^ 4 * l1 ^ 2 * l2Impl ^ 2 * ·) (hy _ hτ z w)
    simp only [mul_sum] at this
    refine Eq.trans (by field_simp) (this.trans (sum_congr rfl fun η _ => by ring))

theorem cardEqAdd_19 (n : ℕ) : 2 * Fintype.card (matrixInProof_34 n) = n * (n + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Nat.choose_two_right, Fintype.card_fin,
    Nat.add_sub_cancel, mul_comm (n + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

def ValuationConditionSpanBoundCondition : Prop := ∀ g M b, SiegelOptimalBounds.ValuationCondition g M b → ∀ c₀ : toLexInProof g M, ∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → ∃ p ∈ pNeEval g,
  spanBound M p c₀ ≠ 0 ∧ ∃ j : matrixInProof_34 g → toLexInProof g M, AlgebraicIndependent ℚ (matrixIdentity_3 M c₀ p ∘ j)

theorem xIdentity_70 {τ : Pt g} (h : τ ∈ pNeEval g) (r : ℕ) : ∃ T ∈ detEqUniv g r, rankLeMinpoly T = τ := by
  have e : rankLeMinpoly ((fromBlocks τ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm : Pt (g + r)) = τ := by
    ext i j; simp [rankLeMinpoly]
  exact ⟨_, ⟨(IsSymm.fromBlocks h.1 transpose_zero isSymm_zero).submatrix _, (congrArg (· ∈ pNeEval g) e).mpr h⟩, e⟩

theorem cutExistsInjective (idealIdentity : SubringSubCondition_2) (cut : SiegelOptimalBounds.Q.ContainsSpecialLinearCardCondition_19) (gp : ValuationConditionSpanBoundCondition) (dq : GaloisOrbitLemmas.SubfieldCountableCondition_3) (matrixIdentity_5 : OptimalSubvarieties.LieIntegralBoundCondition) (cl : OptimalSubvarieties.IsDomainHenselianLocalRingCondition) (rk : OptimalSubvarieties.ratFuncAlgebraicClosure)
    (gc : OptimalSubvarieties.MvPolynomialCondition) (b1Impl : OptimalSubvarieties.B1Impl) : SubringMvPolynomialCondition_2 := by
  intro g M lv r R finiteTypeEqSpec c₀
  classical
  have G := idealIdentity g M lv
  have EvalEvalCondition := G.pure.1.1
  by_cases h0 : ∃ T ∈ detEqUniv g r, OptimalSubvarieties.co M T c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => ⟨mem_singleton.1 h ▸ submoduleInProof_10.ackMembership.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun T a b => absurd ⟨T, a, b⟩ h0⟩, fun x h => absurd (h 1 (mem_singleton_self _)) (by simp)⟩
  obtain ⟨T₀, t1, t2⟩ := h0
  obtain ⟨𝔭, -, hp⟩ := (matrixIdentity_5 g r).2.1
  obtain ⟨-, ⟨T, hT, c1, c2⟩, -, c3Impl⟩ := cl g r M _ _ G.good 𝔭 T₀ (hp T₀ t1).1
  rw [(hp T₀ t1).2.1] at hT c2 c3Impl
  rw [(hp T₀ t1).2.2] at c1
  have M0 := EvalEvalCondition.aIdentity
  have h4 : 4 ∣ M := EvalEvalCondition.maxIdentity.2.1
  have inlInr_2 : 0 < 8 * M ^ 2 := by positivity
  have hz : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := by
    rw [ThetaGaloisOrbits.mvPolynomialInProof_7, show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 inlInr_2.ne'), mul_one, Complex.exp_two_pi_mul_I]
  have nu : ∀ T ∈ detEqUniv g r, ∀ c, OptimalSubvarieties.co M T (none, c) = spanBound M (rankLeMinpoly T) c := fun T a c =>
    (((b1Impl g r).1 T a).2.2.2 M (none, c)).2
  obtain ⟨s, s0, hs⟩ := mvPolynomialEqAeval_22 c2 (mem_algebraicClosure_iff.2 (.of_pow inlInr_2 (hz ▸ isAlgebraic_one)) : ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ F.AlgebraicNumbersImpl)
  have ind : ∀ {σ : Type} [Fintype σ] (k : elimAddCases g r M) (j : σ → elimAddCases g r M), ∀ T' ∈ detEqUniv g r, OptimalSubvarieties.co M T' k ≠ 0 →
      (AlgebraicIndependent ℚ fun i => OptimalSubvarieties.co M T' (j i) / OptimalSubvarieties.co M T' k) →
        AlgebraicIndependent ℚ fun o : Option σ => s * OptimalSubvarieties.co M T (o.elim k j) := fun {σ} _ k j T' a b c => by
    obtain ⟨t, ht⟩ := algebraicIndependentGtElim_4 c
    refine algebraicIndependent_18 (fun f v => ?_) ht
    have := hs (rename (fun o : Option σ => some (o.elim k j)) f) (by rw [aeval_rename]; exact v) T' a (t / OptimalSubvarieties.co M T' k)
    rw [aeval_rename] at this
    exact (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp [b, div_mul_eq_mul_div, mul_div_assoc])).trans this
  obtain ⟨q, q1Impl, -⟩ := OptimalSubvarieties.InrInlCondition.idealInclusion h4 M0 hT.2 0
  have q2Impl := (nu T hT q).trans_ne q1Impl
  have q3Impl : OptimalSubvarieties.co M T ≠ 0 := fun e => q2Impl (congrFun e _)
  obtain ⟨j, hj⟩ := ((rk _ _ F.AlgebraicNumbersImpl _ _ q3Impl q3Impl).1 _ q2Impl _).1 c1.ge
  have i1Impl := SubmoduleDimCondition.submoduleSubmodule_2.cardBound_31 (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) fun k => s * OptimalSubvarieties.co M T k)
    (fun o : Option _ => some (o.elim (none, q) j)) (ind _ j T hT q2Impl (hj.restrictScalars (algebraMap ℚ F.AlgebraicNumbersImpl).injective))
  obtain ⟨τ, p1, p2, f, hf⟩ := gp g M _ EvalEvalCondition q _ hT.2 q1Impl
  obtain ⟨T', p3Impl, rfl⟩ := xIdentity_70 p1 r
  have i2Impl := ind (none, q) (fun i => (none, f i)) T' p3Impl ((nu T' p3Impl q).trans_ne p2) (by simp only [nu T' p3Impl]; exact hf)
  have hR := EvalEvalCondition.factorialBound.mono finiteTypeEqSpec.1
  have l := fun j n (h : n ≤ 65536) => Le.mvPolynomialOfNat (j := j) (R := R) h
  have a := fun j n (h : n ≤ R) => Le.subInProof_2 (j := j) h
  have g1 : g ≤ R := le_of_add_le_left finiteTypeEqSpec.2
  have r1 : r ≤ R := le_of_add_le_right finiteTypeEqSpec.2
  have n0 : Le 5 R (8 * M ^ 2 + 4 + 2 ^ (g + g)) := (((l 2 8 (by norm_num)).mul ((a 0 M (EvalEvalCondition.le.1.trans finiteTypeEqSpec.1)).pow
    (l 0 2 (by norm_num)))).add (l 3 4 (by norm_num))).add ((l 1 2 (by norm_num)).pow ((a 0 g g1).add (a 0 g g1))).mono
  have n1 := SiegelOptimalBounds.integralBoundEqMin hR (((l 5 1 (by norm_num)).add n0).add n0.mono).mono
  have n2Impl := SiegelOptimalBounds.integralBoundEqMin hR (((((a 0 r r1).mul (a 0 r r1)).add (l 1 1 (by norm_num))).mul
    (a 2 _ (EvalEvalCondition.le.2.trans finiteTypeEqSpec.1))).add (l 3 1 (by norm_num))).mono
  have toNNRealSubmodule : E 5 (E 2 (E 1 R)) ≤ E 9 R := by rw [SiegelOptimalBounds.addIdentity_3, SiegelOptimalBounds.addIdentity_3]; exact SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) R
  have powBoundInProof_3 := finiteTypeEqSpec.1.trans (SiegelOptimalBounds.rBound 1 R)
  have addLePow : 65536 ≤ E 9 R := hR.E 9
  have tendstoGtAtTop := EvalEvalCondition.mvPolynomialDistinct_3
  have r2 := G.rel
  obtain ⟨𝓔, e1, e2⟩ := aevalEqZero_47 cut (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) fun k => s * OptimalSubvarieties.co M T k) (hR.E 1) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option]
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp)))
      (le_of_eq (by simp [two_mul])))) n2Impl) fun L _ _ _ y hy => (cardBound_132 (g := g) (f := fun o : Option (matrixInProof_34 g) => o.elim q f)
      (by convert i2Impl using 2 with o; cases o <;> rfl) inlInr_2 (by generalize 2 ^ (g + g) = t at n1; omega) hz
      (fun c => (tendstoGtAtTop fun o => o.elim c fun o => o.elim q f).imp fun P v => ⟨v.1, submoduleInProof_220 v.2.1 powBoundInProof_3, by
        simp only [Option.elim_some, nu T hT]; exact v.2.2 _ hT.2 s⟩)
      (fun o c => (r2 (fun o => o.elim q f) c).imp fun P v => ⟨v.1, submoduleInProof_220 v.2.1 powBoundInProof_3, by
        have := v.2.2 _ hT.2 (valueNonpos T o) s (s * ex (oneIdentity_25 T o))
        refine Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this
        rintro (i | i)
        · exact congrArg (s * ·) (nu T hT _)
        · exact (congrArg (s * ·) (addIdentity_11 hT.1 o (c i))).trans ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))⟩)
      n1 (mvPolynomialDistinct_36 h4 M0 hT (nu T hT) inlInr_2 hz le_rfl s0 rfl fun _ => rfl) hy).trans (le_trans (by
        have d1 := cardEqAdd_19 g
        have d2 := cardEqAdd_19 r
        have d3 : (g + r) * (g + r + 1) = g * (g + 1) + r * (r + 1) + 2 * (r * g) := by ring
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega) i1Impl)
  generalize E 5 (E 2 (E 1 R)) = R', E 9 R = R'' at *
  refine ⟨insert (X (some c₀) - 1) 𝓔, forall_mem_insert _ _ _ |>.2 ⟨⟨((submoduleInProof_10.X _).intermediateFieldGt (submoduleInProof_10.ackMembership.mono (Nat.zero_le _)
    le_rfl)).mono (by omega) (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)),
    fun T₁ _ v => by simp [F.totalDegreeEqAeval, v]⟩, fun P v => ⟨submoduleInProof_220 (e1 P v).1 toNNRealSubmodule, fun T₁ w _ => Eq.trans (congrArg
      (fun x => aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) x) P) (_root_.funext fun k => div_eq_inv_mul _ _))
      (hs P (e1 P v).2 T₁ w _)⟩⟩, fun x hx off => ?_⟩
  have one : x c₀ = 1 := sub_eq_zero.1 (by simpa using hx _ (mem_insert_self _ _))
  obtain ⟨T₁, w, t, -, rfl⟩ := c3Impl x off fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (detEqUniv g r) (OptimalSubvarieties.co M) (Subfield.closure {ThetaGaloisOrbits.mvPolynomialInProof_7 M}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          (gc g r M M0 EvalEvalCondition.overSpec σ (by
            rw [SiegelModularVarieties.InrInlCondition.mvPolynomialEqPow, map_pow]; exact congrArg (· ^ 4) (u _ (Subfield.subset_closure rfl))) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨u1, primrecGtUnpair, wittVector⟩
    obtain ⟨b, b0Impl, P, hP⟩ := algebraMapIdentity_4 primrecGtUnpair
    refine (mul_eq_zero.1 ((hP x).symm.trans (e2 _ (fun f v => hx f (mem_insert_of_mem v)) P ?_))).resolve_left b0Impl
    rw [hP]
    exact mul_eq_zero_of_right _ ((SiegelModularVarieties.InrInlCondition.mvPolynomialIdentity_13 u1 s _).trans (mul_eq_zero_of_right _ (wittVector T hT)))
  have v : OptimalSubvarieties.co M T₁ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one one
  exact ⟨T₁, w, v, _root_.funext fun k => (div_eq_inv_mul _ _).trans
    (congrArg (· * _) (eq_inv_of_mul_eq_one_left one).symm)⟩

end MixedSiegelBounds.K
