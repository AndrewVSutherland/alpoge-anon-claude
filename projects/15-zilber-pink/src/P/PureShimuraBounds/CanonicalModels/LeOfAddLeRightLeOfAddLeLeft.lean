import P.PureShimuraBounds.CanonicalModels.MulIdentityCardGt
import P.PureShimuraBounds.CanonicalModels.EvalNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
open PureShimura PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory Matrix PureShimura.AlgebraicCoordinates.K PureShimura.FixedLocusForms.ModCastBetaReduceTheory PureShimura.FixedLocusForms.Bc
open SiegelModularVarieties (IdealIndRenameBindData)
open W (aevalIff_2 matrixInProof_6 RankMatrixCondition DenMatrixCondition existsFderivContDiff)
variable {D : Dt} {t α : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {B B' N M k k' : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ}
def Pt (t : FlipCondition D.n ℚ) (B : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ l, InvariantKernel.KInProof D B t l ∧ aevalIff_2 l y = y ∧ W.submoduleAddSubmonoid D B y
def PosSubmoduleEquivTendstoLocallyData (M k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := D.subringInProof_4 M k f ∧ ∃ y ∈ D.X, f y ≠ 0
theorem Pt.mono (h : Pt t B y) (l : B ≤ B') : Pt t B' y := h.imp fun _ u => ⟨infLeInfFilterIdentityLe u.1 l, u.2.1, impGcongrSubset u.2.2 l⟩
theorem Pt.zModIff (h : Pt t B y) : y ∈ D.X := h.elim fun _ u => u.2.2.1.1
theorem Pt.valuationStrictBound (gp : InvariantKernel.IsHomogeneousAevalCondition) (a : D.subsemiringDep D α) (m : matrixInProof_6 α ∈ W.subgroupInProof_4 D) (d : DenMatrixCondition N α) (d' : DenMatrixCondition N α⁻¹) (h : Pt t B y) (l : N * B ≤ B')
    (l' : B * N ^ 2 * N ≤ B') : Pt t B' (aevalIff_2 α y) := by
  obtain ⟨u, ⟨β, ⟨b1Impl, b2Impl, b3Impl⟩, e⟩, e', s⟩ := h
  have i := mul_eq_one_comm.1 (projectiveVarieties a)
  exact ⟨α * u * α⁻¹, ⟨α * β, ⟨subsemiringDep_2 a b1Impl, (congrArg (· ∈ W.subgroupInProof_4 D) (L.mulIdentity_4 α β)).mpr (((gp D).2.2.1 _ m).2.2 _ b2Impl),
    impDenIdentity (denIdentity d b3Impl) l⟩, by rw [mul_assoc, ← mul_assoc α⁻¹, i, one_mul, mul_assoc, e, mul_assoc]⟩,
    by rw [← aevalIffIdentity, mul_assoc, i, mul_one, aevalIffIdentity, e'], impGcongrSubset (aevalIff_21 a d d' s) l'⟩
theorem PosSubmoduleEquivTendstoLocallyData.mul (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (h : PosSubmoduleEquivTendstoLocallyData M k f) (h' : PosSubmoduleEquivTendstoLocallyData M k' g) : PosSubmoduleEquivTendstoLocallyData M (k + k') fun y => f y * g y := ⟨subringGtMul h.1 h'.1, by_contra fun n =>
  (vanishingIdealEqIdeal_2 colIdentity h.1.1.1 h'.1.1.1 fun y m => by_contra fun z => n ⟨y, m, z⟩).elim (fun u => h.2.elim fun y m => m.2 (u y m.1))
    fun u => h'.2.elim fun y m => m.2 (u y m.1)⟩
theorem subringGtSub (h : D.subringInProof_4 M k f) (h' : D.subringInProof_4 M k g) : D.subringInProof_4 M k fun y => f y - g y :=
  ⟨(AutomorphicForms.P.subalgebraInProof_6 D).sub_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem posSep {w r : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (E : RankMatrixCondition D M w z B) (l : B ≤ B') : RankMatrixCondition D M w z B' :=
  ⟨⟨E.pos.1, E.pos.2.1, E.pos.2.2.1, E.pos.2.2.2.1, E.pos.2.2.2.2.trans l⟩, E.isHomogeneousIdentity, E.sep, E.imm, E.int, fun M' k n f a b c =>
    (E.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), E.mvPolynomialIffAeval, E.spanBoundLeK, E.addBoundCanonicalHeights⟩
theorem factorialMemSubring (h : subalgebraInProof_3 B α) : DenMatrixCondition B.factorial α := ⟨_, B.factorial_pos, le_rfl, fun i j =>
  Nat.dvd_factorial (α i j).den_pos ((ForAllDataInProof.denIsIntegral B _ (OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1⟩
theorem linearIndependentGtSubmodule {F : ℕ → ℕ} (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl B) : ∃ s : Sc, (∀ j, s.mvPolynomialInProof_3 j = F^[j] B) ∧ (∀ j, F (s.mvPolynomialInProof_3 j) = s.mvPolynomialInProof_3 (j + 1)) ∧
    ∀ i j k, k ≤ 9 * i → A k (s.mvPolynomialInProof_3 j) ≤ s.mvPolynomialInProof_3 (i + j) := ⟨monoMvPolynomial g b, fun _ => rfl, fun j => ((monoMvPolynomial g b).succImpl j).symm, fun i j _ h =>
  (powBoundInProof_5 g h _).trans_eq (Function.iterate_add_apply F i j B).symm⟩

theorem valuationInProof_5 : SubmoduleCompletionCondition_7 := fun colIdentity gp iso submoduleMemSubring comapIdentity_2 colIdentityDetMatrix hslImpl colIdentityComapIdentity containsSpecialLinearLeTrans_2 F g D R Q ⟨t, Z⟩ B hB M L => by
  have lv : ∀ {M b}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → InvariantKernel.MatrixZModCondition D (D.subMembership M) b := fun p d i => ⟨(maxIdentity p d).1, (maxIdentity p d).2.1, (maxIdentity p d).2.2.trans i⟩
  have mvPolynomialInProof_9 : ∀ b, B ≤ b → ∀ {M k k' f V}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → k + k' ≤ b → D.subringInProof_4 M k f → PosSubmoduleEquivTendstoLocallyData M k' V →
      (∀ y, Pt t (F b) y ∧ V y ≠ 0 → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun b hb M k k' f V p d i kkImpl a v h =>
    (vanishingIdealEqIdeal_2 colIdentity a.1.1 v.1.1.1 ((Z b (le_trans hB hb)).1 _ _ kkImpl _ (lv p d i) (arithmeticActionIff.2 (subringGtMul a v.1)) fun l y m e s =>
      mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y ⟨⟨l, m, e, s⟩, n⟩))).resolve_right fun n => v.2.elim fun y m => m.2 (n y m.1)
  obtain ⟨w, em, zzImpl⟩ := (Z B hB).2 M L
  obtain ⟨s₀, e₀, hFinrankBoundEmpty, -⟩ := linearIndependentGtSubmodule g (le_trans Q.sd.1 hB)
  have b₀ : ∀ j, B ≤ s₀.mvPolynomialInProof_3 j := fun j => (e₀ 0).ge.trans s₀.up
  obtain ⟨r, z, u, v, li, sp, k, n, p⟩ := zzImpl (F (s₀.mvPolynomialInProof_3 3)) ((b₀ _).trans_eq (hFinrankBoundEmpty 3).symm)
  have E := em r z li sp
  refine ⟨w, r, z, posSep E (((e₀ 1).ge.trans s₀.up).trans_eq (e₀ 99)), fun B' hB' y cm => ?_⟩
  obtain ⟨s, e, injectiveIdentity, mulBoundInProof⟩ := linearIndependentGtSubmodule g (le_trans Q.sd.1 (le_trans hB hB'))
  have ssImpl : ∀ j, s₀.mvPolynomialInProof_3 j ≤ s.mvPolynomialInProof_3 j := fun j => (e₀ j).trans_le ((g.mono.iterate j hB').trans_eq (e j).symm)
  have b : ∀ j, B ≤ s.mvPolynomialInProof_3 j := fun j => (b₀ j).trans (ssImpl j)
  have normLeC : R ≤ B' := le_trans hB hB'
  obtain ⟨α, a1, a2, N⟩ := containsSpecialLinearLeTrans_2 D B' y ⟨le_trans Q.sd.1 normLeC, ⟨Q.sd.2.1.1.trans normLeC, fun i j k => (Q.sd.2.1.2 i j k).trans (Nat.cast_le.2 normLeC)⟩,
    fun i => subringMono (Q.sd.2.2 i) normLeC⟩ cm
  have : mulIdentity s (A 20 B') 3 := ⟨(powBoundInProof_5 g (n := 3) (by omega) B').trans_eq (e 3).symm⟩
  obtain ⟨q, j, q0, ql, j0Impl, hs⟩ := hslImpl D α _ N.1.1 (factorialMemSubring a1) (factorialMemSubring a2)
  have mv : ∀ {x}, Pt t (F (s.mvPolynomialInProof_3 17)) x → Pt t (s.mvPolynomialInProof_3 21) x ∧ Pt t (s.mvPolynomialInProof_3 21) (aevalIff_2 α x) := fun h => by
    rw [injectiveIdentity] at h
    exact ⟨h.mono s.up, h.valuationStrictBound gp N.1.1 N.2.1 (factorialMemSubring a1) (factorialMemSubring a2) (subgroupEquivEval s _ _) (subgroupEquivEval s _ _)⟩
  have : mulIdentity s q 5 := ⟨ql.trans (subgroupEquivEval s _ _)⟩
  have n₀ : mulIdentity s₀ D.n 0 := ⟨Q.sd.2.1.1.trans (le_trans hB (b₀ 0))⟩
  have m₀ : mulIdentity s₀ M 0 := ⟨L.2.2.trans (b₀ 0)⟩
  have : mulIdentity s D.n 0 := ⟨n₀.le.trans (ssImpl 0)⟩
  have : mulIdentity s (existsFderivContDiff D) 0 := ⟨finrankDivLeSelfLe.trans (subgroupEquivEval s _ _)⟩
  have : mulIdentity s M 0 := ⟨m₀.le.trans (ssImpl 0)⟩
  have L₁ : subringInProof (M * q) (s.mvPolynomialInProof_3 6) := ⟨mul_pos L.1 q0, L.2.1.mul_right q, subgroupEquivEval s _ _⟩
  obtain ⟨w₁, em₁, hLeTrans⟩ := (Z _ (le_trans hB (b 6))).2 _ L₁
  obtain ⟨r₁, z₁, u₁, v₁, hMvPolynomial_62, hMvPolynomial_52, k₁, n₁, p₁⟩ := hLeTrans (s.mvPolynomialInProof_3 21) s.up
  obtain ⟨r', z', u', v', carrierInProof_22, hEqInProof_40, k', n', p'⟩ := zzImpl (s.mvPolynomialInProof_3 21) (b 21)
  have E₁ := em₁ _ _ hMvPolynomial_62 hMvPolynomial_52
  have E' := em _ _ carrierInProof_22 hEqInProof_40
  replace n : PosSubmoduleEquivTendstoLocallyData M u v := ⟨arithmeticActionIff.1 n.1, n.2⟩
  replace n' : PosSubmoduleEquivTendstoLocallyData M u' v' := ⟨arithmeticActionIff.1 n'.1, n'.2⟩
  replace n₁ : PosSubmoduleEquivTendstoLocallyData (M * q) u₁ v₁ := ⟨arithmeticActionIff.1 n₁.1, n₁.2⟩
  replace p : ∀ x, Pt t (F (s₀.mvPolynomialInProof_3 3)) x → v x ≠ 0 → expAevalIdentity (s.mvPolynomialInProof_3 22) (z x) := fun x ⟨l, c⟩ h =>
    impSubringMono (p l x c.1 c.2.1 c.2.2 h) (by rw [hFinrankBoundEmpty, hFinrankBoundEmpty]; exact (ssImpl _).trans s.up)
  replace p' : ∀ x, Pt t (s.mvPolynomialInProof_3 21) x → v' x ≠ 0 → expAevalIdentity (s.mvPolynomialInProof_3 22) (z' x) := fun x ⟨l, c⟩ h => impSubringMono (p' l x c.1 c.2.1 c.2.2 h) (injectiveIdentity 21).le
  replace p₁ : ∀ x, Pt t (s.mvPolynomialInProof_3 21) x → v₁ x ≠ 0 → expAevalIdentity (s.mvPolynomialInProof_3 22) (z₁ x) := fun x ⟨l, c⟩ h => impSubringMono (p₁ l x c.1 c.2.1 c.2.2 h) (injectiveIdentity 21).le
  clear em em₁ zzImpl hLeTrans Z hMvPolynomial_62 hMvPolynomial_52 li
  have f₀ : ∀ {x}, x ≤ F B → mulIdentity s₀ x 1 ∧ mulIdentity s x 1 := fun h => ⟨⟨h.trans (e₀ 1).ge⟩, ⟨(h.trans (e₀ 1).ge).trans (ssImpl 1)⟩⟩
  obtain ⟨⟨_, _⟩, ⟨-, _⟩, ⟨-, _⟩, ⟨_, -⟩, _, _⟩ := And.intro (f₀ (le_of_add_le_left E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right
    E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right E'.pos.2.2.2.2)) (And.intro (f₀ k) (f₀ k'))))
  have : mulIdentity s w₁ 7 := ⟨(le_of_add_le_left E₁.pos.2.2.2.2).trans (injectiveIdentity 6).le⟩
  have : mulIdentity s r₁ 7 := ⟨(le_of_add_le_right E₁.pos.2.2.2.2).trans (injectiveIdentity 6).le⟩
  have : mulIdentity s u₁ 7 := ⟨k₁.trans (injectiveIdentity 6).le⟩
  have axImpl : ∀ x ∈ D.X, aevalIff_2 α x ∈ D.X := N.1.1.2.2.2
  have hy : y ∈ D.X := cm.1.1
  have primrecGtEncode : ∀ x ∈ D.X, IdealIndRenameBindData (z' (aevalIff_2 α x)) (j x ^ w • z' (aevalIff_2 α x)) := fun x hx => ⟨_, pow_ne_zero _ (j0Impl x hx), rfl⟩
  obtain ⟨morSubalgebraEndGt, fx⟩ := colIdentityComapIdentity D M w r' z' (fun x => j x ^ w • z' (aevalIff_2 α x)) _ _ _ _ z₁ _ α y hy E' E₁ N (dvd_mul_right _ _) ⟨fun i => (hs M w _ (E'.isHomogeneousIdentity i)).1, fun k f h => by
    obtain ⟨G, g1, g2⟩ := (hs _ _ f h).2
    obtain ⟨C, hC⟩ := (subringInt E' (mul_pos L₁.1 q0) ((dvd_mul_right _ _).mul_right _)).2 k G g1
    refine ⟨C, fun x hx => ?_⟩
    rw [g2 x hx, norm_mul, norm_smul, mul_pow, norm_pow, norm_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _ (axImpl x hx)) (by positivity)⟩ primrecGtEncode
  obtain ⟨nz, ind, -⟩ := comapIdentity_2 D _ _ _ _ L₁.1 L₁.2.1 (Nat.add_pos_left E₁.pos.2.2.2.1 _) morSubalgebraEndGt
  have V : PosSubmoduleEquivTendstoLocallyData (M * q) (u₁ + (u' + u')) fun x => v₁ x * (v' x * (j x ^ u' * v' (aevalIff_2 α x))) :=
    n₁.mul colIdentity (PosSubmoduleEquivTendstoLocallyData.mul colIdentity ⟨subringInProof_38 n'.1 (dvd_mul_right _ _), n'.2⟩ ⟨(hs M u' _ n'.1).1, n'.2.elim fun x m =>
      have c : aevalIff_2 α⁻¹ x ∈ D.X := (subsemiringDep_3 N.1.1).2.2.2 x m.1
      ⟨_, c, mul_ne_zero (pow_ne_zero _ (j0Impl _ c)) (by
        rw [← aevalIffIdentity, projectiveVarieties N.1.1, show aevalIff_2 1 x = x from (congrArg (· *ᵥ x) PureShimura.L.matrixEqOne).trans (one_mulVec x)]; exact m.2)⟩⟩)
  have supportEqUpdate := colIdentityDetMatrix D (D.subMembership (M * q)) _ _ _ (s.mvPolynomialInProof_3 9) (s.mvPolynomialInProof_3 14) (s.mvPolynomialInProof_3 23) {x | Pt t (F (s.mvPolynomialInProof_3 17)) x ∧ v₁ x * (v' x * (j x ^ u' * v' (aevalIff_2 α x))) ≠ 0}
    (fun _ h => h.1.zModIff) (s.factorialBoundIdentity _) (subgroupEquivEval s _ _) s.up (subgroupEquivEval s _ _) (fun i => arithmeticActionIff.2 (morSubalgebraEndGt.1 i))
    (fun k n f c d => (Q.dim (s.mvPolynomialInProof_3 8) (le_trans hB (b 8)) _ k n f (lv L₁.1 L₁.2.1 (subgroupEquivEval s _ _)) c d).trans_eq (by rw [injectiveIdentity])) ind
    (fun x h => have c := right_ne_zero_of_mul h.2
      impSubringMono (mulNeZeroUniv (s.factorialBoundIdentity 22) (nz x h.1.zModIff) (p₁ x (mv h.1).1 (left_ne_zero_of_mul h.2)) (p' x (mv h.1).1 (left_ne_zero_of_mul c))
        (divNeZeroMapNeZero (p' _ (mv h.1).2 (right_ne_zero_of_mul (right_ne_zero_of_mul c))) (primrecGtEncode x h.1.zModIff))) (mulBoundInProof 1 22 1 (by omega)))
    fun i hi f c h => have : mulIdentity s i 14 := ⟨hi⟩
      mvPolynomialInProof_9 (s.mvPolynomialInProof_3 17) (b 17) L₁.1 L₁.2.1 (subgroupEquivEval s _ _) (subgroupEquivEval s _ _) (arithmeticActionIff.1 c) V h
  have ay : expAevalIdentity (s.mvPolynomialInProof_3 26) (z' y) := impSubringMono (mulIdentityCardGt_3 (s.factorialBoundIdentity 24) (subgroupEquivEval s _ _) (subgroupEquivEval s _ _) iso (P.eqvAddSubmonoid supportEqUpdate (mulBoundInProof 1 23 1 (by omega))) (valueNeZero_12 E₁ hy) (valueNeZero_12 E' hy)
    fun c₁ c q1Impl q => ⟨mulZeroNeIff hy (mulNeZeroSmulApply_2 q1Impl q (mvPolynomialEqAeval (psImpl (primrecGtEncode y hy)) (N.2.2.1.symm ▸ q))), fx c₁ c q1Impl q⟩) (mulBoundInProof 2 24 16 (by omega))
  clear supportEqUpdate fx morSubalgebraEndGt V nz ind
  choose L₀ hL using fun i => hEqInProof_40.2 _ (E.isHomogeneousIdentity i)
  replace hL : ∀ x ∈ D.X, z x = of L₀ *ᵥ z' x := fun x hx => funext fun i => hL i x hx
  obtain ⟨T, t1, t2, t3Impl⟩ := lNeMul (S := {x | Pt t (F (s₀.mvPolynomialInProof_3 3)) x ∧ v x * v' x ≠ 0}) (s.factorialBoundIdentity 22) (subgroupEquivEval s _ _) (subgroupEquivEval s _ _)
    (fun x h => ⟨p x h.1 (left_ne_zero_of_mul h.2), p' x (h.1.mono (by rw [hFinrankBoundEmpty]; exact (ssImpl _).trans s.up)) (right_ne_zero_of_mul h.2)⟩)
    (fun h => valueNeZero_12 E hy (by rw [hL y hy, h, zero_mulVec])) fun x h => hL x h.1.zModIff
  have finiteTypeEqSpec : ∀ i, D.subringInProof_4 M w fun x => (T *ᵥ z' x) i := fun i => sumIdentity_26 Finset.univ fun l _ => subringGtMul_2 (T i l) (E'.isHomogeneousIdentity l)
  obtain ⟨τ, hτ⟩ := submoduleMemSubring D _ _ w r (fun x => T *ᵥ z' x) z (maxIdentity L.1 L.2.1) (fun i => ⟨arithmeticActionIff.2 (finiteTypeEqSpec i), arithmeticActionIff.2 (E.isHomogeneousIdentity i)⟩)
    ⟨E.pos.2.2.2.1, fun i f h => FixedLocusForms.MatrixPosDefCondition.mulBoundInProof_21 (E.int 3 i f three_pos h)⟩ fun x hx i l => sub_eq_zero.1
      (mvPolynomialInProof_9 (s₀.mvPolynomialInProof_3 3) (b₀ 3) L.1 L.2.1 (subgroupEquivEval s₀ _ _) (subgroupEquivEval s₀ _ _) (subringGtSub (subringGtMul (finiteTypeEqSpec i) (E.isHomogeneousIdentity l)) (subringGtMul (finiteTypeEqSpec l) (E.isHomogeneousIdentity i))) (n.mul colIdentity n')
        (fun x h => sub_eq_zero.2 (t3Impl x h i l)) x hx)
  have pa : IdealIndRenameBindData (z y) (T *ᵥ z' y) := ⟨τ, fun h => t1 (Matrix.ext fun i => Fintype.linearIndependent_iff.1 carrierInProof_22 (T i) (funext fun x => by
    have := congrFun (hτ x x.2) i
    rw [h, zero_smul] at this
    exact (Finset.sum_apply _ _ _).trans this)), hτ y hy⟩
  exact impSubringMono (divNeZeroMapNeZero (mulIdentityCardGt_2 (s.factorialBoundIdentity 26) (subgroupEquivEval s _ _) (fun i => subringMono (t2 i) ((mulBoundInProof 1 22 4 (by omega)).trans s.up)) ay (existsIsUnitFactorial_2 pa (valueNeZero_12 E hy))) (psImpl pa))
    (((mulBoundInProof 1 26 1 (by omega)).trans s.up).trans_eq (e 99))

end PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
