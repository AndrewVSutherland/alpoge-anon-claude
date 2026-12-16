import P.IntegralShimuraModels.IntegralAffineCharts.MatrixSubmoduleMatrixCondition
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.IntegralShimuraModels.IntegralAffineCharts.PadicAlgClCompletion

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.aLeCard
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate MvPolynomial PureShimura.distLeAdd.T
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is MvPolynomialIsHomogeneousCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {W : DetIdentityAlgAlgebraicNumbersToData D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {j M w p : ℕ} {f : T.R} {a : W.F} {x : T.X} {y : MatrixMvPolynomialCondition D.n ℝ} {B : Subgroup T.G} {v : valuationSubringInProof p}

theorem stepMembershipMem (o : SubgroupMatRangeMatData T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem secAdjoinIffEq (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 x _).2 ⟨c, rfl⟩).symm
theorem xEqSec_2 (o : SubgroupMatRangeMatData T D) (x : T.X) : ∃ c : ℂˣ, x = c • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (stepMembershipMem o x)).1
theorem valuationEqOne_20 (x : T.X) : MBImpl.mvPolynomialEqAeval (D' := D) o 1 x = o.pr x := adjoinIff _
theorem matrixInProof_868 (k : m.κ) (j : ℕ) : T.matrixInProof_16 j (m.z k ^ j) := by simpa using diagonalIdentity (m.z1Impl k) j
theorem renameEqAeval (c : ℂˣ) (x : T.X) (k : m.κ) : T.ev (c • x) (m.z k) = c * T.ev x (m.z k) := (m.z1Impl k c x).trans (by rw [pow_one])
theorem h2NegNeZero (h : MvPolynomialIsHomogeneousCondition_4 v C y) (n : C.θ 3 y i ≠ 0) (k : ∀ l, C.θ 3 y l / C.θ 3 y i ∈ v.V) : HasDerivAtCondition v C i y := by
  obtain ⟨i', a, n', b, E, c, d⟩ := h
  refine ⟨a, n, k, E, c, fun l q => ?_⟩
  rw [← div_mul_div_cancel₀ n', map_mul, d l q, one_mul]
  exact (valuationIffCoeff _ (k i')).2 fun r => ((maximalIdealIff _).1 r).elim (div_ne_zero n' n) fun z => z (by rw [inv_div]; exact b i)
section
variable (L : MBImpl.MatrixZModCondition (D' := D) o 1 M B) (M0 : 0 < M) (wt : mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) w)
include L M0 wt
theorem isHomogeneousEqEval_5 (fx : f ∈ T.aevalEqU B) (d : T.matrixInProof_16 (w * j) f) : ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous (T.k * j) ∧
    ∀ y ∈ D.X, T.ev (o.sec y) f = eval (C.θ M y) P := (wt.2 _ _).1 (by
  rw [mul_left_comm]
  exact (o.isHomogeneousIdentity M _ _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ h e => fx a ((L a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩)
theorem secEqEval {P : MvPolynomial _ ℂ} (h : P.IsHomogeneous T.k) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R),
    (∀ e, g e ∈ T.aevalEqU B) ∧ ∀ y ∈ D.X, ∀ u : ℂˣ, ∑ e, c e * T.ev (u • o.sec y) (g e) = u ^ w * eval (C.θ M y) P := by
  obtain ⟨l, c, g, a, b⟩ := (o.isHomogeneousIdentity M w _ M0).1 (mul_comm w _ ▸ (wt.2 _ fun y => eval (C.θ M y) P).2 ⟨P, h, fun _ _ => rfl⟩)
  refine ⟨l, c, g, fun e r k => ?_, fun y k u => ?_⟩
  · obtain ⟨γ, q, z⟩ := (L r).1 k
    exact (a e).2 r γ q (by simpa using z)
  · rw [b y k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (congrArg _ ((a e).1 u _)).trans (mul_left_comm _ _ _)
end
theorem powIdentity_384 (ψ : W.F ≃+* T.F) {k : m.κ} (n : m.z k ≠ 0) (d : T.matrixInProof_16 j f) : ∃ a, T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f := by
  obtain ⟨b, e⟩ := (T.rangeIff _).2 ⟨j, f, _, d, matrixInProof_868 k j, rfl⟩
  exact ⟨ψ.symm b, by rw [ψ.apply_symm_apply, e, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _ injectiveInProof_4).2 n))]⟩
theorem insertDistinct {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N) (j : Fin W.n) : ∃ E ∈ C.𝒯 3,
    ∏ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (∏ l ∈ insert (W.i j) E, W.f (W.i j) l)⁻¹ ∈ W.S j := by
  obtain ⟨E, hE, natDegreeBound⟩ := A.mulIdentity_257 j
  have singleMembership : ∀ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (W.f (W.i j) l)⁻¹ ∈ W.S j := fun l h => by
    obtain ⟨P, z⟩ := natDegreeBound l (Finset.mem_insert.1 h)
    have z : W.h (W.i j) j 1 = W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P := by rw [DetIdentityAlgAlgebraicNumbersToData.h, z, eval₂_mul, eval₂_X]; rfl
    have n := mul_ne_zero_iff.1 (z.symm.trans_ne (A.gen j).2.1)
    have := mul_mem (A.setoidBound.1 le_rfl).2.2 (evalBoundInProof_2 A.setoidBoundLeRflMem (A.setoidBoundLeRflMem_2 (j := j)) P)
    rw [z, mul_inv, inv_mul_cancel_right₀ n.2] at this
    exact ⟨n.1, this⟩
  exact ⟨E, hE, Finset.prod_ne_zero_iff.2 fun l h => (singleMembership l h).1, by
    rw [← Finset.prod_inv_distrib]; exact prod_mem fun l h => (singleMembership l h).2⟩
variable (t : periodPair_4 o m ε W ψ)
include t
theorem natDegreeNeEval (x : T.X) : ∃ c ≠ 0, ∀ k, T.ev x (m.z k) = c * C.θ 3 (o.pr x) (ε k) := by
  obtain ⟨a, h⟩ := t.is.2.1.2
  obtain ⟨c, e⟩ := xEqSec_2 o x
  have u : ∀ k, T.ev x (m.z k) = c * a * C.θ 3 (o.pr x) (ε k) := fun k => by rw [mul_assoc, ← h _ (stepMembershipMem o x), ← renameEqAeval, ← e]
  obtain ⟨q, k, b⟩ := ((m.pts _).1 ⟨x, rfl⟩).1
  obtain ⟨l, r⟩ := Finsupp.support_nonempty_iff.2 fun z : q = 0 => m.hDegreeEqE.1.ne' (by rw [← m.hDegreeEqE.2 q k, z, map_zero])
  exact ⟨_, left_ne_zero_of_mul (u l ▸ b l r), u⟩
theorem iffMulDivMulLeftApplySymmApply (x : T.X) : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := by
  obtain ⟨c, n, h⟩ := natDegreeNeEval t x
  simp [h, n]
theorem divEqInvMulAevalIdentityGt (x : T.X) (k : m.κ) : T.ev x (m.z k) / T.ev x (m.z (ε.symm i)) = C.θ 3 (o.pr x) (ε k) / C.θ 3 (o.pr x) i := by
  obtain ⟨c, n, h⟩ := natDegreeNeEval t x
  rw [h, h, mul_div_mul_left _ _ n, ε.apply_symm_apply]
theorem mulIdentity_600 (i : Fin (C.r 3)) : T.φ (ψ (W.ζ 1 i)) * T.ι T.ν = T.ι (m.z (ε.symm i)) := by simpa using t.subringInProof_18 1 i
theorem iffMapNeZeroIffMulIdentity : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  rw [← map_ne_zero_iff _ (injectiveInProof_4 (T := T)), ← mulIdentity_600 t]
  simp [T.hNeInProof_2.1]
theorem isHomogeneousEqEval (n : W.ζ 1 i ≠ 0) (g : T.G) (l : Fin (C.r 3)) :
    T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) * T.ι (m.z (ε.symm i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) := by
  rw [← t.subringInProof_18, ← mulIdentity_600 t, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ n]
theorem evalIdentity_26 {k : m.κ} (d : T.matrixInProof_16 j f) (e : T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f) (n : T.ev x (m.z k) ≠ 0) :
    W.subringInProof_10 (o.pr x) a (T.ev x f / T.ev x (m.z k) ^ j) :=
  have b : ∀ f, f ∈ T.aevalEqU ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  (t.ev x a _).2 ⟨j, f, b _, _, b _, d, matrixInProof_868 k j, by simp [n], by rwa [map_pow], by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)]⟩
theorem aevalIdentity_18 (S : Subring T.R) (z : ∀ k, m.z k ∈ S) {E} (h : E ∈ C.𝒯 3) : m.z (ε.symm i) ∈ Dv S (∏ l ∈ insert i E, m.z (ε.symm l)) ∧
    ∃ c ∈ m.χ, m.optionEquivLeftEqZero c ∈ Dv S (∏ l ∈ insert i E, m.z (ε.symm l)) := by
  obtain ⟨n, e, h1, h2, h3⟩ := t.is.1.aevalIdentity_18
  have u : ∀ l ∈ insert i E, m.z (ε.symm l) ∈ Dv S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q =>
    ⟨1, _, prod_mem fun _ _ => z _, (pow_one _).trans (Finset.mul_prod_erase _ _ q).symm⟩
  have u' : ∀ l ∈ insert i E, ∀ r, m.optionEquivLeftEqZero (.single (e.symm fun _ => l) r) ∈ Dv S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q r => by
    obtain ⟨N, b, c, d⟩ := mul_mem (u i (E.mem_insert_self i)) (pow_mem (u l q) (n + 1))
    rw [show m.optionEquivLeftEqZero (.single _ r) = _ ^ r from Finsupp.prod_single_index (h := fun i j => m.z i ^ j) (pow_zero _)]
    refine (Dv S _).pow_mem ⟨N, (∏ r, m.z (ε.symm (e (ε.symm i) r))) * b, mul_mem (prod_mem fun _ _ => z _) c, ?_⟩ r
    rw [d, ← mul_assoc]
    refine congrArg (· * b) (fIdentity_2 fun x => ?_)
    obtain ⟨c, -, k⟩ := natDegreeNeEval t x
    obtain ⟨c', k'⟩ := h1 x
    rw [map_mul, map_mul, k', k' (e.symm _), map_pow, map_prod]
    simp only [k, adjoinIff, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have ad : ∀ a b, m.optionEquivLeftEqZero (a + b) = m.optionEquivLeftEqZero a * m.optionEquivLeftEqZero b := fun a b => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _
  refine ⟨u i (E.mem_insert_self i), ∑ l ∈ E, .single (e.symm fun _ => l) 1 + .single (e.symm fun _ => i) (m.e - E.card),
    (h3 _).2 ⟨by simp [h2 E h, -Finsupp.single_tsub], E, h, fun l q => ⟨e.symm fun _ => l, ?_, 0, by simp⟩⟩, ad _ _ ▸ mul_mem (Finset.sum_induction _
      (m.optionEquivLeftEqZero · ∈ Dv S _) (fun a b r r' => ad a b ▸ mul_mem r r') (one_mem _) fun l q => u' l (Finset.mem_insert_of_mem q) 1)
        (u' i (E.mem_insert_self i) _)⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finset_sum_apply, ← Finset.add_sum_erase _ _ q]
  simp
theorem baseFull (lv : PrimesPminLogPminData M) (L : MBImpl.MatrixZModCondition (D' := D) o 1 M B) {g} (hg : Bd v C M i g) : ∃ (ι : Type) (_ : Finite ι) (u : ι → T.R),
    (∀ a, u a ∈ T.aevalEqU B) ∧ MulNeZeroMapMulCondition u (m.z (ε.symm i)) fun x => g (o.pr x) := by
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  choose r c u fx ev using fun a : Fin (C.r M) × Fin (C.r M) => secEqEval (P := X a.2 ^ (T.k - 1) * X a.1) L lv.1 wt (by
    simpa [Nat.sub_add_cancel T.kpos] using ((isHomogeneous_X ℂ a.2).pow (T.k - 1)).mul (isHomogeneous_X ℂ a.1))
  refine ⟨Σ a, Fin (r a), inferInstance, fun a => u a.1 a.2, fun a => fx a.1 a.2, fun x₀ k => ?_⟩
  obtain ⟨d, P, Q, a, a', b, b'⟩ := hg.2 _ (stepMembershipMem o x₀) ((iffMulDivMulLeftApplySymmApply t _).1 k)
  obtain ⟨l₀, z⟩ := Function.ne_iff.1 ((C.base M lv.1 lv.2).1.model.ne _ (stepMembershipMem o x₀))
  obtain ⟨Λ, h⟩ : ∃ Λ : _ → MvPolynomial (Σ a, Fin (r a)) ℂ, ∀ x, ∃ e : ℂˣ, ∀ l, aeval (fun a => T.ev x (u a.1 a.2)) (Λ l) =
      e ^ w * C.θ M (o.pr x) l₀ ^ (T.k - 1) * C.θ M (o.pr x) l := ⟨fun l => ∑ e, .C (c (l, l₀) e) * X ⟨(l, l₀), e⟩, fun x =>
    (xEqSec_2 o x).imp fun e k l => by simpa [← k, mul_assoc] using ev (l, l₀) _ (stepMembershipMem o x) e⟩
  choose e h using h
  refine ⟨aeval Λ P, aeval Λ Q, ?_, fun x k => ?_⟩ <;> simp only [comp_aeval_apply, h]
  · rw [aeval_eq_eval, submoduleMemSubring a']
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (e _).ne_zero) (pow_ne_zero _ z))) b
  · rw [aeval_eq_eval, submoduleMemSubring a, submoduleMemSubring a', ← b' _ (stepMembershipMem o x) ((iffMulDivMulLeftApplySymmApply t _).1 k), mul_left_comm]
theorem evalEqZero_7 (colIdentity : MBImpl.AlgRationalPointCondition) (h : m.Pt v.V x) : MvPolynomialIsHomogeneousCondition_4 v C (o.pr x) := by
  simpa only [valuationEqOne_20] using (((colIdentity T D D o 1 C m ⟨1, botLtIdentity⟩ t.is.1).2.1 x).2.2.2 p v).1 ⟨1, by rwa [one_smul]⟩
variable (colIdentity : MBImpl.AlgRationalPointCondition) (sumMemMap : SubMembershipIsFormCondition) {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N)
include colIdentity sumMemMap A
theorem evalGt_4 (v : valuationSubringInProof p) : PrimrecPrimrecRelCondition (PrimeSubgroupEquivEtaleLamToData.evalGt_4 (W := W) (N := N) (v := v)) := fun M i lv b hb => by
  by_cases n : W.ζ 1 i = 0
  · exact ⟨0, ⟨fun _ _ => zero_mem _, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩
  obtain ⟨B, L, q, -⟩ := (colIdentity T D D o 1 C m ⟨1, botLtIdentity⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨j, f, hf, d, e⟩ := ((sumMemMap D C s K T o m ε W ψ l H N t v.V i n b).2.2 M B lv L).1 hb
  have z : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → T.ev (o.sec y) (m.z (ε.symm i)) ≠ 0 := fun y h k => (iffMulDivMulLeftApplySymmApply t _).2 (by rwa [(o.sc y h).1])
  refine ⟨fun y => T.ev (o.sec y) f / T.ev (o.sec y) (m.z (ε.symm i)) ^ j, ⟨fun y c => ?_, fun y₀ h k => ?_⟩,
    fun y h k => by simpa only [(o.sc y h).1] using evalIdentity_26 t d e (z y h k)⟩
  · have := m.xMemO (T.ev ((Units.mk0 _ (z y c.1 c.2.1))⁻¹ • o.sec y) : T.R →+* ℂ) v.V (m.vMembership fun k => by
      rw [renameEqAeval, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_inv_mul, divEqInvMulAevalIdentityGt t, (o.sc y c.1).1]; exact c.2.2.1 _) (m.valuationBound_12.1 hf).2
    rwa [RingHom.coe_coe, show T.ev _ f = _ * T.ev _ f from d _ _, Units.val_inv_eq_inv_val, inv_pow, ← div_eq_inv_mul] at this
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have subringInProof_8 : m.z (ε.symm i) ∈ subgroupRingAut B := fun g a => m.fMembership_2 _ g (q.le a)
  obtain ⟨P, a, b⟩ := isHomogeneousEqEval_5 (j := j) L lv.1 wt (mul_mem (pow_mem subringInProof_8 (w * j)) (m.valuationBound_12.1 hf).1) (add_one_mul w j ▸ totalDegreeLeC (matrixInProof_868 _ _) d)
  obtain ⟨Q, a', b'⟩ := isHomogeneousEqEval_5 (j := j) L lv.1 wt (pow_mem subringInProof_8 _) (matrixInProof_868 _ _)
  refine ⟨_, P, Q, a, a', b' y₀ h ▸ by simp [z y₀ h k], fun y h k => ?_⟩
  have := z y h k
  rw [← b y h, ← b' y h, map_mul, map_pow, map_pow, add_one_mul, pow_add]
  field_simp
theorem evalGt_3 (etaleLamSubringIdentity : AutomorphicModel.ValuationRationalPointCondition) (valuationLtOne : IntegralExpansions.TwoFamGenSymData m v.V p) (up : mvPolynomialInProof_6 m v.V)
    (etaleLam : ∀ (M : ℕ) B, M.Coprime p → MBImpl.MatrixZModCondition (D' := D) o 1 M B → m.subringInProof B → m.Et v.V B) :
    PrimrecPrimrecRelCondition (PrimeSubgroupEquivEtaleLamToData.evalGt_3 (W := W) (N := N) (v := v)) := fun M j g lv isRelPrimeBind hg => by
  have n := A.valueNeZero_12 j
  obtain ⟨B, L, q, -⟩ := (colIdentity T D D o 1 C m ⟨1, botLtIdentity⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨ι, _, u, fx, lq⟩ := baseFull t lv L hg
  obtain ⟨E, hE, singleMembership, hSubalgebraEqIffFg⟩ := insertDistinct A j
  obtain ⟨d₀, c, hc, d₁⟩ := aevalIdentity_18 (i := W.i j) t (m.A v.V ⊤) (m.lamMembership _) hE
  have derivationInProof_3 : T.matrixInProof_16 (insert (W.i j) E).card (∏ l ∈ insert (W.i j) E, m.z (ε.symm l)) := fun e x => by
    simp only [map_prod, renameEqAeval, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨k, r, a, b, hb, e⟩ := centerInvariant etaleLamSubringIdentity valuationLtOne q.op q.le (etaleLam M B isRelPrimeBind L q) fx lq (fun e x => by simp [secAdjoinIffEq])
    (up _ ((iffMapNeZeroIffMulIdentity t).1 n)) (fun x h z => hg.1 _ (h2NegNeZero (evalEqZero_7 t colIdentity h)
      ((iffMulDivMulLeftApplySymmApply t _).1 fun k => by simp [k] at z) fun l => by
        rw [← ε.apply_symm_apply l, ← divEqInvMulAevalIdentityGt t, div_eq_mul_inv]; exact mul_mem (h.1 _) (inv_mem' _ z.not_lt))) hc derivationInProof_3 d₀ d₁
  choose b' e' using fun l => powIdentity_384 ψ ((iffMapNeZeroIffMulIdentity t).1 n) (hb l).2
  refine ⟨r, a, fun l => ⟨b' l * _ ^ k, mul_mem (le_sup_right (a := W.S j) (((sumMemMap D C s K T o m ε W ψ _ H N t v.V _ n _).2.2 M B lv L).2
    ⟨_, _, (hb l).1, (hb l).2, e' l⟩)) (pow_mem (le_sup_left (a := W.S j) hSubalgebraEqIffFg) k)⟩, fun y η h => ?_⟩
  obtain ⟨x, rfl⟩ := o.im.1.ge h.zModIff
  have le : W.S j ≤ W.L (o.pr x) := le_sup_left.trans h.le
  have z := (iffMulDivMulLeftApplySymmApply t x).2 (A.intermediateFieldNeZero_5 h.zModIff le)
  have u := evalIdentity_26 t (a := ∏ l ∈ insert (W.i j) E, W.f (W.i j) l) derivationInProof_3 (by
    rw [map_prod, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by simpa [DetIdentityAlgAlgebraicNumbersToData.f] using isHomogeneousEqEval t n 1 l) z
  have z' := u.evalIffFilter singleMembership (le hSubalgebraEqIffFg)
  have kInProof_2 := (div_ne_zero_iff.1 z').1
  refine mul_left_cancel₀ (pow_ne_zero k kInProof_2) ((e x).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h _).toPIdentity ((evalIdentity_26 t (hb l).2 (e' l) z).mul ((A.fderivIdentity u z').pow k)), inv_div, div_pow, pow_mul]
  field_simp

end PureShimura.IntegralAffineCharts.aLeCard
