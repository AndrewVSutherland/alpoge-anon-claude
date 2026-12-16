import P.MixedShimuraVarieties.DatumProducts.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.DatumProducts.CompHasDerivAtOfEqHasDerivAtPi
import P.MixedShimuraVarieties.DatumProducts.Lift
import P.MixedShimuraVarieties.DatumProducts.MapDomainModel
import P.MixedShimuraVarieties.DatumProducts.ProveClosedDistanceConstraints

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.T
open MvPolynomial Filter Topology Set Function PureShimura PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.T MixedShimura.M PureShimuraBounds.U
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedImpl isHomogeneousIdentity SubInfinitePlaceBasicTagCases totalDegreeEqAeval)
open OptimalSubvarieties (co detEqUniv baseVarInProof OffMonoBaseVarTData)
open MixedShimura.NumberFieldLogHeightCondition_2 (invNeZeroSmulSmul mulNeZeroSmulSmul invNeZeroDivEqInvMul parNeZero)
variable {g r j M : ℕ}

theorem appIdentity_4 (x : LieCanonicalHeightsAddBoundGraphData) {D : Dt} (maxLeMaxRightMap : 3 ∣ M) (j : ℕ) : ∀ (E : Dt) (e : Fin j × Fin D.n ≃ Fin E.n), MapBindKerTheory.submoduleInProof_12 e →
    (∀ w (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.subringInProof_4 M w (f i)) → ∃ F, E.subringInProof_4 M w F ∧ ∀ p, F (MapBindKerTheory.fromBlocksIdentity e p) = ∏ i, f i (p i)) ∧
    ∀ δ : Fin j → memPts D.n, (∀ i, δ i ∈ D.subMembership M) → ∃ η ∈ E.subMembership M, ∀ p, arithmeticAction η (MapBindKerTheory.fromBlocksIdentity e p) = MapBindKerTheory.fromBlocksIdentity e fun i => arithmeticAction (δ i) (p i) := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨fun w f _ => ⟨1, ⟨(AutomorphicForms.P.subalgebraInProof_6 E).one_mem, fun γ _ y _ => by simp [Dt.castGt]⟩, fun _ => rfl⟩,
      fun _ _ => ⟨1, one_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := MapBindKerTheory.finrankEqSubmodule D j
    obtain ⟨a, b⟩ := ih E e h
    have h := h.prodIdentity_2.2 h'
    refine ⟨fun w f u => ?_, fun δ u => ?_⟩
    · obtain ⟨F, v, q⟩ := a w (Fin.tail f) fun i => u _
      refine ⟨fun z => f 0 (fun i => z (((MapBindKerTheory.integralBound e).trans e') (.inl i))) * F fun i => z (((MapBindKerTheory.integralBound e).trans e') (.inr i)),
        ⟨AutomorphicForms.P.powGtMem ((AutomorphicForms.P.subalgebraInProof_6 E').mul_mem (inlMembership h x.ch (u 0).1) (inrMembership h x.ch v.1)) fun _ _ => rfl, fun γ k z m => ?_⟩,
        fun p => ?_⟩
      · obtain ⟨α, s, β, t, rfl⟩ := (subMembershipIff_2 h x.lv maxLeMaxRightMap γ).1 k
        obtain ⟨y, y', rfl⟩ := uEqElimBound ((MapBindKerTheory.integralBound e).trans e') z
        obtain ⟨c, c'⟩ := (elimBoundIff h y y').1 m
        beta_reduce
        rw [arithmeticActionEqElimBound, elimBoundEqX, elimBoundIdentity, elimBoundEqX, elimBoundIdentity, castInProof_6, castGtIdentity_3 h x.ch c c', (u 0).2 α s y c, v.2 β t y' c']
        ring
      · beta_reduce
        rw [MapBindKerTheory.elimBoundIdentity_15 e, elimBoundEqX, elimBoundIdentity, q, Fin.prod_univ_succ]; rfl
    · obtain ⟨η, v, q⟩ := b (Fin.tail δ) fun i => u _
      exact ⟨_, (subMembershipIff_2 h x.lv maxLeMaxRightMap _).2 ⟨_, u 0, η, v, rfl⟩, fun p => by rw [MapBindKerTheory.elimBoundIdentity_15 e, MapBindKerTheory.elimBoundIdentity_15 e, arithmeticActionEqElimBound, q]; rfl⟩

theorem continuousMatrix_4 : ∀ j, Continuous (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity (g := g) (r := r) j)
  | 0 => continuous_const
  | j + 1 => (((continuousMatrix_4 j).comp (continuous_pi fun i => continuous_apply i.castSucc)).matrix_fromBlocks continuous_const continuous_const
      (continuous_apply (Fin.last j))).matrix_reindex (OptimalSubvarieties.elimBoxEq _ _ g r) (OptimalSubvarieties.elimBoxEq _ _ g r)
theorem mulMembership_4 (bbImpl : OptimalSubvarieties.matrixInProof_45.CharZeroGeneralTypeCondition) (j) (T : Fin j → Pt (g + r)) (h : ∀ i, T i ∈ detEqUniv g r) : OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j T ∈ detEqUniv (g * j) (r * j) :=
  ((bbImpl g r j 0).1.choose_spec T h).1
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (bbImpl : OptimalSubvarieties.matrixInProof_45.CharZeroGeneralTypeCondition)
include a
include bbImpl in
theorem arithmeticActionEqMatrix_3 : ∀ j (γ : Fin j → SiegelModularVarieties.submoduleAddSubmonoid (g + r)), (∀ i, baseVarInProof (γ i)) → ∃ β : SiegelModularVarieties.submoduleAddSubmonoid (g * j + r * j), baseVarInProof β ∧
    ∀ T, (∀ i, T i ∈ detEqUniv g r) → SiegelModularVarieties.arithmeticActionImpl β.1 (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j T) = OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j fun i => SiegelModularVarieties.arithmeticActionImpl (γ i).1 (T i)
  | 0, _, _ => ⟨1, fun _ => Matrix.one_mulVec _, fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, u => by
    obtain ⟨β, v, q⟩ := arithmeticActionEqMatrix_3 j (Fin.init γ) fun _ => u _
    obtain ⟨δ, w, -, k⟩ := (a.l.lieCondition (g * j) (r * j) g r).2.1 β _ v (u (Fin.last j))
    exact ⟨δ, w, fun T m => (k _ (mulMembership_4 bbImpl j _ fun _ => m _) _ (m _)).trans (congrArg (OptimalSubvarieties.boundedDegreeMembership · _) (q _ fun _ => m _))⟩
variable (m0 : 0 < M) (prodEqMul : 2 ∣ M)
include m0 prodEqMul
theorem valueNeZero_55 {T : Pt (g + r)} (m : T ∈ detEqUniv g r) : ∃ c, co M T (none, c) ≠ 0 := by
  obtain ⟨c, u⟩ := ne_iff.1 ((a.b.extInProof_26 g M m0 prodEqMul (OptimalSubvarieties.rankLeMinpoly T) m.2).1 ((OptimalSubvarieties.morGt T).mulVec fun j => OptimalSubvarieties.inlIdentity none j))
  refine ⟨c, ?_⟩
  rw [(((a.b.hB1 g r).1 T m).2.2.2 M (none, c)).1, SiegelModularVarieties.ex]
  exact mul_ne_zero u (Complex.exp_ne_zero _)
include bbImpl in
theorem matrixEqMul_59 : ∀ j (T₀ : Fin j → Pt (g + r)), (∀ i, T₀ i ∈ detEqUniv g r) → ∀ i, ∃ μ : (Fin j → Pt (g + r)) → ℂ, μ T₀ ≠ 0 ∧
    ∀ k, ∃ k', ∀ T, (∀ i, T i ∈ detEqUniv g r) → co M (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j T) k' = μ T * co M (T i) k
  | 0, _, _, i => i.elim0
  | j + 1, T₀, u, i => by
    obtain ⟨π₁, π₂, h1, h2⟩ := (a.b.hB1 g r).2 (g * j) (r * j) M
    have h : ∀ T : Fin (j + 1) → Pt (g + r), (∀ i, T i ∈ detEqUniv g r) → ∀ k, co M (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity (j + 1) T) k =
      co M (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j (Fin.init T)) (π₁ k) * co M (T (Fin.last j)) (π₂ k) := fun T m => h1 _ (mulMembership_4 bbImpl j _ fun _ => m _) _ (m _)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, v⟩ := valueNeZero_55 a m0 prodEqMul (mulMembership_4 bbImpl j (Fin.init T₀) fun _ => u _)
      exact ⟨fun T => co M (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j (Fin.init T)) (none, c), v, fun k => (h2 (none, c) k (.inl rfl)).imp fun k' w T m => by
        rw [h T m, w.1, w.2]⟩
    | cast i =>
      obtain ⟨c, v⟩ := valueNeZero_55 a m0 prodEqMul (u (Fin.last j))
      obtain ⟨μ, n, q⟩ := matrixEqMul_59 j (Fin.init T₀) (fun _ => u _) i
      refine ⟨fun T => μ (Fin.init T) * co M (T (Fin.last j)) (none, c), mul_ne_zero n v, fun k => ?_⟩
      obtain ⟨k₁, q⟩ := q k
      exact (h2 k₁ (none, c) (.inr rfl)).imp fun k' w T m => by rw [h T m, w.1, w.2, q (Fin.init T) fun _ => m _, mul_right_comm]; rfl
omit prodEqMul

variable (x : LieCanonicalHeightsAddBoundGraphData) {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {𝒮 : Finset (Finset (SiegelModularVarieties.toLexInProof g M))}
  (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒮) (b : B.D.Base M θ 𝒯)
include x
omit m0 in
theorem subsemiringDepMemOfEqOfMemMem {N γ δ} (u : baseVarInProof γ) (v : δ ∈ B.D.subMembership N) {p} (h : p ∈ B.X r) : valuationStrictBound γ δ p ∈ B.X r :=
  ⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l u h.1, mvPolynomialInProof_2.arithmeticActionMembership x.lv v h.2⟩
include submoduleInProof_8 b
omit m0 in
theorem rangeWittVector {γ δ} (u : baseVarInProof γ) (v : δ ∈ B.D.subMembership 1) : SubInfinitePlaceBasicTagCases (B.X r) (isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity (co M) θ)) fun p z => p ∈ B.X r ∧ z = valuationStrictBound γ δ p := by
  have fwd : ∀ {γ δ}, baseVarInProof γ → δ ∈ B.D.subMembership 1 → ∀ f ∈ isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity (co M) θ), ∃ f' ∈ isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity (co M) θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (valuationStrictBound γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨e, e0, m⟩ := submoduleInProof_8.mono
    obtain ⟨π, ζ, h1, -, h3⟩ := m γ u
    obtain ⟨G, g1, g2⟩ := natDegreeNeEval x b v
    refine ⟨_, ⟨_, bind₁ (fun i => C (ζ i.1)⁻¹ * rename ((i.1.1, π i.1.1 i.1.2), ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    obtain ⟨s, -, hs⟩ := h3 _ w.1
    have h : IdealIndRenameBindData (co M p.1) fun i => (ζ i)⁻¹ * co M (SiegelModularVarieties.arithmeticActionImpl γ.1 p.1) (i.1, π i.1 i.2) :=
      ⟨s, fun z => OptimalSubvarieties.C.finsuppSupportedIUnionNe submoduleInProof_8 (OptimalSubvarieties.arithmeticActionMembership a.G a.l u w.1) (funext fun i => by simpa [z] using hs (i.1, (π i.1).symm i.2)),
        funext fun i => by
          rw [inv_mul_eq_iff_eq_mul₀ fun z => by simpa [z, e0.ne'] using h1 i, hs, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine (evalIff_9 hP (mulNeZeroMulMulMulCommMap h (g2 _ w.2))).symm.trans (Eq.congr_left ((OptimalSubvarieties.evalIdentity_8 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, evalEqSuccAbove, mul_assoc]
    exact congrArg _ ((evalIdentity_42 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  have u' := OptimalSubvarieties.baseVarInProof_3 a.l u
  exact ⟨fun p z h => ⟨h.1, h.2 ▸ subsemiringDepMemOfEqOfMemMem a x u v h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, subsemiringDepMemOfEqOfMemMem a x u' (inv_mem v) h, by
    simpa only [inv_inv] using (subringEqNorm a u' δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y => ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩,
    fun f h => (fwd u' (inv_mem v) f h).imp fun f' y => ⟨y.1, fun p z h => by rw [h.2, y.2 _ (subsemiringDepMemOfEqOfMemMem a x u v h.1), subringEqNorm a u δ h.1]⟩⟩
theorem isRatInProof_3 {W : Set (B.P r)} (c : ClosedImpl (B.X r) (isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity (co M) θ)) W) :
    {Y | ∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 1, Y = valuationStrictBound γ δ '' W}.Finite := by
  obtain ⟨G, hG⟩ := submoduleInProof_8.fin
  have := ((x.idx B.D).1 M m0).2
  have s := (closedIffMvPolynomial.1 c).1
  have k : ∀ {γ γ' δ δ'}, baseVarInProof γ' → γ'⁻¹ * γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M → δ'⁻¹ * δ ∈ B.D.subMembership M → valuationStrictBound γ δ '' W ⊆ valuationStrictBound γ' δ' '' W := by
    rintro γ γ' δ δ' u v w _ ⟨p, m, rfl⟩
    have o := subsemiringDepMemOfEqOfMemMem a x (OptimalSubvarieties.baseVarInProof_2 a.l v) w (s m)
    exact ⟨_, qMemW c m o ((MixedShimura.NumberFieldLogHeightCondition_2.totalDegreeEqAeval_2 submoduleInProof_8 b (s m) o).2 ⟨_, v, _, w, p, rfl, rfl⟩), by
      rw [← mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l v) u _ _ (s m), mul_inv_cancel_left, mul_inv_cancel_left]⟩
  refine ((G.finite_toSet.prod (finite_univ (α := B.D.subMembership 1 ⧸ (B.D.subMembership M).subgroupOf (B.D.subMembership 1)))).image
    fun t => valuationStrictBound t.1 t.2.out.1 '' W).subset ?_
  rintro _ ⟨γ, u, δ, v, rfl⟩
  obtain ⟨γ', m, u', w⟩ := (hG γ u).2
  have w' := QuotientGroup.out_eq' (s := (B.D.subMembership M).subgroupOf (B.D.subMembership 1)) (QuotientGroup.mk ⟨δ, v⟩)
  have w1Impl := QuotientGroup.eq.1 w'
  have w2Impl := QuotientGroup.eq.1 w'.symm
  exact ⟨(γ', QuotientGroup.mk ⟨δ, v⟩), ⟨m, trivial⟩, (k u (by simpa using inv_mem w) w2Impl).antisymm (k u' w w1Impl)⟩

omit m0 submoduleInProof_8 b
omit a x in
theorem updateIdentity_19 {A ι : Type} {φ : A → ι → ℂ} {p : Fin j → A} {c : Fin j → ι} (h : ∏ i, φ (p i) (c i) ≠ 0) (i t) :
    totalDegreeEqAeval (fun (p : Fin j → A) (c : Fin j → ι) => ∏ i, φ (p i) (c i)) c p (update c i t) = totalDegreeEqAeval φ (c i) (p i) t := by
  have := MapBindKerTheory.valuationEqOne_6 (fun i => φ (p i)) c i (c i)
  rw [update_eq_self] at this
  rw [totalDegreeEqAeval, MapBindKerTheory.valuationEqOne_6 fun i => φ (p i), this]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul (this ▸ h))

end MixedShimuraBounds.T
