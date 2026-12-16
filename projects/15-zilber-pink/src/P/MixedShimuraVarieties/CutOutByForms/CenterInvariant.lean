import P.MixedShimuraVarieties.CutOutByForms.SEqMvPolynomial
import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.IsSaturatedImpl
open Matrix PureShimura MixedShimura Set Module
open MixedShimura.SubmoduleFinAttributeCandData hiding up
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity ModelInProof EmptyClosedUnionDimData detLog)
open OptimalSubvarieties.JacobiForms (computableGtSub ackMembershipMembership)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r M : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {Γ : Subgroup (memPts n)}

theorem aevalNeEval {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} (e : SiegelModularVarieties.F.ClosedImpl X 𝓕 = SiegelModularVarieties.F.ClosedImpl X 𝓖) :
    SiegelModularVarieties.F.Subvariety X 𝓕 = SiegelModularVarieties.F.Subvariety X 𝓖 ∧ SiegelModularVarieties.F.dim X 𝓕 = SiegelModularVarieties.F.dim X 𝓖 ∧ (EmptyClosedUnionDimData X 𝓖 → EmptyClosedUnionDimData X 𝓕) := by
  have e1 : SiegelModularVarieties.F.Subvariety X 𝓕 = SiegelModularVarieties.F.Subvariety X 𝓖 := by unfold SiegelModularVarieties.F.Subvariety; rw [e]
  have e2 : SiegelModularVarieties.F.chains X 𝓕 = SiegelModularVarieties.F.chains X 𝓖 := by unfold SiegelModularVarieties.F.chains; rw [e1]
  exact ⟨e1, by unfold SiegelModularVarieties.F.dim; rw [e2], fun n => ⟨by rw [e]; exact n.empty, by rw [e]; exact n.union, by rw [e]; exact n.wf,
    by rw [e2]; exact n.bdd⟩⟩
theorem modelIffSubMembership (e : RankMatrixCondition D μ₀ r B 𝔲) : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
theorem evalEqSuccAbove : MixedShimura.existsSurjectiveMapRingHom D μ₀ ⊤ = MixedShimura.hermitianDomain D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.submoduleIff_3.2 fun _ => trivial
theorem centerInvariant (psImpl : ClosedFormsCondition) (p : μ₀ ∈ MixedShimura.pts D) (e : RankMatrixCondition D μ₀ r B 𝔲) (gp : e.SubgroupSubMembershipCondition M Γ) {κ : Type} [Fintype κ] {θ : B.P r → κ → ℂ} {𝒯}
    (minpolyIdentity : ModelInProof (B.X r) θ 𝒯) (par : ∀ x ∈ B.X r, ∀ z ∈ B.X r, IdealIndRenameBindData (θ x) (θ z) ↔ z ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x))
    (sf : ∀ x ∈ B.X r, x ∈ submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x) (cS : SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) (SubmoduleFinAttributeCandData.fixedFieldMemIcc M (e.σ '' MixedShimura.hermitianDomain D μ₀)))
    (valFderiv : ∀ W, SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (isHomogeneousIdentity fun μ => θ (e.σ μ)) W → SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (castGtDet D μ₀) W)
    (evalGt : ∀ W, SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W → SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (isHomogeneousIdentity fun μ => θ (e.σ μ)) W) :
    ModelInProof (MixedShimura.hermitianDomain D μ₀) (fun μ => θ (e.σ μ)) 𝒯 ∧
      SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) = SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (isHomogeneousIdentity fun μ => θ (e.σ μ)) := by
  have m := modelIffSubMembership e
  have hl := (((psImpl _ D μ₀ p Γ gp.1).1 (MixedShimura.hermitianDomain D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2
  refine ⟨⟨fun μ u => minpolyIdentity.ne _ (m μ u), fun μ u => minpolyIdentity.aevalIdentity_3 _ (m μ u), fun x x0 x1 x2Impl => ?_⟩, funext fun W => propext ⟨evalGt W, fun c =>
    ((psImpl _ D μ₀ p Γ gp.1).1 W).2 ⟨valFderiv W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := hl.le ⟨x, computableGtSub c u, q⟩
      (ackMembershipMembership c (computableGtSub c u) v ((par _ (m x (computableGtSub c u)) _ (m y v)).2 ((gp.2.2 x (computableGtSub c u) y v).2.2 q))).2 u)
        fun x u => ⟨x, u, mvPolynomialInProof_2.eqvInProof_20 x⟩⟩⟩⟩
  obtain ⟨τ, t, s, s0, rfl⟩ := minpolyIdentity.image x x0 x1 fun k P h z => x2Impl k P h fun μ u => z _ (m μ u)
  obtain ⟨T, T1, T2Impl⟩ := cS
  have o : τ ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M (e.σ '' MixedShimura.hermitianDomain D μ₀) := T2Impl.ge ⟨t, fun f v => by
    obtain ⟨k, P, h, -, rfl⟩ := T1 v
    have := x2Impl k P h fun μ u => (T2Impl.le (xMembership ⟨μ, u, rfl⟩)).2 _ v
    rwa [OptimalSubvarieties.mvPolynomialIdentity_2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)] at this⟩
  obtain ⟨γ, b, δ, b', _, ⟨μ, u, rfl⟩, q⟩ := o
  obtain ⟨s', hValueNeZero_29, e'⟩ := (par _ (m μ u) _ t).2 ⟨γ, b, δ, b', _, sf _ (m μ u), q⟩
  exact ⟨μ, u, s * s', mul_ne_zero s0 hValueNeZero_29, by rw [e', mul_smul]⟩
theorem subInProof_120 : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition (⊥ : OptimalSubvarieties.Sub r) := fun S u => by rw [show S = 0 from u]; exact isSymm_zero
def zeroMemLieSubalgebra (a : SubmoduleFrameSubalgebraEmbGraphData) (e : RankMatrixCondition D μ₀ r B 𝔲) : RankMatrixCondition D.numberFieldEqOne μ₀ r B ⊥ :=
  ⟨e.ρ, e.α, e.σ, ⟨subInProof_120, fun _ => ⟨fun h => ⟨0, zero_mem _, ((LieSubalgebra.mem_bot _).1 (botBound a ⊥ h)).trans (map_zero _).symm⟩,
    fun ⟨x, u, h⟩ => by rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.colIdentity, e.inj, e.pt, e.col, e.weierstrassPIdentity⟩
theorem submoduleSubmoduleIdentity_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) {x z : B.P r} (hp : x ∈ B.X r) (v : z ∈ submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g (⊥ : OptimalSubvarieties.Sub r), ⊥) x) : z = x := by
  obtain ⟨v1, v2⟩ := (submoduleSubmoduleEqSubmodule a sumMemMap subInProof_120 hp).1 v
  obtain ⟨S, s1, s2⟩ := (((a.l.extInProof_3 g r).2.2 _ hp.1).2.2.2.2.2 _ subInProof_120).2.2.2.le v1
  have : S = 0 := by simpa [OptimalSubvarieties.submoduleMatrix_6] using s1
  exact Prod.ext (by rw [s2, this]; simp [OptimalSubvarieties.distBound_6]) v2

theorem closedConditionEqDim (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) (boundedDegreePolynomial : SubringBaseCondition) (l1 : LieMinpolyIdentityCondition) (emb : MinpolyIdentityFinrankCondition) (autInProof : IsAlgClosedDenCondition) (psImpl : ClosedFormsCondition) (grp : AddSubgroupMatrixCondition) (valFderiv : AddSubgroupMatrixCondition_3) (evalGt : InfinitePlaceClosedCondition)
    (mod : ModelSubmoduleSubmoduleCondition) (alg : MatrixOptCondition) (fderivGt : InfinitePlaceModelCondition) (p : μ₀ ∈ MixedShimura.pts D) : ∃ Γ₀, MixedShimura.DimCondition D μ₀ Γ₀ ∧
      EmptyClosedUnionDimData (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ₀) ∧ EmptyClosedUnionDimData (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ₀) ∧ ∃ c, ∀ W,
        SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ₀) W → SiegelModularVarieties.F.Subvariety (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ₀) W →
          SiegelModularVarieties.F.dim (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ₀) W = SiegelModularVarieties.F.dim (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ₀) W + c := by
  classical
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := mvPolynomialInProof_2.subMembership (mvPolynomialInProof_2.subMembership (mvPolynomialInProof_2.subMembership (fderivGt g) (grp n D μ₀ p g r B 𝔲 e)) (mvPolynomialInProof_2.subMembership (valFderiv g) (evalGt g)))
    (mvPolynomialInProof_2.subMembership (mvPolynomialInProof_2.subMembership (mod g) (alg g)) (a.b.conjInProof_8 g))
  have maxLeMaxRightMap := dvd_mul_right 3 M
  obtain ⟨⟨⟨fderivGt, Γ₀, gp⟩, valFderiv, evalGt⟩, ⟨mod, alg⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨_, θ, 𝒯, bs⟩ := boundedDegreePolynomial B.D _ (mul_pos three_pos M0) maxLeMaxRightMap
  obtain ⟨l1, l2Impl⟩ := l1 g r B
  have sf := fun 𝔲 y x h => ((l2Impl _ _).2 (l1 𝔲 y x h).2.1).1
  have K : ∀ (D : Datum n) 𝔲 (e : RankMatrixCondition D μ₀ r B 𝔲) (𝒟 : OptimalSubvarieties.distLeAdd g r (3 * M) 𝔲), μ₀ ∈ MixedShimura.pts D → e.SubgroupSubMembershipCondition (3 * M) Γ₀ →
      ((∃ 𝒯, ModelInProof (MixedShimura.hermitianDomain D μ₀) (fun μ => intermediateFieldIdentity 𝒟.θ θ (e.σ μ)) 𝒯) ∧
        SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ₀) = SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (isHomogeneousIdentity fun μ => intermediateFieldIdentity 𝒟.θ θ (e.σ μ))) ∧
      ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) (e.σ μ) ⊆ e.σ '' MixedShimura.hermitianDomain D μ₀ := fun D 𝔲 e 𝒟 p gp => by
    obtain ⟨⟨finiteSet, minpolyIdentity⟩, par⟩ := mod r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs
    have d3 := (autInProof n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ fun _ _ _ _ => trivial
    rw [evalEqSuccAbove] at d3
    obtain ⟨k1Impl, k2Impl, k3⟩ := d3 μ₀ (mem_connectedComponentIn p)
    have cS := (alg r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs _ _ ((l2Impl _ _).1 k1Impl).1 (k2Impl le_top)).1.1
    rw [k3] at cS
    obtain ⟨q1Impl, q2Impl⟩ := centerInvariant psImpl p e gp minpolyIdentity par (sf 𝔲 e.subIsSymm.1) cS (valFderiv r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs n D μ₀ e Γ₀ p gp)
      (evalGt r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs n D μ₀ e Γ₀ p gp)
    refine ⟨⟨⟨_, q1Impl⟩, q2Impl⟩, fun μ u => ?_⟩
    obtain ⟨k1Impl, k2Impl, k3⟩ := d3 μ u
    have := (((l2Impl _ _).2 (l1 𝔲 e.subIsSymm.1 _ (modelIffSubMembership e μ u)).2.1).2.2.2 _ ((l2Impl _ _).1 k1Impl).1).2.1
    rw [inf_eq_left.2 (show (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) ≤ e.lieSubalgebraLieSpan ⊤ from ⟨k2Impl le_top, bot_le⟩)] at this
    exact this.le.trans (inter_subset_right.trans k3.le)
  have m := modelIffSubMembership e
  obtain ⟨𝒟⟩ := mu r 𝔲 e.subIsSymm.1
  obtain ⟨hEqInProof_69⟩ := mu r ⊥ subInProof_120
  obtain ⟨⟨⟨hMinpolyIdentityPar, m₁⟩, e₁⟩, w₁⟩ := K D 𝔲 e 𝒟 p gp
  obtain ⟨⟨⟨finiteSet_3, m₀⟩, e₀⟩, -⟩ := K D.numberFieldEqOne ⊥ (zeroMemLieSubalgebra a e) hEqInProof_69 p ⟨gp.1, gp.2.1, fun μ u μ' u' => ⟨(gp.2.2 μ u μ' u').1,
    (Eq.to_iff (congrArg (fun Z => e.σ μ' ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc (3 * M) Z) (eq_singleton_iff_unique_mem.2
      ⟨sf ⊥ subInProof_120 _ (m μ u), fun z v => submoduleSubmoduleIdentity_3 a sumMemMap (m μ u) v⟩))).trans (gp.2.2 μ u μ' u').1⟩⟩
  change ModelInProof (MixedShimura.hermitianDomain D μ₀) (fun μ => intermediateFieldIdentity hEqInProof_69.θ θ (e.σ μ)) finiteSet_3 at m₀
  change SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ₀) = SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (isHomogeneousIdentity fun μ => intermediateFieldIdentity hEqInProof_69.θ θ (e.σ μ)) at e₀
  refine ⟨Γ₀, gp.1, (aevalNeEval e₁).2.2 (a.G.f.coeffX_2 _ _ _ _ _ m₁).1, (aevalNeEval e₀).2.2 (a.G.f.coeffX_2 _ _ _ _ _ m₀).1, finrank ℚ 𝔲, fun W c w => ?_⟩
  have hl := (((psImpl _ D μ₀ p Γ₀ gp.1).1 W).1 c).2
  rw [(aevalNeEval e₀).1] at w
  rw [e₁] at c
  rw [(aevalNeEval e₀).2.1, (aevalNeEval e₁).2.1]
  obtain ⟨t₀, g₀⟩ := valueEqZero_99 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := valueEqZero_99 a.G a.k m₁
  obtain ⟨s, c'⟩ := ((a.G.f.subgroupInProof_21 _ _ _ _).1 W c).1
  obtain ⟨_, _, K, -, k2Impl, k3, -, -, k6⟩ := OptimalSubvarieties.subfieldSubsetK (s ∪ (t₀ ∪ t₁))
  simp only [Finset.coe_union, Set.union_subset_iff] at k6
  obtain ⟨q, q1Impl, q2Impl⟩ := (a.G.f.binaryPolynomial _ _ _ _ _ m₀).1 W K w (Set.countable_coe_iff.1 k3)
  have hq := (q2Impl q1Impl).1
  obtain ⟨IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4⟩ := (fderivGt r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs).2.1 K
  obtain ⟨MatrixIntermediateFieldCondition_4, matrixCondition_7⟩ := (fderivGt r ⊥ hEqInProof_69 maxLeMaxRightMap B _ _ _ bs).2.1 K
  have lo : ∀ {κ : Type} (Θ : B.P r → κ → ℂ), ∀ μ ∈ MixedShimura.hermitianDomain D μ₀,
      μ ∈ detLog (MixedShimura.hermitianDomain D μ₀) (fun μ => Θ (e.σ μ)) K q ↔ e.σ μ ∈ detLog (B.X r) Θ K (e.σ q) := fun Θ μ u =>
    ⟨fun h => ⟨m μ u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩,
      fun h => ⟨u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩⟩
  have i0 := OptimalSubvarieties.detLogIdentity ((MatrixIntermediateFieldCondition_4 _).2 ⟨OptimalSubvarieties.xMemDetLog _ _ _ (e.σ q), fun x u z v => (submoduleSubmoduleIdentity_3 a sumMemMap u.1 v).symm ▸ u⟩) (OptimalSubvarieties.aMemDetLog _ _ (m q hq))
  have i1Impl := OptimalSubvarieties.detLogIdentity ((IsNoetherianRingIsAlgebraicCondition _).1 (OptimalSubvarieties.xMemDetLog _ _ _ (e.σ q))).1 (OptimalSubvarieties.aMemDetLog _ _ (m q hq))
  have j : detLog (MixedShimura.hermitianDomain D μ₀) (fun μ => intermediateFieldIdentity hEqInProof_69.θ θ (e.σ μ)) K q ⊆ detLog (MixedShimura.hermitianDomain D μ₀) (fun μ => intermediateFieldIdentity 𝒟.θ θ (e.σ μ)) K q :=
    fun μ u => (lo _ μ u.1).2 (i1Impl (i0 ((lo _ μ u.1).1 u)))
  have j' := OptimalSubvarieties.detLogIdentity (OptimalSubvarieties.closedInProof (Subfield.closure_le.2 k6.1) c') q1Impl
  have r1 := (valuationSubringInProof_4 _ (m q hq)).2.2 fun z v => by
    obtain ⟨μ, u, rfl⟩ := w₁ q hq v
    exact i0 ((lo _ μ u).1 (q2Impl (hl.le ⟨q, q1Impl, (gp.2.2 q hq μ u).2.1 (xMembership v)⟩)))
  have tendstoGtAtTop := matrixCondition_7 _ (m q hq)
  have d0 := (g₀ K k2Impl k6.2.1 q hq).2
  have d1 := (g₁ K k2Impl k6.2.2 q hq).2
  rw [← q2Impl.antisymm (j.trans j')] at d0
  rw [← (q2Impl.trans j).antisymm j'] at d1
  rw [finrank_bot, add_zero] at tendstoGtAtTop
  exact d0.trans ((tendstoGtAtTop.1.antisymm tendstoGtAtTop.2.1).trans (r1.trans (congrArg (· + _) d1.symm)))

end MixedShimuraBounds.IsSaturatedImpl
