import P.PureShimuraVarieties.ProjectiveEmbeddings.SepAndCongrRight
import P.PureShimuraVarieties.ProjectiveEmbeddings.MvPolynomialSubgroupCondition
import P.PureShimuraVarieties.ProjectiveEmbeddings.AlgOfSizeQuotOfSizeCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Set PureShimura.mvPolynomialInProof_2
open SiegelModularVarieties (IdealIndRenameBindData)

theorem integrableOnGtRel {ι : Type} [Finite ι] (K : Subfield ℂ) {x : ι → ℂ} (a : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ ∀ i, x i ∈ E :=
  ⟨IntermediateField.adjoin K (range x), IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => ((a i).tower_top K).isIntegral), fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem mvPolynomialDistinct_6 (v : padicAlgCl) (supportEqUpdate : SubMembershipIsFormCondition) (rtImpl : MvPolynomialAnalyticOnNhdCondition) (D : Dt) {Γ} {M : ℕ} (ar : DimCondition D.L D.y₀ Γ) (M0 : 0 < M) (le : D.subMembership M ≤ Γ) :
    ∃ c : ArithmeticRelativeFormCarrier D.L D.y₀ Γ, ∀ S, Special D.L D.y₀ Γ S → dim D.L D.y₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.TotalDegreeTopCondition ∅ d J := by
  have h := maxIdentity v ar
  obtain ⟨r, k, u, c, b, a⟩ := rtImpl D Γ M M0 le h.g1
  obtain ⟨B, -, d2, d3⟩ := supportEqUpdate D
  choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.minpolyIdentity i).1.1 (c.minpolyIdentity i).2 (b i)
  have q : ∀ y F, IsFrame D.L D.y₀ y F → IdealIndRenameBindData (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
    ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
  have z : ∀ y F, IsFrame D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
    e ▸ smul_ne_zero s0 (c.ne y t.1)
  refine ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (z y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (mulNeZeroSmulSmul (q x F t)
    (mulNeZeroSmulSmul (neIffSmulApply (z x F t) (z y G t') m) (invNeZeroSmulSmul (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩,
    fun T i d y j => ?_⟩
  unfold dim chains Subvariety at d
  rw [h.e] at d
  have w := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wSubsetX ((h.snd v).1 T i).1 j
  obtain ⟨E, e1, e2⟩ := integrableOnGtRel (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)) fun p : Fin r × Fin r =>
    a y (((v.lieClosure D).2.1 y w).2 (Nat.le_zero.1 ((h.dimBound_3 v i j).trans_eq d))) p.1 p.2
  refine ⟨_, w, E, e1, le_rfl, fun F t i j => ?_⟩
  obtain ⟨s, s0, e⟩ := q y F t
  change f i F / f j F ∈ E
  rw [show f i F = s * u y i from congrFun e i, show f j F = s * u y j from congrFun e j, mul_div_mul_left _ _ s0]
  exact e2 (i, j)
theorem mvPolynomialDistinct (v : padicAlgCl) (supportEqUpdate : SubMembershipIsFormCondition) (rtImpl : MvPolynomialAnalyticOnNhdCondition) : AlgOfSizeQuotOfSizeCondition := fun n L J _ M m ar M0 le =>
  mvPolynomialDistinct_6 v supportEqUpdate rtImpl ⟨n, L, J, m⟩ ar M0 fun γ g => let t := ((v.lv _ M).1 γ).1 g; le γ t.1 t.2

end PureShimura.ProjectiveEmbedding
