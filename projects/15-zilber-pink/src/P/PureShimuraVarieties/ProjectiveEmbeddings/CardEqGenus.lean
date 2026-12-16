import P.PureShimuraVarieties.ProjectiveEmbeddings.SInclusion
import P.PureShimuraVarieties.ProjectiveEmbeddings.MatrixHcritCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (wSubsetX)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} (v : padicAlgCl) (ar : DimCondition D.L D.y₀ Γ)
include v ar

theorem maxIdentitySubfieldIff (finrankEqProd : PtsTailGtCondition) (supportEqUpdate : SubMembershipIsFormCondition) (ms : ContainsSpecialLinearMinpoly) {S : EvenAevalIdentityValuationData} (ofRealIdentity : ToRCondition S) : CharZeroAdjoinCondition_3 D.L D.y₀ Γ := fun c s d x i => by
  classical
  have a := maxIdentity v ar
  obtain ⟨u, p, q⟩ := subfieldIff v supportEqUpdate a.g1 c
  obtain ⟨t, r⟩ := existsSubfieldIffUniv v supportEqUpdate a.g1 c i
  obtain ⟨E, e, h⟩ := pderivEqTotalDegree D D
  obtain ⟨Δ, g, b⟩ := existsThreePosProd h v ar ar
  obtain ⟨m, ga⟩ := overSpec v finrankEqProd b (mulMemMinpolyIdentity v h g p) ms ofRealIdentity (s ∪ t)
  replace b := maxIdentity v b
  have up : ∀ {s' : Finset ℂ} {d' y}, c.TotalDegreeTopCondition s' d' y → s' ⊆ s ∪ t → d' ≤ d + 1 → numberFieldHeight (s ∪ t : Finset ℂ) (d + 1) (u y) := fun w l l' =>
    (factorialMat (p.ne _ w.1) ((q _ _ _).1 w).2).imp fun _ o => ⟨o.1.trans l', fun σ f => o.2 σ fun z k => f z (l k)⟩
  have cp := fun T (k : Special E.L E.y₀ Δ T) => (v.n1 _ _ _ a.n).2.1 _ (closedIdeal h v g a b ((b.snd v).1 T k).1 i)
  refine ⟨_, ((((finiteIccImage E.n (((d + 1) * (d + 1) + 2) ^ m)).image fun U => fixedFieldMemIcc Δ (existsSurjectiveMapRingHom E.L E.y₀ U)).inter_of_left
    {T | Special E.L E.y₀ Δ T}).biUnion fun T k => (cp T k.2).1).image fun Y => Classical.epsilon (· ∈ Y), fun y j w => ?_⟩
  have z := (elimBoundIff h x y).2 ⟨i, w.1⟩
  obtain ⟨γ, o, k⟩ := ga _ _ z ((funext (elimBoundEqMul u u)).symm ▸ mulIdentity_51 (up r Finset.subset_union_right le_add_self)
    (up w Finset.subset_union_left le_self_add))
  have z' := L.subDep_2 (arithmeticActionMembership v.lv (b.g1 o) z)
  have l := b.natDegreeEqZeroLocus v z
  have l' := b.natDegreeEqZeroLocus v z'.1
  have f := (l'.2 ⟨l.1.1, b.fderivIdentity ((b.snd v).1 _ l.1.1).1 o l.1.2⟩).antisymm (l.2 ⟨l'.1.1,
    (congrArg (· ∈ _) (arithmeticActionIdentity_2 γ _)).mp (b.fderivIdentity ((b.snd v).1 _ l'.1.1).1 (inv_mem o) l'.1.2)⟩)
  obtain ⟨Y, y1Impl, y2⟩ := (cp _ l.1.1).2.le l.1.2
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := centerInvariant h v g a b l.1.1 y1Impl.1.1 y1Impl.1.2 y2
  have k1Impl : E.sd (elimBound_2 e x y) = _ := (b.natDegreeEqQ _ _ (L.submoduleSpanInduction (L.subDep_2 z))).2.symm.trans
    ((congrArg _ g2).trans ((b.natDegreeEqQ _ _ (L.submoduleSpanInduction g1)).2.trans (minpolyIdentityIdentity_4 h g1)))
  have k2Impl := elimBoundBound h i w.1 j
  have k3 : D.sd x ≤ _ := minpolyIdentityLeFinrank (subDepLeU (iffElimElimBound h g1))
  have k4 := (dimBound_4 v.n1 a.n continuousLinearMapInProof).trans (a.natDegreeEqQ _ _ (idealEqSubmoduleSubmodule h g1).1).2.le
  obtain ⟨β, b1Impl, _, rfl, b2Impl⟩ := (totalDegreeIdentity v.n1 a.n (a.mvPolynomialEqAeval w.1).1 y1Impl.1.1 (a.wInclusion_3 y1Impl.1.1.1 (singleton_subset_iff.2 y2))
    (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y1Impl.1.1.2.1)
  exact ⟨β, b1Impl, Y, mem_biUnion ⟨⟨_, k, (congrArg (fixedFieldMemIcc Δ) (submoduleSubmoduleIdentity z').2).trans f⟩, l.1.1⟩ y1Impl, b2Impl⟩
theorem cardEqGenus (h : UniformImpl D.L D.y₀ Γ) : MaximalEncardCondition D.L D.y₀ Γ := fun δ => (h.2 δ).imp fun C c V u => by
  have a := maxIdentity v ar
  replace c := (c V u).1
  unfold Optimal defect at c
  unfold dim chains Subvariety at c ⊢
  rw [a.e] at c ⊢
  change {W | SiegelModularVarieties.F.Optimal D.X (coeffEqSign D Γ) (Special D.L D.y₀ Γ) V W}.encard ≤ C at c
  refine ⟨c.trans' (encard_le_encard fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩), fun S w
    (d : SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) V = 1) s => ⟨_, (encard_image_le (fun Y => Classical.epsilon (· ∈ Y)) _).trans c,
      fun T t (l : SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) T + 2 ≤ SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) S) J j => ?_⟩⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := dimIdentity_3 (X := D.X) (𝓕 := coeffEqSign D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨totalDegreeIdentity v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [dimIdentity v.n1 a.n t]
    omega
  · obtain ⟨p1, p2⟩ := a.mvPolynomialEqAeval (wSubsetX w.1 j.1)
    obtain ⟨γ, g, _, rfl, z⟩ := Classical.epsilon_spec (p := (· ∈ fixedFieldMemIcc Γ {J})) p1.2.1
    refine ⟨γ, g, _, ⟨p1, a.wInclusion_3 w.1 (singleton_subset_iff.2 j.1), fun W i k k' => ?_⟩, z⟩
    have := ((v.n1 _ _ _ a.n).2.2.2.2 _ p1).2 W i k
    have := dimIdentity_3 (X := D.X) (𝓕 := coeffEqSign D Γ) t (a.wInclusion_3 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [totalDegreeIdentity v.n1 a.n i w k' (by omega), dimIdentity v.n1 a.n s]
    omega

end PureShimura.ProjectiveEmbedding
