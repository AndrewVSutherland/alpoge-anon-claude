import P.PureShimuraBounds.PolydiscPointCounting.GeneratorsCondition
import P.PureShimuraBounds.AlgebraicPointConditions.DimIsLeast
import P.PureShimuraBounds.AlgebraicPointConditions.ThreePosCountable

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.G
open PureShimura PureShimura.mvPolynomialInProof_2 PureShimura.LinearIndependentEvalCondition Set
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (wSubsetX)

theorem cardEmpty (v : padicAlgCl) {D : Dt} {Γ} (ar : DimCondition D.L D.y₀ Γ) {C : ℕ → ℕ} (h : OptimalBound D.L D.y₀ Γ C) : CutOutInWeightMaximalCondition D.L D.y₀ Γ C :=
    fun δ V u => by
  classical
  have a := maxIdentity v ar
  obtain ⟨c1, c2, c3Impl⟩ := (h V (u.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ => And.right, t.2⟩)).2 δ u
  have k : ∀ 𝒲 ⊆ {W | Optimal D.L D.y₀ Γ V W}, NcardCutOutInWeightCondition D.L D.y₀ Γ (C δ) 𝒲 := fun 𝒲 l =>
    ⟨c1.subset l, (ncard_le_ncard l c1).trans c2, fun W w => c3Impl W (l w)⟩
  unfold Optimal defect at k
  unfold dim chains Subvariety at k ⊢
  rw [a.e] at k ⊢
  change ∀ 𝒲 ⊆ {W | SiegelModularVarieties.F.Optimal D.X (coeffEqSign D Γ) (Special D.L D.y₀ Γ) V W}, _ at k
  refine ⟨k _ fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩, fun S (w : SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Γ) V) s => ?_⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := dimIdentity_3 (X := D.X) (𝓕 := coeffEqSign D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨totalDegreeIdentity v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [dimIdentity v.n1 a.n t]
    omega
  have f := k {W | SiegelModularVarieties.F.Optimal D.X (coeffEqSign D Γ) (Special D.L D.y₀ Γ) V W ∧ W ⊂ V} fun _ => And.left
  have o : ∀ T, Special D.L D.y₀ Γ T → SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) V + SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) T < SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) S →
      V ∩ T ⊆ ⋃₀ {W | SiegelModularVarieties.F.Optimal D.X (coeffEqSign D Γ) (Special D.L D.y₀ Γ) V W ∧ W ⊂ V} := fun T t d J j => by
    obtain ⟨W, x1, x2Impl, powBoundInProof_2⟩ := U.CountableToSetAckSuccRightLeAckTheory.existsSSupMemDim v.n1 a.n (Special D.L D.y₀ Γ) (a.mvPolynomialEqAeval (wSubsetX w.1 j.1)).1
      (a.wInclusion_3 w.1 (singleton_subset_iff.2 j.1))
    refine ⟨W, ⟨x2Impl, x2Impl.2.1, fun z => ?_⟩, x1 (xInclusion _ _ rfl)⟩
    have := dimIdentity_3 (X := D.X) (𝓕 := coeffEqSign D Γ) t (a.wInclusion_3 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [x2Impl.2.1.antisymm z, dimIdentity v.n1 a.n s] at powBoundInProof_2
    omega
  refine ⟨⟨_, f, fun _ => And.right, o⟩, fun (d : SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) V = 1) => ⟨f.1.toFinset.image fun Y => Classical.epsilon (· ∈ Y),
    Finset.card_image_le.trans ((ncard_eq_toFinset_card _ f.1).ge.trans f.2.1),
    fun T t (l : SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) T + 2 ≤ SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) S) J j => ?_⟩⟩
  obtain ⟨Y, y, m⟩ := o T t (by omega) j
  have := ((v.n1 _ _ _ a.n).2.2.2.2 Y y.1.1).2 V w y.2
  obtain ⟨γ, g, _, rfl, z⟩ := (totalDegreeIdentity v.n1 a.n (a.mvPolynomialEqAeval (wSubsetX w.1 j.1)).1 y.1.1
    (a.wInclusion_3 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
  exact ⟨γ, g, Finset.mem_image.2 ⟨Y, f.1.mem_toFinset.2 y, z⟩⟩
theorem cardEqGenus (v : padicAlgCl) (h : EffectiveBound) : GeneratorsCondition := fun n L J Γ s m a i =>
  cardEmpty (D := ⟨n, L, J, m⟩) v ⟨i.1, i.2.elim fun T t => ⟨T, T.finite_toSet, t.2⟩⟩ (h n L J Γ s m a i)

end PureShimuraBounds.G
