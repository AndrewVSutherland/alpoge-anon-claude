import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.CommuteDiagonalDiagonalMapTheory
open Set SiegelModularVarieties.F SubdomainZilberPink.DiffContDiffOnDifferentiableOnData

theorem logLeFinrank {α I : Type} [Fintype I] {S : I → Set α} {c : ℕ} (h : ∀ i, (S i).encard ≤ c) {T : Set α} (k : ∀ x ∈ T, ∃ i, x ∈ S i) :
    T.encard ≤ (Fintype.card I * c : ℕ) := by
  classical
  have : ∀ s : Finset I, (⋃ i ∈ s, S i).encard ≤ (s.card * c : ℕ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  exact (encard_le_encard fun x u => let ⟨i, v⟩ := k x u; mem_biUnion (Finset.mem_univ i) v).trans (this .univ)

variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X V W Y : Set A} {𝓕 𝓕' : Set (A → ℂ)} {subMembershipSubalgebra setInProof_3 : Set A → Prop}
variable (a V) in
def tendstoGtCoeff (q : G ⧸ Λ) : Set A := a q.out '' V
variable (a V) in
def linearIndependentInProof (s : Set (G ⧸ Λ)) : Set A := V ∩ ⋂ q ∈ s, tendstoGtCoeff a V q
variable (c : UniformlyEncardCondition a Λ X 𝓕 𝓕')
include c
theorem pNeNatDegree_2 (v : SiegelModularVarieties.F.ClosedImpl X 𝓕 V) {γ} (w : W ⊆ V) (b : W ⊆ a γ '' Y) (y : Y ⊆ linearIndependentInProof a V {q : G ⧸ Λ | W ⊆ tendstoGtCoeff a V q}) : a γ '' Y ⊆ V := by
  have := c.fin
  have logBound_4 : ∀ q : G ⧸ Λ, W ⊆ tendstoGtCoeff a V q → a γ '' Y ⊆ tendstoGtCoeff a V (γ • q) := fun q u => by
    rw [← MulAction.Quotient.mk_smul_out, tendstoGtCoeff, c.matrixAckMembership v, smul_eq_mul, c.mul _ _ (wSubsetX v)]
    exact image_mono fun x m => mem_iInter₂.1 (y m).2 q u
  have o : tendstoGtCoeff a V ((1 : G) : G ⧸ Λ) = V := (c.matrixAckMembership v 1).trans ((image_congr fun x u => (c.act x (wSubsetX v u)).1).trans (image_id' V))
  have m : MapsTo (γ • ·) {q : G ⧸ Λ | W ⊆ tendstoGtCoeff a V q} {q : G ⧸ Λ | W ⊆ tendstoGtCoeff a V q} := fun q u => b.trans (logBound_4 q u)
  obtain ⟨q, u, f⟩ := (((toFinite _).injOn_iff_bijOn_of_mapsTo m).1 (MulAction.injective γ).injOn).surjOn (w.trans o.superset)
  exact (logBound_4 q u).trans ((congrArg (tendstoGtCoeff a V) f).trans o).subset
variable (n1 : submoduleMatrix) (n : EmptyClosedUnionDimData X 𝓕) (differentiableOnGtEval : ∀ {W}, SiegelModularVarieties.F.Subvariety X 𝓕 W → SiegelModularVarieties.F.defect X 𝓕' setInProof_3 (inrBound a ⊤ W) = SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra W)
include n1 n
theorem statement_eq_proof_type (w : SiegelModularVarieties.F.Subvariety X 𝓕 W) (y : SiegelModularVarieties.F.Subvariety X 𝓕 Y) (e : inrBound a ⊤ Y = inrBound a ⊤ W) : ∃ q : G ⧸ Λ, tendstoGtCoeff a Y q = W := by
  obtain ⟨δ, t, l⟩ := zInclusion n1 n c.arrGt w y.1 ((wInclusion c.act (wSubsetX w.1)).trans e.superset)
  refine ⟨δ, (c.matrixAckMembership y.1 δ).trans ((c.strict n.wf w.1 (closedCondition_2 c.act c.arrGt t y) l ?_).antisymm l)⟩
  rintro _ ⟨x, u, rfl⟩
  exact e.subset ⟨δ, t, x, u, rfl⟩
include differentiableOnGtEval
theorem totalDegreeIffEval (v : SiegelModularVarieties.F.ClosedImpl X 𝓕' V) (w : SiegelModularVarieties.F.Optimal X 𝓕' setInProof_3 V W) : ∃ Y, SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V Y ∧ inrBound a ⊤ Y = W := by
  obtain ⟨Y, y, rfl⟩ := closedConditionIdentity c.cl n1 n c.act c.arrGt w.1
  refine ⟨Y, ⟨y, (wInclusion c.act (wSubsetX y.1)).trans w.2.1, fun Z z l u => ?_⟩, rfl⟩
  rw [← differentiableOnGtEval y, ← differentiableOnGtEval z]
  exact w.2.2 _ (c.intermediateFieldGt z) (ltOfLeOfNeMonotone n1 n c.act c.arrGt y z l) ((inrBoundInclusion u).trans ((c.cl V).1 v).2.subset)
theorem up (v : SiegelModularVarieties.F.ClosedImpl X 𝓕 V) (v' : SiegelModularVarieties.F.ClosedImpl X 𝓕 (linearIndependentInProof a V {q : G ⧸ Λ | W ⊆ tendstoGtCoeff a V q})) (w : SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V W) :
    SiegelModularVarieties.F.Optimal X 𝓕' setInProof_3 (inrBound a ⊤ (linearIndependentInProof a V {q : G ⧸ Λ | W ⊆ tendstoGtCoeff a V q})) (inrBound a ⊤ W) := by
  refine ⟨c.intermediateFieldGt w.1, inrBoundInclusion (subset_inter w.2.1 (subset_iInter₂ fun _ u => u)), fun W' x y z => ?_⟩
  obtain ⟨Y, y1Impl, y2, rfl⟩ := closedConditionIdentity_2 c.cl n1 n c.act c.arrGt x v' z
  obtain ⟨γ, t, b⟩ := zInclusion n1 n c.arrGt w.1 y1Impl.1 ((wInclusion c.act (wSubsetX w.1.1)).trans y.1)
  have hRLeY := closedCondition_2 c.act c.arrGt t y1Impl
  have e := subsetAntisymmMulMemEq c.act t (wSubsetX y1Impl.1)
  rw [← e, differentiableOnGtEval w.1, differentiableOnGtEval hRLeY]
  exact w.2.2 _ hRLeY ⟨b, fun l => y.2 (e.superset.trans (inrBoundInclusion l))⟩ (pNeNatDegree_2 c v w.2.1 b y2)

omit c n1 n differentiableOnGtEval in
theorem evalEqFderiv : SubmoduleMatrixBaseCondition_2 := fun n1 A G _ a Λ X 𝓕 𝓕' subMembershipSubalgebra setInProof_3 c n s1 s2 s3Impl => by
  have differentiableOnGtEval := fun {W} (w : SiegelModularVarieties.F.Subvariety X 𝓕 W) => dimHSEq c.cl n1 n c.act c.arrGt (fun S u γ _ => s1 S u γ) s2 s3Impl w
  refine ⟨fun V v => le_trans (encard_le_encard fun W => totalDegreeIffEval c n1 n differentiableOnGtEval v) (encard_image_le (inrBound a ⊤) _), fun b => ?_⟩
  have := c.fin
  have := Fintype.ofFinite (Set (G ⧸ Λ) × (G ⧸ Λ))
  choose! rep r1 r2 using fun W (w : SiegelModularVarieties.F.Subvariety X 𝓕' W) => closedConditionIdentity c.cl n1 n c.act c.arrGt w
  refine ⟨Fintype.card (Set (G ⧸ Λ) × (G ⧸ Λ)) * b, fun 𝒦 k V v => ?_⟩
  have m : ∀ s : Set (G ⧸ Λ), linearIndependentInProof a V s ∈ 𝒦 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [linearIndependentInProof, biInter_empty, inter_univ]
    | insert _ _ ih => rw [linearIndependentInProof, biInter_insert, inter_left_comm]; exact (k _ ((k V v).2.1 _)).2.2.1 _ ih
  refine logLeFinrank (S := fun i : Set (G ⧸ Λ) × (G ⧸ Λ) => (fun W => tendstoGtCoeff a (rep W) i.2) '' {W | SiegelModularVarieties.F.Optimal X 𝓕' setInProof_3 (inrBound a ⊤ (linearIndependentInProof a V i.1)) W})
    (fun i => (encard_image_le _ _).trans (k _ (m i.1)).2.2.2) fun W w => ?_
  obtain ⟨q, e⟩ := statement_eq_proof_type c n1 n w.1 (r1 _ (c.intermediateFieldGt w.1)) (r2 _ (c.intermediateFieldGt w.1))
  exact ⟨(_, q), _, up c n1 n differentiableOnGtEval (k V v).1 (k _ (m _)).1 w, e⟩

end PureShimura.ProjectiveEmbedding.CommuteDiagonalDiagonalMapTheory
