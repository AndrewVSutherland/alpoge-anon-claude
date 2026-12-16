module

public import P.Framework.PointHyperplaneModels.ModelAxioms.Const
public import P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Sums
variable {K : Type} [Field K] {M N P : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev subInProof_89 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (A i)

private theorem aEqB_146 {μ : Type} [Fintype μ] {A B : M.Sub μ} (h : A ≤ B)
    (h' : FiniteMassSubmoduleSystem.rank B = FiniteMassSubmoduleSystem.rank A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (FiniteMassSubmoduleSystem.strictMono_rank hlt).ne' h'

omit [Fintype ι] in
theorem monotoneISupLeLe (c : FiniteMassSubmoduleSystem.LaxHom M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (subInProof_89 t fun i => c.app Unit (A i)) ≤ FiniteMassSubmoduleSystem.rank (subInProof_89 t A) := by
  rw [← c.rank_app κ (subInProof_89 t A)]
  refine FiniteMassSubmoduleSystem.strictMono_rank.monotone (iSup_le fun i => (c.map_le _ (A i)).trans ((c.app κ).mono ?_))
  exact le_iSup (fun j => SubmoduleSystem.Sub.columnImage (fun k => t k j) (A j)) i

omit [Fintype ι] in
theorem submatrixIdentity_27 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (subInProof_89 (t.submatrix r s) (A ∘ s)) = FiniteMassSubmoduleSystem.rank (subInProof_89 t A) := by
  classical
  have hsum : subInProof_89 (t.submatrix r s) (A ∘ s) = (subInProof_89 t A).map (selImpl K r) := by
    rw [subInProof_89, subInProof_89, FiniteMassSubmoduleSystem.submoduleSystemEqSub, ← s.surjective.iSup_comp]
    refine iSup_congr fun i => ?_
    rw [SubmoduleSystem.Sub.columnImage, SubmoduleSystem.Sub.columnImage, SubmoduleSystem.Sub.hIdentity]
    congr 1
    ext k' u
    simp [selImpl, Matrix.mul_apply]
  have hInrIdentity : selImpl K r.symm * selImpl K r = 1 := by rw [selIdentity, r.self_comp_symm, oneIdentity_6]
  rw [hsum, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (selImpl K r) (subInProof_89 t A), SubmoduleSystem.Sub.comapSubmoduleEqBot hInrIdentity, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot,
    add_zero]

theorem appSub_5 (c : FiniteMassSubmoduleSystem.LaxHom M N) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.app Unit U) {A : M.Sub κ}
    (hA : SubmoduleSystem.GeneratedBy 𝒰 κ A) : φ.app κ A = c.app κ A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot ι => rw [SubmoduleSystem.Hom.appEqBot, FiniteMassSubmoduleSystem.LaxHom.subEqBot_9]
  | inf _ _ hA hB =>
    refine (aEqB_146 ?_ (by rw [hφ, c.rank_app])).symm
    rw [φ.appIdentity, hA, hB]
    exact le_inf ((c.app _).mono inf_le_left) ((c.app _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine aEqB_146 ?_ (by rw [hφ, c.rank_app])
    rw [φ.appIdentity_3, hA, hB]
    exact sup_le ((c.app _).mono le_sup_left) ((c.app _).mono le_sup_right)
  | map t _ hA =>
    exact aEqB_146 (by rw [φ.app_map, hA]; exact c.map_le t _) (by rw [hφ, c.rank_app])
  | comap t _ hB =>
    exact (aEqB_146 (by rw [φ.app_comap, hB]; exact c.le_comap t _) (by rw [hφ, c.rank_app])).symm

theorem subIdentity_55 (c : FiniteMassSubmoduleSystem.LaxHom M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.genClosure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FiniteMassSubmoduleSystem.rank (subInProof_89 t fun i => c.app Unit (A i)) = FiniteMassSubmoduleSystem.rank (subInProof_89 t A)) :
    ∃ φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.app κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o => o.elim ⊤ Subtype.val
  obtain ⟨φ, hResidueField, hφ⟩ := FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap M N V (fun o => c.app Unit (V o)) rfl (c.app_top Unit)
    (fun ι _ => Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (FiniteMassSubmoduleSystem.genClosure.mono fun u hu =>
      FiniteMassSubmoduleSystem.aMembership_7 (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t => by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i => V (a (e i))) fun i => by
        rcases a (e i) with _ | ⟨u, hu⟩; exacts [top, hu]
      exact (submatrixIdentity_27 f e t fun i => V (a i)).symm.trans
        (hl.symm.trans (submatrixIdentity_27 f e t fun i => c.app Unit (V (a i))))
  refine ⟨φ, fun κ _ A => RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (s := {B | SubmoduleSystem.GeneratedBy 𝒰 κ B}) (f := φ.app κ)
    (g := c.app κ) (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (FiniteMassSubmoduleSystem.appSub φ (hφ κ) A B).le)
    (RealValuedLattice.subLeSubLeMapSupLe (c.app κ).monotone fun A B _ => by
      simp only [FiniteMassSubmoduleSystem.subCardEq, c.rank_app, le_refl])
    (fun B hB => appSub_5 c φ hφ (fun U hU => hResidueField (some ⟨U, hU⟩)) hB) A⟩

abbrev MatrixSubCarrier (M : FiniteMassSubmoduleSystem.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def supUnivEqISup (d : FiniteMassSubmoduleSystem.LaxHom M N) (q : MatrixSubCarrier M) : ℝ :=
  FiniteMassSubmoduleSystem.rank (subInProof_89 q.2.2.1 fun i => d.app Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → FiniteMassSubmoduleSystem.{0} K} {Ω : FiniteMassSubmoduleSystem.{0} K} (U : LieFinrankCondition 𝒰 N' Ω)
theorem LieFinrankCondition.clsIdentity_5 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => subInProof_89 t fun k => A k i) = subInProof_89 t fun k => U.cls Unit (A k) := by
  classical
  have key : ∀ (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι),
      U.cls κ (fun i => s.sup fun k => B k i) = s.sup fun k => U.cls κ (B k) := by
    intro B s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.clsEqBot κ
    | insert k s _ ih => simp only [Finset.sup_insert]; rw [U.idealInclusionIdentity, ih]
  simp only [subInProof_89, ← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k => U.idealInclusionIdentity_4 _ _)

end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem tendstoGt_37 (O : FamIsClosedIInterData K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → FamIsClosedIInterData K G)
    (d : ∀ i, ZModSubAppLeComapData O.a (O' i).a) : ∃ (Ω : FamIsClosedIInterData K G) (D : ZModSubAppLeComapData O.a Ω.a),
      (∀ x x', (∀ i, L2Filtration.IsOpposite ((d i).linearMapIff x) ((d i).linearMapIff x')) → L2Filtration.IsOpposite (D.linearMapIff x) (D.linearMapIff x')) ∧
      ∀ q, Tendsto (fun i => supUnivEqISup (d i).toLaxHom q) 𝒰 (𝓝 (supUnivEqISup D.toLaxHom q)) := by
  have honeImpl : ∀ i, (O' i).M.mass = 1 := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := existsSubGtCls 𝒰 (fun i => (O' i).M) honeImpl
  obtain ⟨a, ha⟩ := U.subEqApp honeImpl (fun _ => ⊤) (fun _ => .of_forall fun _ => Subgroup.mem_top _)
    fun i => (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, hfil⟩ := U.clsIdentity_2 honeImpl Set.univ Filter.univ_mem fun i _ => (d i).toLaxHom
  have hD : ∀ ι [Fintype ι] (S : O.M.Sub ι), D.app ι S = U.cls ι fun i => (d i).app ι S :=
    fun ι _ S => hgr ι S (fun i => (d i).app ι S) fun _ _ => rfl
  refine ⟨⟨Ω, a, U.eNNRealLeMetric honeImpl⟩, ⟨D, fun g ι _ S => ?_⟩, fun y y' hy => ?_, fun q => ?_⟩
  · rw [hD, hD]
    exact ha g ι _ _ (.of_forall fun i => ⟨Subgroup.mem_top g, (d i).zMod_5 g ι S⟩)
  · obtain ⟨ht, e⟩ := hfil y _ fun _ _ => rfl
    obtain ⟨ht', e'⟩ := hfil y' _ fun _ _ => rfl
    have hz := U.limIdentity_2 honeImpl 0 ht
    simp only [RadialMetricAction.valueEqZero_3] at hz
    show D.mapFiltration y ⊞₂ D.mapFiltration y' = 0
    rw [e, e', ← U.limIdentity honeImpl ht ht', ← hz]
    exact congrArg _ (funext hy)
  · obtain ⟨m, n, t, A⟩ := q
    simp only [supUnivEqISup, hD Unit]
    rw [← U.clsIdentity_5 t fun k i => (d i).app Unit (A k), U.idealInclusionIdentity_3]
    refine tendstoTendstoGt 𝒰 (C := m) (.of_forall fun i => abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
      ENNReal.toReal_nonneg, (FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top).trans_eq ?_⟩)
    rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, honeImpl]
    simp

theorem existsPreorderLift (O : FamIsClosedIInterData K G) {I : Type} [Nonempty I] (O' : I → FamIsClosedIInterData K G)
    (d : ∀ i, ZModSubAppLeComapData O.a (O' i).a) (dir : Directed (· ≥ ·) fun i => supUnivEqISup (d i).toLaxHom) :
    ∃ (Ω : FamIsClosedIInterData K G) (D : ZModSubAppLeComapData O.a Ω.a),
      (∀ x x', (∀ i, L2Filtration.IsOpposite ((d i).linearMapIff x) ((d i).linearMapIff x')) → L2Filtration.IsOpposite (D.linearMapIff x) (D.linearMapIff x')) ∧
      ∀ i, supUnivEqISup D.toLaxHom ≤ supUnivEqISup (d i).toLaxHom := by
  let L := fun i => supUnivEqISup (d i).toLaxHom
  let F : Filter I := ⨅ i, 𝓟 {j | L j ≤ L i}
  have : F.NeBot := by
    refine iInf_neBot_of_directed' (fun i i' => ?_)
      fun i => principal_neBot_iff.2 ⟨i, le_refl (L i)⟩
    obtain ⟨k, hk, hk'⟩ := dir i i'
    exact ⟨k, principal_mono.2 fun j hj => le_trans hj hk,
      principal_mono.2 fun j hj => le_trans hj hk'⟩
  obtain ⟨Ω, D, ihInProof_2, hlim⟩ := tendstoGt_37 O (Ultrafilter.of F) O' d
  refine ⟨Ω, D, ihInProof_2, fun i q => le_of_tendsto (hlim q) ?_⟩
  exact mem_of_superset (Ultrafilter.of_le F (mem_iInf_of_mem i (mem_principal_self _)))
    fun j (hj : L j ≤ L i) => hj q

private theorem degreeEqZero {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s (fun c hc hch y hy => h c hc hch y hy) x hx
  exact ⟨m, hm.1, fun y hy hymImpl => hm.2 hy hymImpl⟩

theorem existsChainIsChain (O : FamIsClosedIInterData K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, L2Filtration.IsOpposite (x j) (x' j)) :
    ∃ (O₁ : FamIsClosedIInterData K G) (d : ZModSubAppLeComapData O.a O₁.a), (∀ j, L2Filtration.IsOpposite (d.linearMapIff (x j)) (d.linearMapIff (x' j))) ∧
      ∀ (O₂ : FamIsClosedIInterData K G) (c : ZModSubAppLeComapData O₁.a O₂.a),
        (∀ j, L2Filtration.IsOpposite (c.linearMapIff (d.linearMapIff (x j))) (c.linearMapIff (d.linearMapIff (x' j)))) →
        supUnivEqISup (d.trans c).toLaxHom = supUnivEqISup d.toLaxHom := by
  let S : Set (MatrixSubCarrier O.M → ℝ) := {f | ∃ (O₁ : FamIsClosedIInterData K G) (d : ZModSubAppLeComapData O.a O₁.a),
    (∀ j, L2Filtration.IsOpposite (d.linearMapIff (x j)) (d.linearMapIff (x' j))) ∧ supUnivEqISup d.toLaxHom = f}
  obtain ⟨f, ⟨O₁, d, hd, rfl⟩, hminImpl⟩ := degreeEqZero S ⟨_, O, (SubAppZModLeComapData.reflImpl O.a).valueNonnegPolynomialLe, h, rfl⟩
    fun c hc hch y hy => by
    choose O' d hd e using fun z : c => hc z.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≥ ·) fun z : c => supUnivEqISup (d z).toLaxHom := by
      simp only [e]
      exact hch.directedOn.directed_val
    obtain ⟨Ω, D, ihInProof_2, hle⟩ := existsPreorderLift O O' d dir
    exact ⟨_, ⟨Ω, D, fun j => ihInProof_2 _ _ fun z => hd z j, rfl⟩,
      fun z hz => (hle ⟨z, hz⟩).trans_eq (e ⟨z, hz⟩)⟩
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have hle : supUnivEqISup (d.trans c).toLaxHom ≤ supUnivEqISup d.toLaxHom := fun q =>
    monotoneISupLeLe c.toLaxHom q.2.2.1 fun i => d.app Unit (q.2.2.2 i)
  exact le_antisymm hle (hminImpl _ ⟨O₂, d.trans c, hc, rfl⟩ hle)

end ArithmeticProofFramework.ResidueGeometry
