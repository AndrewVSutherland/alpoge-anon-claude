module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u v

variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem surjectiveBound {t : Set X} (ht : t.Finite) :
    ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, f, hf⟩ := ht.fin_embedding
  exact ⟨n, f, f.injective, hf⟩

theorem aevalAevalEqEvalEval {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) :
    ∃ f : α → β, x = w ∘ f := by
  exact ⟨fun a => (h ⟨a, rfl⟩).choose, funext fun a => (h ⟨a, rfl⟩).choose_spec.symm⟩

theorem polynomialNeNum (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, hr⟩ := surjectiveBound ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := aevalAevalEqEvalEval (x := x) (w := w) (hr ▸ subset_union_left)
  obtain ⟨g, hg⟩ := aevalAevalEqEvalEval (x := y) (w := w) (hr ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem comapSubmoduleEqS {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.comap (selImpl R f)).map (selImpl R f) = S := by
  ext z
  rw [Sub.selIff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.comapSubmoduleIff_2.1 hx,
    fun hz => ⟨extend f z 0, Sub.comapSubmoduleIff_2.2 (by rwa [extend_comp hf]), extend_comp hf z 0⟩⟩

private theorem comapSubmoduleEqSel_3 {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.comap (selImpl R (Sum.map f g))).map (selImpl R Sum.inl) =
      (T.map (selImpl R Sum.inl)).comap (selImpl R f) := by
  ext y
  simp only [Sub.selIff, Sub.comapSubmoduleIff_2]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0), ?_, rfl⟩
    rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr]

theorem comapSubmoduleEqSel_2 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.comap (selImpl R (Sum.map f id))).map (selImpl R Sum.inl) =
      (T.map (selImpl R Sum.inl)).comap (selImpl R f) :=
  comapSubmoduleEqSel_3 f injective_id T

theorem infInfComm (c : M.RealZMODCondition) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') :
    c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T, inf_comm T]
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem frameIff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem pullIdentity_9 (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.comap (selImpl R f)) :=
  Submodule.ext fun ω => (Sub.comapSubmoduleIff_2 (x := ω ∘ z)).symm

theorem pullIdentity_20 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

private theorem pullEqTop {α : Type} [Fintype α] (x : α → X) : pull x (⊤ : M.Sub α) = ⊤ :=
  Submodule.comap_top _

theorem sLeT_5 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := by
  rw [Sub.iffIffConst]
  intro x hx
  have hm := h (x := extend z x 0) (by rwa [frameIff, extend_comp hz])
  rwa [frameIff, extend_comp hz] at hm

def subringInProof_3 (M : SubmoduleSystem.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem subringPull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : subringInProof_3 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem subringInProof_3.mono {s t : Set X} {A} (h : subringInProof_3 M s A) (hst : s ⊆ t) : subringInProof_3 M t A := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := h
  exact ⟨ι', inferInstance, x, S, hx.trans hst, rfl⟩

theorem subringTop (s : Set X) : subringInProof_3 M s ⊤ := by
  exact ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, (pullEqTop _).symm⟩

theorem subringInProof_3.degreeOfLeN {s : Set X} {A B} (hA : subringInProof_3 M s A) (hB : subringInProof_3 M s B) : subringInProof_3 M s (A ⊓ B) := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ', _, y, T, hy, rfl⟩ := hB
  refine ⟨ι' ⊕ κ', inferInstance, Sum.elim x y,
    S.comap (selImpl R Sum.inl) ⊓ T.comap (selImpl R Sum.inr), Sum.elim_range x y ▸ union_subset hx hy,
    by rw [pullIdentity_20, ← pullIdentity_9, ← pullIdentity_9]; rfl⟩

theorem subringInf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, subringInProof_3 M s (A j)) : subringInProof_3 M s (G.inf A) := by
  exact Finset.inf_induction (p := subringInProof_3 M s) (subringTop s) (fun _ ha _ hb => ha.degreeOfLeN hb) h

def Le (c : M.RealZMODCondition) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.RealZMODCondition} {A B C : Submodule R (X → M.W)}

theorem pullInProof_4 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, inferInstance, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.relBound_17 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.pullInProof (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, h1, h2, h3.trans hBC⟩

theorem subringInProof_3.pullOfLe {s : Set X} (h : subringInProof_3 M s A) : Le c A A := by
  obtain ⟨ι', _, x, S, _, rfl⟩ := h
  exact pullInProof_4 x (c.of_le le_rfl)

theorem subringTopUniv : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, by rw [pullEqTop]; exact le_top, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, h6Impl⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polynomialNeNum x y
  rw [pullIdentity_9] at h1 h3 h4 h6Impl
  refine ⟨Fin n, inferInstance, w, S.comap (selImpl R f), T'.comap (selImpl R g), h1, ?_, h6Impl⟩
  exact c.trans (c.comap _ h2) (c.trans (c.of_le (sLeT_5 hw (h3.trans h4))) (c.comap _ h5))

theorem Le.degreeOfLeN (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, h6Impl⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polynomialNeNum x y
  rw [pullIdentity_9] at h1 h3 h4 h6Impl
  refine ⟨Fin n, inferInstance, w, S.comap (selImpl R f) ⊓ S'.comap (selImpl R g),
    T.comap (selImpl R f) ⊓ T'.comap (selImpl R g), ?_, infInfComm c (c.comap _ h2) (c.comap _ h5), ?_⟩
  · rw [pullIdentity_20]
    exact le_inf h1 h4
  · rw [pullIdentity_20]
    exact inf_le_inf h3 h6Impl

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polynomialNeNum z x
  have hf : Injective f := hz.of_comp
  rw [pullIdentity_9, pullIdentity_9] at h1 h3
  simpa only [comapSubmoduleEqS hf] using c.map (selImpl R f) <|
    c.trans (c.of_le (sLeT_5 hw h1)) (c.trans (c.comap _ h2) (c.of_le (sLeT_5 hw h3)))

theorem Le.elim {s : Set X} (hC : subringInProof_3 M s C) (hA : subringInProof_3 M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (hysImpl : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selImpl R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hd, hdr⟩ := surjectiveBound (tfin.inter_of_left s)
  obtain ⟨m, e, he, torsionPoints_2⟩ := surjectiveBound (tfin.sdiff (t := s))
  have hz : Injective (Sum.elim d e) :=
    hd.sumElim he fun i j hij => (torsionPoints_2.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := aevalAevalEqEvalEval (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := aevalAevalEqEvalEval (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := aevalAevalEqEvalEval (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := aevalAevalEqEvalEval (x := y) (w := e) (by
    rw [torsionPoints_2]
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_union_right ⟨j, rfl⟩, hysImpl j⟩)
  obtain ⟨hu, rfl⟩ := aevalAevalEqEvalEval (x := u) (w := Sum.elim d e) (by
    rw [Sum.elim_range, hdr, torsionPoints_2, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  have hg : Injective gy := hy.of_comp
  rw [← Sum.elim_comp_map] at h1
  have h1Impl : pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ pull (Sum.elim d e ∘ Sum.map fx gy) T ≤
      pull (Sum.elim d e ∘ hu) S' := h1
  have h3Impl : pull (Sum.elim d e ∘ hu) T' ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q := h3
  rw [pullIdentity_9, pullIdentity_9, pullIdentity_9, ← pullIdentity_20] at h1Impl
  rw [pullIdentity_9, pullIdentity_9] at h3Impl
  rw [← selIdentity, ← Sub.comapEqV] at h1Impl h3Impl
  have key := c.map (selImpl R Sum.inl) (c.trans (c.of_le (sLeT_5 hz h1Impl))
    (c.trans (c.comap (selImpl R hu) h2) (c.of_le (sLeT_5 hz h3Impl))))
  rw [comapSubmoduleEqS Sum.inl_injective, inf_comm, Sub.comapSubmoduleIdentity_2,
    comapSubmoduleEqSel_3 fx hg] at key
  refine ⟨Fin k, inferInstance, d, (T.map (selImpl R Sum.inl)).comap (selImpl R fx) ⊓ P.comap (selImpl R fa),
    Q.comap (selImpl R fb), ?_, key, ?_⟩
  · rw [pullIdentity_20, ← pullIdentity_9, ← pullIdentity_9, inf_comm]
  · rw [← pullIdentity_9]

def ev (M : SubmoduleSystem.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

theorem depIdentity_2 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def liftInProof_4 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem liftIdentity_14 {α : Type} (x : α → X) (ω : X → M.W) : ev M (liftInProof_4 R x) ω = ω ∘ x :=
  funext fun i => by simp [depIdentity_2, liftInProof_4]

theorem arithmeticActionIdentity_61 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (arithmeticAction (X →₀ R) t v) ω = arithmeticAction M.W t (ev M v ω) :=
  funext fun k => by simp [depIdentity_2, arithmeticActionEqSum, map_sum, map_smul]

theorem addIdentity_16 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω :=
  funext fun i => by simp [depIdentity_2]

theorem evalIdentity_16 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω :=
  funext fun i => by simp [depIdentity_2]

theorem mvPolynomialIdentity_11 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω :=
  funext fun i => by simp [depIdentity_2]

theorem depEqConstantCoeff {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 :=
  funext fun i => by simp [depIdentity_2]

theorem isUnitEqFinsupp (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = arithmeticAction (X →₀ R) V (liftInProof_4 R x) := by
  classical
  obtain ⟨n, w, hw, hr⟩ := surjectiveBound (t := ⋃ i, ((v i).support : Set X))
    (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [arithmeticActionEqSum, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map ⟨w, hw⟩) ?_ _ (by simp),
    Finset.sum_map]
  · simp [liftInProof_4]
  · intro a ha
    have : a ∈ range w := hr ▸ mem_iUnion.2 ⟨i, ha⟩
    simpa using this

def intermediateFieldGt {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem iffInterIdentityInterSelf {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ intermediateFieldGt v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem liftEqPull {α : Type} (x : α → X) (S : M.Sub α) : intermediateFieldGt (liftInProof_4 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [iffInterIdentityInterSelf, frameIff, liftIdentity_14]

theorem arithmeticActionEqComapSubmodule (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    intermediateFieldGt (arithmeticAction (X →₀ R) t v) S = intermediateFieldGt v (S.comap t) :=
  Submodule.ext fun ω => by rw [iffInterIdentityInterSelf, iffInterIdentityInterSelf, arithmeticActionIdentity_61, Sub.submoduleSystemIffArithmeticAction]

theorem pullComap (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (intermediateFieldGt v S) (intermediateFieldGt v T) := by
  obtain ⟨n, x, V, rfl⟩ := isUnitEqFinsupp v
  rw [arithmeticActionEqComapSubmodule, arithmeticActionEqComapSubmodule, liftEqPull, liftEqPull]
  exact pullInProof_4 x (c.comap V h)

end ArithmeticProofFramework.ElimCompMapPullTheory
