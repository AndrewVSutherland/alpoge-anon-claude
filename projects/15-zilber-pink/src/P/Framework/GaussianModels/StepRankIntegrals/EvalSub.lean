module
public import P.Framework.GaussianModelRealization.GaussianModels.HSInf

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem submoduleInProof_72.subEqEval_3 (f : A → B) (w : submoduleInProof_72 R A ι) :
    ∃ w' : submoduleInProof_72 R B ι, ∀ (M : SubmoduleSystem.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨v, hvImpl⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.inf v v', fun M U => by simp only [submoduleInProof_72.eval, hvImpl, hv']⟩
  | sup _ _ h h' =>
    obtain ⟨v, hvImpl⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.sup v v', fun M U => by simp only [submoduleInProof_72.eval, hvImpl, hv']⟩
  | map t _ h =>
    obtain ⟨v, hvImpl⟩ := h
    exact ⟨.map t v, fun M U => by simp only [submoduleInProof_72.eval, hvImpl]⟩
  | comap t _ h =>
    obtain ⟨v, hvImpl⟩ := h
    exact ⟨.comap t v, fun M U => by simp only [submoduleInProof_72.eval, hvImpl]⟩

private theorem submoduleInProof_72.subEqInf_2 {J : Type} (s : Finset J) (w : J → submoduleInProof_72 R A ι) : ∃ w' : submoduleInProof_72 R A ι,
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.comap 0 (.bot Unit), fun M U => by simp only [submoduleInProof_72.eval, comapSubmoduleEqTop, Finset.inf_empty]⟩
  | insert j s _ h =>
    obtain ⟨v, hvImpl⟩ := h
    exact ⟨.inf (w j) v, fun M U => by simp only [submoduleInProof_72.eval, hvImpl, Finset.inf_insert]⟩

private theorem submoduleInProof_72.subIdentity_174 (w : submoduleInProof_72 R A ι) (κ : Type) [Fintype κ] : ∃ w' : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.pi fun _ : κ => w.eval U := by
  obtain ⟨v, hvImpl⟩ := submoduleInProof_72.subEqInf_2 (Finset.univ : Finset κ) fun j => .comap (selImpl R fun i => (i, j)) w
  exact ⟨v, fun M U => by rw [hvImpl, Sub.subEqUniv]; rfl⟩

open Classical in
private theorem submoduleInProof_72.subEqEval_4 (w : submoduleInProof_72 R A ι) (w' : submoduleInProof_72 R A κ) : ∃ p : submoduleInProof_72 R A (ι × κ),
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).rectProd (w'.eval U) := by
  obtain ⟨v, hvImpl⟩ := submoduleInProof_72.subIdentity_174 w κ
  obtain ⟨v', hv'⟩ := submoduleInProof_72.subIdentity_174 w' ι
  exact ⟨.inf v (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v'),
    fun M U => by rw [Sub.rectProd, ← hvImpl, ← hv']; rfl⟩

theorem submoduleInProof_72.evalMembership_9 {I : Type*} {l : Filter I} {M : I → SubmoduleSystem.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleSystem.ClosedImpl (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : submoduleInProof_72 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact Eventually.of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem FiniteMassSubmoduleSystem.evalSubInProof {I : Type*} {l : Filter I} [l.NeBot] {M : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : submoduleInProof_72 R A ι), Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (w.eval (U i))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (w.eval V))))
    {𝒱 subInProof_60 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleSystem.ClosedImpl (𝒱 i)) (c' : ∀ i, SubmoduleSystem.ClosedImpl (subInProof_60 i))
    (h : ∀ i, (M i).Indep (𝒱 i) (subInProof_60 i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ subInProof_60 i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : SubmoduleSystem.GeneratedBy (Set.range fun a : Subtype p => V a) ι S) (hT : SubmoduleSystem.GeneratedBy (Set.range fun a : Subtype p' => V a) κ T) :
    FiniteMassSubmoduleSystem.rank (M := N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  obtain ⟨w, rfl⟩ := (SubmoduleSystem.submoduleSystemIffSubmodule _ S).1 hS
  obtain ⟨w', rfl⟩ := (SubmoduleSystem.submoduleSystemIffSubmodule _ T).1 hT
  obtain ⟨v, hvImpl⟩ := submoduleInProof_72.subEqEval_3 Subtype.val w
  obtain ⟨v', hv'⟩ := submoduleInProof_72.subEqEval_3 Subtype.val w'
  obtain ⟨q, hq⟩ := submoduleInProof_72.subEqEval_4 v v'
  have e := submoduleInProof_72.evalMembership_9 c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w
  have e' := submoduleInProof_72.evalMembership_9 c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'
  have key : ∀ᶠ i in l, FiniteMassSubmoduleSystem.rank (M := M i) (q.eval (U i)) = FiniteMassSubmoduleSystem.rank (v.eval (U i)) * FiniteMassSubmoduleSystem.rank (v'.eval (U i)) :=
    (e.and e').mono fun i hi => by rw [hq, hvImpl, hv']; exact h i _ hi.1 _ hi.2
  have := tendsto_nhds_unique ((lim q).congr' key) ((lim v).mul (lim v'))
  rwa [hq, hvImpl, hv'] at this

end ArithmeticProofFramework
