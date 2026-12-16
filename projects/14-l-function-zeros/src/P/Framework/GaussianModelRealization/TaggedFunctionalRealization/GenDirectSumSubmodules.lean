module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

omit [Fintype κ] in
theorem matrixIff_11 [DecidableEq κ] {t : Matrix κ ι R} : ValuationSubringFintyCondition t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem matrixInProof_642 {f : κ → ι} (hf : Function.Injective f) : ValuationSubringFintyCondition (matrixInProof_76 R f) := by
  classical exact matrixIff_11.2 ⟨_, matrixEqOne_21 hf⟩

theorem matrixFromCols [DecidableEq κ] (t : Matrix κ ι R) : ValuationSubringFintyCondition (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrixIff_11.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem SubmoduleSystem.Sub.matrixIffEq {M : SubmoduleSystem.{u} R} {t : Matrix κ ι R} (h : ValuationSubringFintyCondition t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrixIff_11.1 h
  exact powEqObj hs U

private theorem relBound_8 (M : MeasuredSubmoduleSystem.{u} R) (t : Matrix κ ι R) (B B' : M.toSubmoduleSystem.Sub κ) :
    M.rel (B.comap t) (B'.comap t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.comap t) B', ← M.relIdentity B B']
  exact M.relBound_3 (sup_le_sup_right (comapSubmoduleLeB t B) _) _

namespace GenDirectSumSubmodulesMatrixSubCases
def genDirectSumSubmodules (f : A → B) : ∀ {ι : Type} [Fintype ι], GenDirectSumSubmodulesMatrixSubCases R A ι → GenDirectSumSubmodulesMatrixSubCases R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.directSumSubmodules _ _ _ _ _ _ _ e e' => .directSumSubmodules (e.genDirectSumSubmodules f) (e'.genDirectSumSubmodules f)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.map _ _ _ _ _ _ _ t h e => .map t h (e.genDirectSumSubmodules f)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.elimFromRows _ _ _ _ _ _ _ t e e' => .elimFromRows t (e.genDirectSumSubmodules f) (e'.genDirectSumSubmodules f)

variable {M : SubmoduleSystem.{u} R}
theorem evalIdentity_73 (f : A → B) (U : B → M.Sub Unit) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : (e.genDirectSumSubmodules f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [genDirectSumSubmodules, eval, Function.comp_apply, *]

theorem evalBoundInProof_7 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | directSumSubmodules _ _ ih ih' => exact Sub.directSumSubmodulesBound ih ih'
  | map t _ _ ih => exact Sub.monoIdentity t ih
  | elimFromRows t _ _ ih ih' => exact inf_le_inf ih (Sub.monotoneSetoid t ih')

theorem evalIdentity_101 (V : M.Sub Unit) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (nIdentity V).symm
  | directSumSubmodules _ _ ih ih' => simp only [eval, ih, ih', directSumSubmodulesIdentity_2]
  | map t h _ ih =>
    simp only [eval, ih]
    exact SubmoduleSystem.Sub.matrixIffEq h V
  | elimFromRows t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.comapSubmoduleIff.1 (arithmeticActionSumMemLe t V))

private theorem subIdentity_213 (a : A) {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A κ, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (matrixInProof_642 hf) e, fun M U => by
    simp only [eval, he]
    exact SubmoduleSystem.Sub.matrixIffEq (matrixInProof_642 hf) _⟩

theorem evalIdentity_21 (a : A) (ι : Type) [Fintype ι] :
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h => ?_) (subIdentity_213 a (f := PEmpty.elim) (fun x => x.elim)
      ⟨.gen a, fun M U => (nIdentity _).symm⟩) (fun α _ ⟨e, he⟩ => ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact subIdentity_213 a e.symm.injective h
  · refine subIdentity_213 a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.directSumSubmodules (.gen a), fun M U => ?_⟩
    simp only [eval, he, directSumSubmodulesIdentity_2, nIdentity]

theorem inductionEmptyOptionOfEquiv (a : A) (ι : Type) [Fintype ι] : Nonempty (GenDirectSumSubmodulesMatrixSubCases R A ι) :=
  (evalIdentity_21.{0} (R := R) a ι).elim fun e _ => ⟨e⟩

theorem subLeRel_3 (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : ∃ l : List A, ∀ (M : MeasuredSubmoduleSystem.{u} R) (U V : A → M.toSubmoduleSystem.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | directSumSubmodules _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    simp only [eval, M.relIdentity_13, List.map_append, List.sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V => le_trans ?_ (hl M U V)⟩
    simp only [eval, M.relIdentity_21]
    exact M.relBound _ le_sup_left
  | elimFromRows t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => (M.relBound_15 _ _ _ _).trans ?_⟩
    simp only [List.map_append, List.sum_append]
    exact add_le_add (hl M U V) ((relBound_8 M t _ _).trans (hl' M U V))

variable {M : MeasuredSubmoduleSystem.{u} R}
theorem relDistinct_12 {U V : A → M.toSubmoduleSystem.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := subLeRel_3 e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem evalGt_12 {α : Type} {l : Filter α} {U V : α → A → M.toSubmoduleSystem.Sub Unit}
    (h : ∀ a, M.CondSuccCondition l (fun x => U x a) fun x => V x a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    M.CondSuccCondition l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := subLeRel_3 e
  refine MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe ?_ (.of_forall fun x => hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

theorem evalBoundInProof_8 {M : SubmoduleSystem.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, nIdentity] using h a
  | directSumSubmodules _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx => (directSumSubmodulesIdentity_2 _).trans_le (Sub.directSumSubmodulesBound hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx => (SubmoduleSystem.Sub.matrixIffEq ht _).symm.trans_le (Sub.monoIdentity t hx)
  | elimFromRows t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx =>
      le_inf hx.1 ((Sub.comapSubmoduleIff.1 (arithmeticActionSumMemLe t _)).trans (Sub.monotoneSetoid t hx.2))
end GenDirectSumSubmodulesMatrixSubCases

theorem MeasuredSubmoduleSystem.relIdentity_34 (M : MeasuredSubmoduleSystem.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : ValuationSubringFintyCondition (Matrix.fromRows k p)) {P : M.toSubmoduleSystem.Sub ι} {V : M.toSubmoduleSystem.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ Sub.comap k ⊥).map p) (V.pow κ) := by
  classical
  have hk : matrixInProof_76 R (Sum.inl : μ → μ ⊕ κ) * Matrix.fromRows k p = k := by ext; simp [matrixEqSubmatrix]
  have hp : matrixInProof_76 R (Sum.inr : κ → μ ⊕ κ) * Matrix.fromRows k p = p := by ext; simp [matrixEqSubmatrix]
  have hB : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) :=
    (SubmoduleSystem.Sub.matrixIffEq h V).symm.trans_le (Sub.monoIdentity _ hV)
  set K := Sub.comap (matrixInProof_76 R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.toSubmoduleSystem.Sub μ)
  have hkerImpl : K ⊓ Sub.comap (matrixInProof_76 R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx => Sub.subIff_3.2 <| funext fun j => by
      rw [iffIff, comapSubmoduleIff_4, comapSubmoduleIff_4, Sub.subIff_3, Sub.subIff_3] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (matrixInProof_76 R Sum.inr) = V.pow κ := by
    refine le_antisymm ((Sub.monoIdentity _ inf_le_left).trans (arithmeticActionSumMemLe _ _)) fun y hy => ?_
    refine ⟨Sum.elim 0 y, ⟨aevalMemSubmodule_3.2 fun j => ?_, comapSubmoduleIff_4.2 (Sub.subIff_3.2 rfl)⟩,
      by rw [arithmeticActionIdentity_19]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, aevalMemSubmodule_3.1 hy i]
  rw [M.relIdentity_8 (matrixInProof_76 R (Sum.inl : μ → μ ⊕ κ)) hB, Sub.hIdentity, hk,
    SubmoduleSystem.Sub.matrixIffEq (matrixInProof_642 Sum.inl_injective)]
  congr 1
  rw [M.relIdentity_3 (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.relIdentity_31 (matrixInProof_76 R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans hkerImpl.le)),
    ← Sub.comapSubmoduleIdentity_2, Sub.comapEqV, hk, Sub.hIdentity, hp, hV']

end ArithmeticProofFramework
