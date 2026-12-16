module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
open SubmoduleSystem SubmoduleSystem.Sub

section prod
variable {I : Type} {M : I → SubmoduleSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def submoduleSystemProductSubmodules_2 (S : ∀ i, (M i).Sub ι) : (SubmoduleSystem.productSubmodules M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem iffDiteEqLeft (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (submoduleSystemProductSubmodules_2 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem arithmeticActionIdentity_101 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => arithmeticAction (∀ i, (M i).W) t x k i) = arithmeticAction (M i).W t fun k => x k i := by
  funext k; simp [arithmeticAction, Finset.sum_apply]

theorem subEqBot_18 : submoduleSystemProductSubmodules_2 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  aEqB fun x => (iffDiteEqLeft _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem subEqTop_17 : submoduleSystemProductSubmodules_2 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  aEqB fun x => (iffDiteEqLeft _ x).trans (by simp)

theorem forallAndAndCongrGt (S T : ∀ i, (M i).Sub ι) :
    submoduleSystemProductSubmodules_2 (fun i => S i ⊓ T i) = submoduleSystemProductSubmodules_2 S ⊓ submoduleSystemProductSubmodules_2 T :=
  aEqB fun x => (iffDiteEqLeft _ x).trans <| by
    simp [forall_and]; exact (and_congr (iffDiteEqLeft S x) (iffDiteEqLeft T x)).symm

theorem iffGt (S T : ∀ i, (M i).Sub ι) :
    submoduleSystemProductSubmodules_2 (fun i => S i ⊔ T i) = submoduleSystemProductSubmodules_2 S ⊔ submoduleSystemProductSubmodules_2 T := by
  refine aEqB fun x => (iffDiteEqLeft _ x).trans ?_
  simp only [subMatrixEq_2, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (iffDiteEqLeft S _).2 hy, fun k i => z i k, (iffDiteEqLeft T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (iffDiteEqLeft S y).1 hy i, _, (iffDiteEqLeft T z).1 hz i, rfl⟩

theorem diteEqLeftGt_2 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    submoduleSystemProductSubmodules_2 (fun i => (S i).map t) = (submoduleSystemProductSubmodules_2 S).map t := by
  refine aEqB fun x => (iffDiteEqLeft _ x).trans ?_
  simp only [arithmeticActionIdentity_14, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (iffDiteEqLeft S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (arithmeticActionIdentity_101 t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (iffDiteEqLeft S y).1 hy i, (arithmeticActionIdentity_101 t y i).symm⟩

theorem comapSubmoduleIdentity_86 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    submoduleSystemProductSubmodules_2 (fun i => (S i).comap t) = (submoduleSystemProductSubmodules_2 S).comap t :=
  aEqB fun x => (iffDiteEqLeft _ x).trans <| Iff.symm <| (iffDiteEqLeft S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => arithmeticAction (SubmoduleSystem.productSubmodules M).W t x k i) = _ from arithmeticActionIdentity_101 t x i]; rfl

private theorem supIdentity_32 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    submoduleSystemProductSubmodules_2 (fun i => s.sup fun j => F j i) = s.sup fun j => submoduleSystemProductSubmodules_2 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact subEqBot_18
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [iffGt, ih]

private theorem infIdentity_8 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    submoduleSystemProductSubmodules_2 (fun i => s.inf fun j => F j i) = s.inf fun j => submoduleSystemProductSubmodules_2 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact subEqTop_17
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [forallAndAndCongrGt, ih]

theorem unfoldUnivGt_2 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    submoduleSystemProductSubmodules_2 (fun i => detNeZero_2 q fun j => U j i) = detNeZero_2 q fun j => submoduleSystemProductSubmodules_2 (U j) :=
  (supIdentity_32 _ _).trans (congrArg _ (funext fun _ => diteEqLeftGt_2 _ _))

theorem unfoldUnivGt (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    submoduleSystemProductSubmodules_2 (fun i => mvPolynomialIffEval p fun j => K j i) = mvPolynomialIffEval p fun j => submoduleSystemProductSubmodules_2 (K j) :=
  (infIdentity_8 _ _).trans (congrArg _ (funext fun _ => comapSubmoduleIdentity_86 _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R)

theorem keySub {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → MeasuredSubmoduleSystem.{0} ℚ) (U : C → ∀ i, (M i).toSubmoduleSystem.Sub Unit) (K : R → ∀ i, (M i).toSubmoduleSystem.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (detNeZero_2 q fun j => U (a j) i) (mvPolynomialIffEval p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (PreorderSubMonotoneTagData r) := by
  obtain ⟨N, φ, -, hφ⟩ := FiniteMassSubmoduleSystem.tendstoIff_2 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (submoduleSystemProductSubmodules_2 S)) (φ.app ι (submoduleSystemProductSubmodules_2 T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (iffDiteEqLeft S) (iffDiteEqLeft T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (submoduleSystemProductSubmodules_2 (U a)), fun b => φ.app Unit (submoduleSystemProductSubmodules_2 (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).rel_eq_zero_of_le)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).rel_eq_zero_of_le)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [unfoldUnivGt_2, appIdentity_30]; rfl)
    (by rw [unfoldUnivGt, appIdentity_24]; rfl)).trans (lim _ _ _ (hN a b p q))

def mvPolynomialIdentity_12 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem ultrafilterAtTop
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (PreorderSubMonotoneTagData (r.pull (mvPolynomialIdentity_12 s) (mvPolynomialIdentity_12 t)))) :
    Nonempty (PreorderSubMonotoneTagData r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine keySub r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.toMeasuredSubmoduleSystem)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).monotoneInProof_7 e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).monotoneInProof_10 e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
