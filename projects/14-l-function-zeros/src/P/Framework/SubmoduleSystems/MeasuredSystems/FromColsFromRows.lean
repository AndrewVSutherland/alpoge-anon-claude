module

public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.SubmoduleSystems.MeasuredSystems.GeneralPosition

@[expose] public section

open Matrix
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def bindEqAdd (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (arithmeticAction W k)).map (arithmeticAction W p)

variable {U}

theorem arithmeticActionIff_4 {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ bindEqAdd U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ arithmeticAction W k y = 0 ∧ arithmeticAction W p y = x := by
  simp only [bindEqAdd, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearMap.mem_ker, and_assoc]

private theorem elimIff_2 {α β M : Type*} [Zero M] {f : α → M} {g : β → M} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => hf ▸ hg ▸ Sum.elim_zero_zero⟩

theorem arithmeticActionIff_7 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    arithmeticAction W (fromRows k k') y = 0 ↔ arithmeticAction W k y = 0 ∧ arithmeticAction W k' y = 0 := by
  rw [arithmeticActionEqElim]
  exact elimIff_2

theorem arithmeticActionIff_6 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    arithmeticAction W (fromBlocks k 0 0 k') y = 0 ↔
      arithmeticAction W k (fun j => y (.inl j)) = 0 ∧ arithmeticAction W k' (fun j => y (.inr j)) = 0 := by
  rw [arithmeticActionEqElim_2]
  simp only [arithmeticActionEqZero, add_zero, zero_add]
  exact elimIff_2

theorem elimIffArithmeticAction {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ bindEqAdd U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arithmeticAction W k (Sum.elim y z) = 0 ∧ arithmeticAction W p (Sum.elim y z) = x := by
  rw [arithmeticActionIff_4]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e : Sum.elim (fun j => y (.inl j)) (fun j => y (.inr j)) = y := Sum.elim_comp_inl_inr y
    exact ⟨_, _, fun j => hy (.inl j), fun j => hy (.inr j), e ▸ hk, e ▸ hp⟩
  · rintro ⟨y, z, hy, hz, hk, hp⟩
    exact ⟨Sum.elim y z, fun | .inl j => hy j | .inr j => hz j, hk, hp⟩

theorem matrixEqBot_6 (a : ν → T) (k : Matrix μ ν R) : bindEqAdd U a k (0 : Matrix ι ν R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, -, rfl⟩ := arithmeticActionIff_4.1 hx
  exact (Submodule.mem_bot R).2 (arithmeticActionEqZero y)

theorem aevalIdentity_55 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (bindEqAdd U a k p).map (arithmeticAction W t) = bindEqAdd U a k (t * p) := by
  rw [bindEqAdd, bindEqAdd, arithmeticActionIdentity_12, Submodule.map_comp]

theorem comapEqFromRows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    bindEqAdd U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arithmeticAction W t) = bindEqAdd U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, arithmeticActionIff_4,
    arithmeticActionIff_7, arithmeticActionIdentity]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, ht⟩
    exact ⟨y, hy, ⟨hk, ht⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, ht⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, ht⟩

theorem elimIdentity_77 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) :
    bindEqAdd U a k p ⊔ bindEqAdd U a' k' p' =
      bindEqAdd U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  rw [Submodule.mem_sup, elimIffArithmeticAction]
  simp only [arithmeticActionIff_6, arithmeticActionIdentity_6, Sum.elim_inl, Sum.elim_inr, arithmeticActionIff_4]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩

theorem elimIdentity_70 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) : bindEqAdd U a k p ⊓ bindEqAdd U a' k' p' =
      bindEqAdd U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  rw [Submodule.mem_inf, elimIffArithmeticAction, arithmeticActionIff_4, arithmeticActionIff_4]
  simp only [arithmeticActionIff_7, arithmeticActionIff_6, arithmeticActionIdentity_6, arithmeticActionIdentity_11, arithmeticActionEqZero, add_zero,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', hz'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, hz'.symm⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, he⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', he.symm⟩

theorem comapEqElim [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T)
    (k : Matrix μ ν R) (p : Matrix κ ν R) (t : Matrix κ ι R) : (bindEqAdd U a k p).comap (arithmeticAction W t) =
      bindEqAdd U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t)))
        (fromCols 0 1) := by
  ext x
  rw [Submodule.mem_comap, arithmeticActionIff_4, elimIffArithmeticAction]
  simp only [arithmeticActionIff_7, arithmeticActionIdentity_6, arithmeticActionIdentity_11, arithmeticActionEqZero, arithmeticActionEqEval, add_zero, zero_add,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr, h₀, Submodule.mem_top, implies_true, true_and]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    exact ⟨y, x, hy, ⟨hk, hp⟩, rfl⟩
  · rintro ⟨y, z, hy, ⟨hk, hp⟩, rfl⟩
    exact ⟨y, hy, hk, hp⟩

structure MatrixAttributeFromColsData (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [fromColsInProof_4 : Fintype ν]
  [fromColsInProof_3 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] MatrixAttributeFromColsData.fromColsInProof_4 MatrixAttributeFromColsData.fromColsInProof_3

variable (U) in
def MatrixAttributeFromColsData.val (w : MatrixAttributeFromColsData R T ι) : Submodule R (ι → W) := bindEqAdd U w.a w.k w.p

theorem rangeInProof_35 {t₀ : T} (h₀ : U t₀ = ⊤) :
    SubmoduleBotMemInfMemBotMemData R W fun ι => Set.range (MatrixAttributeFromColsData.val U : MatrixAttributeFromColsData R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨MatrixAttributeFromColsData.mk (Empty.elim : Empty → T) (0 : Matrix Empty Empty R) 0, matrixEqBot_6 _ _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨MatrixAttributeFromColsData.mk (Sum.elim w.a v.a) (fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)))
      (fromCols w.p 0), (elimIdentity_70 _ _ _ _ _ _).symm⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨MatrixAttributeFromColsData.mk (Sum.elim w.a v.a) (fromBlocks w.k 0 0 v.k) (fromCols w.p v.p),
      (elimIdentity_77 _ _ _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨MatrixAttributeFromColsData.mk w.a w.k (t * w.p), (aevalIdentity_55 _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨MatrixAttributeFromColsData.mk (Sum.elim w.a fun _ : ι => t₀) (fromRows (fromCols w.k 0) (fromCols w.p (-t)))
      (fromCols 0 1), (comapEqElim h₀ _ _ _ _).symm⟩

theorem matrixEqLinearMap_2 (a : ν → T) (t : Matrix κ ν R) : bindEqAdd U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  have hk : LinearMap.ker (arithmeticAction W (0 : Matrix Empty ν R)) = ⊤ := by
    rw [arithmeticActionEqZero_2, LinearMap.ker_zero]
  rw [bindEqAdd, hk, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [arithmeticActionEqSum, Pi.single_apply]

end ArithmeticProofFramework.PreorderOrderTopTheory
