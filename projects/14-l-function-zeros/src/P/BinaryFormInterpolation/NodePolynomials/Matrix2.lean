module

public import P.BinaryFormInterpolation.NodePolynomials.NodeSub
public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity
public import P.BinaryFormInterpolation.NodePolynomials.SubmoduleSystemBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodePrimesTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace DvdNotUnitWellFoundedDvdNotUnitTheory

attribute [-instance] AddCommGroup.toIntModule

variable {T : ClosedSubmoduleSystem}

def supIdentity (ι : Type) [DecidableEq ι] {k : ℕ} (j : Fin k) : Matrix (ι × Fin k) ι ℤ :=
  Matrix.of fun p i => if p = (i, j) then 1 else 0

def matrixInProof_853 (ι : Type) [DecidableEq ι] (k n : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.2 : ℕ) < n then 1 else 0

theorem arithmeticActionIdentity_173 (j : Fin k) (y : ι → T.toSubmoduleSystem.W) (p : ι × Fin k) :
    arithmeticAction T.toSubmoduleSystem.W (supIdentity ι j) y p = if p.2 = j then y p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [arithmeticActionEqSum]
  by_cases h : b = j
  · subst h
    rw [Finset.sum_eq_single a (fun i _ hi => by
        rw [supIdentity, Matrix.of_apply, if_neg (fun e => hi (Prod.mk.inj e).1.symm)]
        exact T.toSubmoduleSystem.mod.zero_smul _) (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [supIdentity, Matrix.of_apply, if_pos rfl, if_pos (rfl : (a, b).2 = b)]
    exact T.toSubmoduleSystem.mod.one_smul _
  · rw [if_neg (show (a, b).2 ≠ j from h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [supIdentity, Matrix.of_apply, if_neg (fun e => h (Prod.mk.inj e).2)]
    exact T.toSubmoduleSystem.mod.zero_smul _

theorem arithmeticActionIdentity_145 (n : ℕ) (x : ι × Fin k → T.toSubmoduleSystem.W)
    (p : ι × Fin k) : arithmeticAction T.toSubmoduleSystem.W (matrixInProof_853 ι k n) x p = if (p.2 : ℕ) < n then x p else 0 := by
  rw [arithmeticActionEqSum, Finset.sum_eq_single p (fun q _ hq => by
      rw [matrixInProof_853, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
      exact T.toSubmoduleSystem.mod.zero_smul _) (fun hp => absurd (Finset.mem_univ p) hp), matrixInProof_853,
    Matrix.diagonal_apply_eq]
  by_cases h : (p.2 : ℕ) < n
  · rw [if_pos h, if_pos h]
    exact T.toSubmoduleSystem.mod.one_smul _
  · rw [if_neg h, if_neg h]
    exact T.toSubmoduleSystem.mod.zero_smul _

theorem algebraMapEqFinrank_4 (x : ι × Fin k → T.toSubmoduleSystem.W) :
    ∑ j, arithmeticAction T.toSubmoduleSystem.W (supIdentity ι j) (x ∘ fun i => (i, j)) = x := by
  funext p
  rw [Finset.sum_apply]
  simp [arithmeticActionIdentity_173]

omit [Fintype ι] in
theorem lowEqSingle (m : Fin k) : low ι m = matrixInProof_853 ι k m := by
  unfold low matrixInProof_853
  congr 1

theorem submoduleSystemIff (J : Fin k → T.Sub ι) (x : ι × Fin k → T.toSubmoduleSystem.W) :
    x ∈ (SubmoduleSystem.Sub.pi J).1 ↔ ∀ j, (x ∘ fun i => (i, j)) ∈ (J j).1 :=
  SubmoduleSystem.Sub.submoduleSystemIff

theorem submoduleSystemEqUniv_2 (J : Fin k → T.Sub ι) :
    SubmoduleSystem.Sub.pi J = Finset.univ.sup fun j => (J j).map (supIdentity ι j) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · show (SubmoduleSystem.Sub.pi J).1 ≤ (Finset.univ.sup fun j => (J j).map (supIdentity ι j)).1
    rw [SubmoduleSystem.Sub.supIdentity_2]
    intro x hx
    rw [← algebraMapEqFinrank_4 x]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => ((J j).map (supIdentity ι j)).1) (Finset.mem_univ j)
        (Submodule.mem_map_of_mem ((submoduleSystemIff J x).1 hx j))
  · show ((J j).map (supIdentity ι j)).1 ≤ (SubmoduleSystem.Sub.pi J).1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine (submoduleSystemIff J _).2 fun j' => ?_
    by_cases h : j' = j
    · subst h
      have e : (arithmeticAction T.toSubmoduleSystem.W (supIdentity ι j') y ∘ fun i => (i, j')) = y := by
        funext i
        simp [arithmeticActionIdentity_173]
      exact (congrArg (· ∈ (J j').1) e).mpr hy
    · have e : (arithmeticAction T.toSubmoduleSystem.W (supIdentity ι j) y ∘ fun i => (i, j')) = 0 := by
        funext i
        simp [arithmeticActionIdentity_173, h]
      exact (congrArg (· ∈ (J j').1) e).mpr (J j').1.zero_mem

theorem valueEqZero_1400 (n : ℕ) (x : ι × Fin k → T.toSubmoduleSystem.W) :
    x ∈ (SubmoduleSystem.Sub.comap (matrixInProof_853 ι k n) (⊥ : T.Sub (ι × Fin k))).1 ↔
      ∀ p : ι × Fin k, (p.2 : ℕ) < n → x p = 0 := by
  show arithmeticAction T.toSubmoduleSystem.W (matrixInProof_853 ι k n) x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toSubmoduleSystem.W)) ↔ _
  rw [Submodule.mem_bot, funext_iff]
  refine forall_congr' fun p => ?_
  rw [arithmeticActionIdentity_145]
  by_cases h : (p.2 : ℕ) < n <;> simp [h]

theorem submoduleSystemIff_10 (m : Fin k) (x : ι × Fin k → T.toSubmoduleSystem.W) :
    x ∈ (SubmoduleSystem.Sub.comap (matrixInProof_358 ι m) (⊥ : T.Sub ι)).1 ↔ ∀ i, x (i, m) = 0 := by
  show arithmeticAction T.toSubmoduleSystem.W (matrixInProof_358 ι m) x ∈ (⊥ : Submodule ℤ (ι → T.toSubmoduleSystem.W)) ↔ _
  rw [Submodule.mem_bot, matrixInProof_358, arithmeticActionIdentity_7, funext_iff]
  exact Iff.rfl

theorem sLeSubmoduleSystem (S : T.Sub (ι × Fin k)) :
    S ≤ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k 0) (⊥ : T.Sub (ι × Fin k)) := by
  show S.1 ≤ (SubmoduleSystem.Sub.comap (matrixInProof_853 ι k 0) (⊥ : T.Sub (ι × Fin k))).1
  intro x _
  rw [valueEqZero_1400]
  intro p hp
  exact absurd hp (Nat.not_lt_zero _)

theorem submoduleSystemEqBot_10 : SubmoduleSystem.Sub.comap (matrixInProof_853 ι k k) (⊥ : T.Sub (ι × Fin k)) = ⊥ := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [valueEqZero_1400]
  show _ ↔ x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toSubmoduleSystem.W))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    funext p
    exact h p p.2.isLt
  · rintro rfl p _
    rfl

theorem submoduleSystemIdentity_56 (m : Fin k) :
    SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) (⊥ : T.Sub (ι × Fin k)) ⊓ SubmoduleSystem.Sub.comap (matrixInProof_358 ι m) (⊥ : T.Sub ι) =
      SubmoduleSystem.Sub.comap (matrixInProof_853 ι k ((m : ℕ) + 1)) (⊥ : T.Sub (ι × Fin k)) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  show x ∈ (SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) (⊥ : T.Sub (ι × Fin k))).1 ⊓
      (SubmoduleSystem.Sub.comap (matrixInProof_358 ι m) (⊥ : T.Sub ι)).1 ↔ _
  rw [Submodule.mem_inf, valueEqZero_1400, submoduleSystemIff_10, valueEqZero_1400]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact h1 p hp
    · have e : p = (p.1, m) := Prod.ext rfl (Fin.ext hp)
      rw [e]
      exact h2 p.1
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), fun i => h (i, m) (Nat.lt_succ_self _)⟩

theorem matrixBound_286 (J : Fin k → T.Sub ι) (m : Fin k) {S : T.Sub (ι × Fin k)}
    (hS : S ≤ SubmoduleSystem.Sub.pi J) : S.map (matrixInProof_358 ι m) ≤ J m := by
  have hS' : S.1 ≤ (SubmoduleSystem.Sub.pi J).1 := hS
  show (S.map (matrixInProof_358 ι m)).1 ≤ (J m).1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have h := (submoduleSystemIff J x).1 (hS' hx) m
  rwa [matrixInProof_358, arithmeticActionIdentity_7]

end DvdNotUnitWellFoundedDvdNotUnitTheory

open DvdNotUnitWellFoundedDvdNotUnitTheory

theorem submoduleSystemMembership_5 (T : ClosedSubmoduleSystem) (J : Fin k → T.Sub ι) (hJImpl : ∀ v, J v ∈ T.C ι) :
    SubmoduleSystem.Sub.pi J ∈ T.C (ι × Fin k) := by
  rw [submoduleSystemEqUniv_2]
  exact Finset.sup_induction (p := fun S => S ∈ T.C (ι × Fin k)) (T.bot_mem' _)
    (fun _ ha _ hb => (T.C _).supClosed ha hb) fun j _ => T.map_mem_C _ _ (hJImpl j)

theorem relBound_67 (T : ClosedSubmoduleSystem) (J : Fin k → T.Sub ι) (hJImpl : ∀ v, J v ∈ T.C ι)
    {B : T.Sub (ι × Fin k)} (hB : B ∈ T.C (ι × Fin k)) (hBLeSubmoduleSystem : B ≤ SubmoduleSystem.Sub.pi J) (W : Fin k → T.Sub ι)
    (hW : ∀ m, W m ≤ (B ⊓ SubmoduleSystem.Sub.comap (low ι m) ⊥).map (matrixInProof_358 ι m)) :
    T.rel (SubmoduleSystem.Sub.pi J) B ≤ ∑ m, T.rel (J m) (W m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, ∀ i (h : i < k), g i = T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) :=
    ⟨fun i => if h : i < k then T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) else 0, fun i h => dif_pos h⟩
  have key : ∀ n, n ≤ k → T.rel (SubmoduleSystem.Sub.pi J) B ≤ (∑ i ∈ Finset.range n, g i) +
      T.rel (SubmoduleSystem.Sub.pi J ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k n) ⊥)
        (B ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k n) ⊥) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add, inf_eq_left.2 (sLeSubmoduleSystem _),
        inf_eq_left.2 (sLeSubmoduleSystem _)]
    | succ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m : Fin k, (m : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
      have ih' := ih (Nat.le_of_lt m.isLt)
      have hgm : g m = T.rel (J m) (W m) := hg m m.isLt
      have hA : SubmoduleSystem.Sub.pi J ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.inf_comap_mem_C _ _ (submoduleSystemMembership_5 T J hJImpl) _ (T.bot_mem' _)
      have hB' : B ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.inf_comap_mem_C _ _ hB _ (T.bot_mem' _)
      have hle : B ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) ⊥ ≤ SubmoduleSystem.Sub.pi J ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) ⊥ :=
        inf_le_inf_right _ hBLeSubmoduleSystem
      have split := relIdentity_8 T hA hB' hle (matrixInProof_358 ι m)
      rw [inf_assoc, inf_assoc, submoduleSystemIdentity_56] at split
      have maximalIdealValuation_2 := hW m
      rw [lowEqSingle] at maximalIdealValuation_2
      have hmapImpl : T.rel ((SubmoduleSystem.Sub.pi J ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) ⊥).map (matrixInProof_358 ι m))
          ((B ⊓ SubmoduleSystem.Sub.comap (matrixInProof_853 ι k m) ⊥).map (matrixInProof_358 ι m)) ≤ T.rel (J m) (W m) :=
        (InfEqRightPadicValIntTheory.relBound_3 T (matrixBound_286 J m inf_le_left)).trans
          (InfEqRightPadicValIntTheory.relBound T maximalIdealValuation_2)
      rw [Finset.sum_range_succ, hgm, add_assoc]
      refine ih'.trans ?_
      rw [split]
      exact add_le_add le_rfl (add_le_add hmapImpl le_rfl)
  have hk := key k le_rfl
  rw [submoduleSystemEqBot_10, inf_bot_eq, inf_bot_eq, T.rel_eq_zero_of_le (le_refl (⊥ : T.Sub (ι × Fin k))),
    add_zero] at hk
  refine hk.trans (le_of_eq ?_)
  rw [Finset.sum_range fun i => g i]
  exact Finset.sum_congr rfl fun m _ => hg m m.isLt

end ArtinLSeries.NodeInterpolation.NodePrimesTheory
