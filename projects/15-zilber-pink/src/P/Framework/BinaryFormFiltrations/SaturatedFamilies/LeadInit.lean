module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def matrixInProof_112 (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem arithmeticActionEqSum_3 {n : ℕ} (x : Fin n → M.W) : arithmeticAction M.W (matrixInProof_112 K n) x () = ∑ i, x i := by
  simp [arithmeticActionEqSum, matrixInProof_112]

variable (c : TopIntSmulSubData M) (n : ℕ) (N : ℤ)

def wittVector_3 : M.Sub (Fin n) := subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1)) ⊓ wittVector_3 c n N).map (matrixInProof_112 K n)

def supportMonomial_16 (x : Fin n → M.W) : M.W := ∑ i : Fin n, degreeOfEqMinpoly c (N - i) (x i)

variable {c n N}

theorem subIdentity_63 (x : Fin n → M.W) (i : Fin n) : degreeOfEqMinpoly c (N - i) (supportMonomial_16 c n N x) =
    degreeOfEqMinpoly c (N - i) (x i) := by
  rw [supportMonomial_16, map_sum, Finset.sum_eq_single i
    (fun j _ hj => valueEqZero_144 c (fun h => hj (Fin.ext (by omega))) _) (by simp), linearMapCongrFunEq_2]

theorem leadBound {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  SubmoduleSystem.Sub.monoIdentity _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem addIff_55 {x : Fin n → M.W} :
    x ∈ (subInProof (mulEqDiagonal c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (mulEqDiagonal c.z (N - i + 1)).analyticAtIdentity := by
  rw [primeLePow]; simp only [add_sub_right_comm]

private theorem subEqZero_21 {x : Fin n → M.W} (hx : x ∈ (subInProof (mulEqDiagonal c.z) n (N + 1)).1) (i : Fin n) :
    degreeOfEqMinpoly c (N - i) (x i) = 0 :=
  iffSubIccIff.1 (addIff_55.1 hx i) _ (lt_add_one _)

private theorem subIdentity_145 {d : Fin n → M.W} (hd : d ∈ (wittVector_3 c n N).1) (i : Fin n) :
    degreeOfEqMinpoly c (N - i) (d i) = d i := by
  have h : d i ∈ (mulEqDiagonal c.z (N - i) ⊓ mulEqDiagonal c.z' (-(N - i))).analyticAtIdentity := primeLePow.1 hd i
  exact wIdentity_6 (SubmoduleSystem.Sub.iffIffAddIff.1 h).1 (SubmoduleSystem.Sub.iffIffAddIff.1 h).2

private theorem subMemWittVector (x : Fin n → M.W) : (fun i : Fin n => degreeOfEqMinpoly c (N - i) (x i)) ∈ (wittVector_3 c n N).1 := by
  unfold wittVector_3
  exact primeLePow.2 fun i => SubmoduleSystem.Sub.iffIffAddIff.2 ⟨stepMembershipMem c _ _, stepIdentityCastNegMem c _ _⟩

private theorem sumIdentity_807 {d : Fin n → M.W} (hd : d ∈ (wittVector_3 c n N).1) :
    supportMonomial_16 c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => subIdentity_145 hd i

private theorem subMemAdd_3 {x : Fin n → M.W} (hx : x ∈ (subInProof (mulEqDiagonal c.z) n N).1) :
    x - (fun i : Fin n => degreeOfEqMinpoly c (N - i) (x i)) ∈ (subInProof (mulEqDiagonal c.z) n (N + 1)).1 :=
  addIff_55.2 fun i => subMemAdd (primeLePow.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ subInProof (mulEqDiagonal c.z) n N)
include hS

theorem leadIff {w : M.W} : w ∈ (lead c n N S).analyticAtIdentity ↔ ∃ x ∈ S.1, supportMonomial_16 c n N x = w := by
  rw [lead, SubmoduleSystem.Sub.arithmeticActionIff_3]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := SubmoduleSystem.Sub.iffIff.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := SubmoduleSystem.Sub.addIff_3.1 hy
    refine ⟨s, hs, ?_⟩
    rw [arithmeticActionEqSum_3, ← sumIdentity_807 hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, subEqZero_21 hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => degreeOfEqMinpoly c (N - i) (x i), SubmoduleSystem.Sub.iffIff.2 ⟨SubmoduleSystem.Sub.addIff_3.2
      ⟨x, hx, _, neg_mem (subMemAdd_3 (hS hx)), by abel⟩, subMemWittVector x⟩, ?_⟩
    rw [arithmeticActionEqSum_3]
    rfl

theorem leadEqSub : FiniteMassSubmoduleSystem.rank (lead c n N S) =
    FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ subInProof (mulEqDiagonal c.z) n (N + 1)) := by
  have hkerImpl : (S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1)) ⊓ wittVector_3 c n N ⊓ SubmoduleSystem.Sub.comap (matrixInProof_112 K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (SubmoduleSystem.Sub.xMembership_4.2 fun y hy => SubmoduleSystem.Sub.subIff_3.2 ?_)
    obtain ⟨hT, h0⟩ := SubmoduleSystem.Sub.iffIff.1 hy
    have hd := (SubmoduleSystem.Sub.iffIff.1 hT).2
    have hs : ∑ j, y j = 0 := (arithmeticActionEqSum_3 (K := K) y).symm.trans (congrFun (SubmoduleSystem.Sub.subIff_3.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← subIdentity_145 hd i, ← subIdentity_63, sumIdentity_807 hd, hs, map_zero]
  have hinf : (S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1)) ⊓ wittVector_3 c n N ⊓ subInProof (mulEqDiagonal c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (SubmoduleSystem.Sub.xMembership_4.2 fun y hy => SubmoduleSystem.Sub.subIff_3.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := SubmoduleSystem.Sub.iffIff.1 hy
    rw [← subIdentity_145 (SubmoduleSystem.Sub.iffIff.1 hT).2 i]
    exact subEqZero_21 hy i
  have hsup : (S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1)) ⊓ wittVector_3 c n N ⊔ subInProof (mulEqDiagonal c.z) n (N + 1) =
      S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine SubmoduleSystem.Sub.xMembership_4.2 fun x hx => SubmoduleSystem.Sub.addIff_3.2 ⟨fun i => degreeOfEqMinpoly c (N - i) (x i),
      SubmoduleSystem.Sub.iffIff.2 ⟨SubmoduleSystem.Sub.addIff_3.2 ⟨x, hx, _, neg_mem (subMemAdd_3 (hS hx)), by abel⟩,
        subMemWittVector x⟩, _, subMemAdd_3 (hS hx), by abel⟩
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (matrixInProof_112 K n) ((S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1)) ⊓ wittVector_3 c n N)
  have h2 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((S ⊔ subInProof (mulEqDiagonal c.z) n (N + 1)) ⊓ wittVector_3 c n N) (subInProof (mulEqDiagonal c.z) n (N + 1))
  have h3 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S (subInProof (mulEqDiagonal c.z) n (N + 1))
  rw [hkerImpl, FiniteMassSubmoduleSystem.rank_bot] at h1
  rw [hsup, hinf, FiniteMassSubmoduleSystem.rank_bot] at h2
  rw [lead]
  linarith
omit hS

private theorem leadIdentity_11 {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ subInProof (mulEqDiagonal c.z) n N) (hA' : A' ≤ subInProof (mulEqDiagonal c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, supportMonomial_16 c n N x = w) ↔ ∃ x ∈ A'.1, supportMonomial_16 c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (SubmoduleSystem.Sub.uLeV fun w hw => (leadIff hA').2 ((h w).1 ((leadIff hA).1 hw)))
    (SubmoduleSystem.Sub.uLeV fun w hw => (leadIff hA).2 ((h w).2 ((leadIff hA').1 hw)))

private theorem consInProof_21 (x : Fin n → M.W) :
    supportMonomial_16 c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = supportMonomial_16 c n N x := by
  rw [supportMonomial_16, supportMonomial_16, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

private theorem arithmeticActionEqAdd_2 (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    supportMonomial_16 c n N (arithmeticAction M.W (trunc K n (n + 1)) y) = supportMonomial_16 c (n + 1) N y := by
  rw [arithmeticActionEqCastLE (Nat.le_succ n), supportMonomial_16, supportMonomial_16, Fin.sum_univ_castSucc, Fin.val_last,
      valueEqZero_175 h, add_zero]
  rfl

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M)

def detLogIff (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (2 * c.R + 1) c.R)

private theorem addIdentity_1240 :
    freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N ⊓ subInProof (mulEqDiagonal c.z) n (N + 1) = freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n (N + 1) := by
  rw [freeAlgebraLePow, freeAlgebraLePow, inf_assoc, inf_eq_right.2 (addBound_64 (antitoneInProof_2 c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

theorem addIdentityBotIdentityEq (c : TopIntSmulSubData M) : FiniteMassSubmoduleSystem.rank (detLogIff 𝔟 g c) = 𝔟.rank := by
  rw [detLogIff, leadEqSub (infLeRightLe 𝔟 (mulEqDiagonal c.z)), addIdentity_1240]
  exact addIdentity_153 𝔟 (mulEqDiagonal c.z) hg (botIdentity_6 c.int (by omega)) (topIdentity_8 c.int (by omega))

private theorem leadIdentity_7 (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (n + 1) (N + 1)) =
        lead c n N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) := by
  refine leadIdentity_11 (infLeRightLe 𝔟 _) (infLeRightLe 𝔟 _) fun w => ?_
  rw [addEqPow_7 𝔟 (mulEqDiagonal c.z) hg (botIdentity_6 c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [arithmeticActionCons, consInProof_21]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [arithmeticActionCons, consInProof_21]⟩

private theorem leadIdentity_8 (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (n + 1) N) = lead c n N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) := by
  refine leadIdentity_11 (infLeRightLe 𝔟 _) (infLeRightLe 𝔟 _) fun w => ?_
  rw [← truncIdentity_10 𝔟 (mulEqDiagonal c.z) hg (topIdentity_8 c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, arithmeticActionEqAdd_2 h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (arithmeticActionEqAdd_2 h y).symm⟩

theorem leadIdentity_2 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) =
    detLogIff 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [leadIdentity_7 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [leadIdentity_8 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
