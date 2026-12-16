module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5

@[expose] public section

namespace Corollaries.RationalDistanceSets

open Polynomial

section Counting

variable {α β : Type*}

private theorem encardLeMul (f : α → β) {s : Set α} {A : Set β} {a b : ℕ}
    (hs : ∀ z ∈ s, f z ∈ A) (hA : A.encard ≤ a) (hb : ∀ c ∈ A, {z ∈ s | f z = c}.encard ≤ b) :
    s.encard ≤ (a * b : ℕ) := by
  have hfin : A.Finite := Set.finite_of_encard_le_coe hA
  have hcard : (hfin.toFinset.card : ℕ∞) ≤ a := hfin.encard_eq_coe_toFinset_card ▸ hA
  calc s.encard ≤ (⋃ c ∈ hfin.toFinset, {z ∈ s | f z = c}).encard := by
        exact Set.encard_le_encard fun z hz =>
          Set.mem_iUnion₂.mpr ⟨f z, hfin.mem_toFinset.mpr (hs z hz), hz, rfl⟩
    _ ≤ ∑ c ∈ hfin.toFinset, {z ∈ s | f z = c}.encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ _c ∈ hfin.toFinset, (b : ℕ∞) :=
        Finset.sum_le_sum fun c hc => hb c (by simpa using hc)
    _ ≤ (a * b : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
        gcongr

end Counting

variable {F : Type} [Field F]

private def evalEvalInProof_8 (G : F[X][X]) : Set (F × F) :=
  {z | G.evalEval z.1 z.2 = 0 ∧ ¬ EvalRingHomNatDegreeCondition G z.1}

private def evalEvalInProof_13 (G : F[X][X]) (p : F × F) : Set (F × F) :=
  {z | G.evalEval z.1 z.2 = 0 ∧ (G.evalEval z.1 p.2 = 0 ∨ G.evalEval p.1 z.2 = 0)}

variable {G : F[X][X]} {n : ℕ}

private theorem encardLeN_2 (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (s : Set (F × F)) (hs : ∀ z ∈ s, G.evalEval z.1 z.2 = 0) (c : F) :
    {z ∈ s | z.1 = c}.encard ≤ n := by
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun y => (c, y)) _).trans (hx c))
  rintro ⟨x, y⟩ ⟨hz, rfl⟩
  exact ⟨y, hs _ hz, rfl⟩

private theorem encardLeN_4 (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (s : Set (F × F)) (hs : ∀ z ∈ s, G.evalEval z.1 z.2 = 0) (c : F) :
    {z ∈ s | z.2 = c}.encard ≤ n := by
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun x => (x, c)) _).trans (hy c))
  rintro ⟨x, y⟩ ⟨hz, rfl⟩
  exact ⟨x, hs _ hz, rfl⟩

private theorem evalEvalLePow
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hUnivGtGood : {x : F | ¬ EvalRingHomNatDegreeCondition G x}.encard ≤ (3 * n ^ 2 : ℕ)) :
    (evalEvalInProof_8 G).encard ≤ (3 * n ^ 3 : ℕ) := by
  have := encardLeMul Prod.fst (fun z hz => hz.2) hUnivGtGood fun c _ =>
    encardLeN_2 hx (evalEvalInProof_8 G) (fun z hz => hz.1) c
  rwa [show 3 * n ^ 2 * n = 3 * n ^ 3 by ring] at this

private theorem evalEvalLePow_3
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n) (p : F × F) :
    (evalEvalInProof_13 G p).encard ≤ (2 * n ^ 2 : ℕ) := by
  let s₁ : Set (F × F) := {z | G.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 p.2 = 0}
  let s₂ : Set (F × F) := {z | G.evalEval z.1 z.2 = 0 ∧ G.evalEval p.1 z.2 = 0}
  have h₁ : s₁.encard ≤ (n * n : ℕ) :=
    encardLeMul Prod.fst (A := {x | G.evalEval x p.2 = 0}) (fun z hz => hz.2)
      (hy p.2) fun c _ => encardLeN_2 hx s₁ (fun z hz => hz.1) c
  have h₂ : s₂.encard ≤ (n * n : ℕ) :=
    encardLeMul Prod.snd (A := {y | G.evalEval p.1 y = 0}) (fun z hz => hz.2)
      (hx p.1) fun c _ => encardLeN_4 hy s₂ (fun z hz => hz.1) c
  calc (evalEvalInProof_13 G p).encard = (s₁ ∪ s₂).encard := by
        congr 1
        ext z
        simp only [evalEvalInProof_13, s₁, s₂, Set.mem_union, Set.mem_ofPred_eq, and_or_left]
    _ ≤ s₁.encard + s₂.encard := Set.encard_union_le _ _
    _ ≤ (n * n : ℕ) + (n * n : ℕ) := add_le_add h₁ h₂
    _ = (2 * n ^ 2 : ℕ) := by push_cast; ring

private theorem evalEvalLePow_2
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (hUnivGtGood : {x : F | ¬ EvalRingHomNatDegreeCondition G x}.encard ≤ (3 * n ^ 2 : ℕ)) {j : ℕ} (p : Fin j → F × F) :
    (evalEvalInProof_8 G ∪ ⋃ i, evalEvalInProof_13 G (p i)).encard ≤ (3 * n ^ 3 + j * (2 * n ^ 2) : ℕ) := by
  calc _ ≤ (evalEvalInProof_8 G).encard + (⋃ i, evalEvalInProof_13 G (p i)).encard :=
        Set.encard_union_le _ _
    _ ≤ (3 * n ^ 3 : ℕ) + ∑ _i : Fin j, ((2 * n ^ 2 : ℕ) : ℕ∞) :=
        add_le_add (evalEvalLePow hx hUnivGtGood) <| (Set.encard_iUnion_le_of_fintype _).trans
          (Finset.sum_le_sum fun i _ => evalEvalLePow_3 hx hy (p i))
    _ = (3 * n ^ 3 + j * (2 * n ^ 2) : ℕ) := by simp

private theorem snocInProof_4 {j : ℕ} {p : Fin j → F × F} (hp : EvalEvalCondition_2 G p) {z : F × F}
    (hz : G.evalEval z.1 z.2 = 0) (hLogLeR_2 : z ∉ evalEvalInProof_8 G ∪ ⋃ i, evalEvalInProof_13 G (p i)) :
    EvalEvalCondition_2 G (Fin.snoc (α := fun _ => F × F) p z) := by
  simp only [Set.mem_union, Set.mem_iUnion, evalEvalInProof_8, evalEvalInProof_13, Set.mem_ofPred_eq,
    not_or, not_exists, hz, true_and, not_not] at hLogLeR_2
  obtain ⟨hAevalGtElim_2, zetaInProof_5⟩ := hLogLeR_2
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using ⟨hz, hAevalGtElim_2⟩
    | cast i => simpa using hp.1 i
  · induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hik
      | cast k => simpa using (zetaInProof_5 k).1
    | cast i =>
      induction k using Fin.lastCases with
      | last => simpa using (zetaInProof_5 i).2
      | cast k => simpa using hp.2 i k fun h => hik (by rw [h])

private theorem succEvalEvalMem {T : Set (F × F)} {m : ℕ}
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (hUnivGtGood : {x : F | ¬ EvalRingHomNatDegreeCondition G x}.encard ≤ (3 * n ^ 2 : ℕ))
    (hT : ∀ p ∈ T, G.evalEval p.1 p.2 = 0)
    (hcard : ((3 * n ^ 3 + m * (2 * n ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∀ j ≤ m, ∃ p : Fin j → F × F, (∀ i, p i ∈ T) ∧ EvalEvalCondition_2 G p := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    intro hj
    obtain ⟨p, hpT, hp⟩ := ih (by omega)
    have hlt : (evalEvalInProof_8 G ∪ ⋃ i, evalEvalInProof_13 G (p i)).encard < T.encard := by
      refine (evalEvalLePow_2 hx hy hUnivGtGood p).trans_lt (lt_of_le_of_lt ?_ hcard)
      gcongr
      omega
    obtain ⟨z, hzT, hLogLeR_2⟩ := Set.not_subset.mp fun h => (Set.encard_le_encard h).not_gt hlt
    refine ⟨Fin.snoc (α := fun _ => F × F) p z, fun i => ?_, snocInProof_4 hp (hT z hzT) hLogLeR_2⟩
    induction i using Fin.lastCases with
    | last => simpa using hzT
    | cast i => simpa using hpT i

theorem liftCondition_98 : LiftCondition_153 := by
  intro distCone n d U hU F _ _ G T hd hG h2 hn hT hsq
  obtain ⟨hx, hy, hUnivGtGood⟩ := distCone F G n hG h2 hn
  by_cases hcard : T.encard ≤ (3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) : ℕ)
  · exact hcard.trans (by unfold corollariesInProof_107; exact_mod_cast Nat.le_add_right _ U)
  obtain ⟨p, hpT, hp⟩ := succEvalEvalMem hx hy hUnivGtGood hT (not_le.mp hcard) _ le_rfl
  set R := evalEvalInProof_8 G ∪ ⋃ i, evalEvalInProof_13 G (p i)
  have hS : T \ R ⊆ {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
      ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2} := by
    rintro z ⟨hzT, hLogLeR_2⟩
    have hz := hT z hzT
    simp only [R, Set.mem_union, Set.mem_iUnion, evalEvalInProof_8, evalEvalInProof_13, Set.mem_ofPred_eq,
      not_or, not_exists, hz, true_and, not_not] at hLogLeR_2
    obtain ⟨hAevalGtElim_2, zetaInProof_5⟩ := hLogLeR_2
    refine ⟨hz, ?_, ?_⟩
    · have := hAevalGtElim_2.2.aeval_derivative_ne_zero (x := z.2)
        (by rwa [coe_aeval_eq_eval, map_evalRingHom_eval])
      rwa [coe_aeval_eq_eval, derivative_map, map_evalRingHom_eval] at this
    · obtain ⟨q, hq⟩ := Finset.isSquare_prod (s := Finset.univ) _ fun i _ => hsq z hzT (p i) (hpT i)
      have hNeInProof : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (sub_ne_zero.mpr ?_)
          (sub_ne_zero.mpr ?_)
        · rintro h
          exact (zetaInProof_5 i).2 (h ▸ hz)
        · rintro h
          exact (zetaInProof_5 i).1 (h ▸ hz)
      refine ⟨q, fun h0 => hNeInProof (by rw [hq, h0, mul_zero]), by rw [hq, sq]⟩
  calc T.encard ≤ (R ∪ T \ R).encard := Set.encard_le_encard (by simp)
    _ ≤ R.encard + (T \ R).encard := Set.encard_union_le _ _
    _ ≤ (3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) : ℕ) + U :=
        add_le_add (evalEvalLePow_2 hx hy hUnivGtGood p)
          ((Set.encard_le_encard hS).trans (hU F G p hd hG h2 hn hp))
    _ = corollariesInProof_107 n U := by unfold corollariesInProof_107; push_cast; ring

end Corollaries.RationalDistanceSets
