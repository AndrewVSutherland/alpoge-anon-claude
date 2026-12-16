module
public import P.Framework.DyadicCycleBound.SparseCompaction.Shift
import P.Framework.DyadicCycleBound.SparseCompaction.ScalarColumnImage
import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CompColTheory

lemma cardBound_161 (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (card P / card D + 1))))
      (fun p => (e p).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  have h2 := Nat.mul_div_le (card P) (card D)
  have h3 := Nat.mul_le_mul_left (card D) h1
  rw [mul_add, mul_one] at h3
  show card D * #{p | (e p).1 = d} ≤ card P + card D
  omega

def finrankBound_3 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma monotoneFinrankBound (a : ℕ) : Monotone (finrankBound_3 a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [finrankBound_3]
  | succ l =>
    simp only [finrankBound_3]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) 1

lemma addLePow_5 {a n l : ℕ} (h : finrankBound_3 a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [finrankBound_3] at h
    have : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
    omega

lemma genEqAlgebraMap (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), finrankBound_3 a m ≤ n ∧ n < finrankBound_3 a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h => absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < finrankBound_3 a (l + 1) := ⟨j, by simp only [finrankBound_3]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [finrankBound_3]; omega)
  have hlo : finrankBound_3 a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [finrankBound_3]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have := (monotoneFinrankBound a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma submoduleGt_62 {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → submoduleInProof_3} (r : J → ι) (h : submoduleInProof_14 s Φ) (h' : submoduleInProof_14 s' Ψ)
    (hJImpl : card J < 2 ^ w) (hn : n < 2 ^ w) :
    submoduleInProof_14 (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j => x (r j)) < 2 ^ w := fun x =>
    lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_univ])
  have hLinearIndependent_2 : ∀ q : ι ⊕ Option (Fin w), CompCondition fun x : ι ⊕ Option (Fin w) → F => x q :=
    fun q => ⟨q, id, fun _ => rfl⟩
  have hconst : ∀ c : F, CompCondition fun _ : ι ⊕ Option (Fin w) → F => c :=
    fun c => ⟨.inr none, fun _ => c, fun _ => rfl⟩
  have h1 := submoduleGt_15 (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j => x (.inl (r j)))
    (o := fun x i => x (.inr (some i)))
    (fun _ => hLinearIndependent_2 _) (fun _ => hLinearIndependent_2 _)
  have h2 := submoduleSubmoduleGt_5.submoduleGt_7 w (a := fun (x : ι ⊕ Option (Fin w) → F) i => x (.inr (some i)))
    (b := fun _ => valuationLeOne w n) (ci := fun _ => 0)
    (co := fun x => x (.inr none)) (fun _ => hLinearIndependent_2 _) (fun _ => hconst _) (hconst 0) (hLinearIndependent_2 _)
  have h3 := submoduleIdentity_8 (b := fun x : ι ⊕ Option (Fin w) → F => x (.inr none)) (hLinearIndependent_2 _) (submoduleGt_5 h Sum.inl)
    (submoduleGt_5 h' Sum.inl)
  refine submoduleInProof_14.mono (submoduleCard (B := Option (Fin w)) (submoduleInProof_14.mul (submoduleGt_3 h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x => ?_
  have h01Impl : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (fun o => o.elim (adjoinEqTop (wt (fun j => x (r j)) < n)) (valuationLeOne w (wt fun j => x (r j))))]
  · by_cases hc : wt (fun j => x (r j)) < n <;> simp [adjoinEqTop, hc, kIdentity (hW x), kIdentity hn, h01Impl]
  · intro y _ hy
    simp only [adjoinEqTop]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, kIdentity hn, e1, h01Impl, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j => x (r j)) < n
      · simp only [adjoinEqTop, hc, ite_true]; exact e2.2 hc
      · simp only [adjoinEqTop, hc, ite_false]
        exact (aIdentity_3 (y none)).resolve_right fun e => hc (e2.1 e)
    | some i => exact congrFun (aIdentity_2 e1) i
  · simp

theorem cardBound : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      ValuationConditionInjOnCondition (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := isIntegralToSubring
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k hJImpl hk hD => ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have hpowImpl : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), mul_comm]
  have halImpl : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l => by
    rw [← hpowImpl l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl := fun l : Fin (j + 1) => hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rw [hpowImpl]; exact hJImpl)
    (le_trans (halImpl l) hk)
  choose idealMvPowerSeries_7 hIicIdentity hcardInProof_12 hcard hinj hpc using hl
  choose cl hclImpl using fun l => cardBound_161 (idealMvPowerSeries_7 l) D
  choose sc hscImpl using fun n => genEqAlgebraMap a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S =>
    le_trans (card_filter_le _ _) (by rw [card_univ]; exact hJImpl)
  have hFinrankBoundIdentity_2 : ∀ S : J → F, finrankBound_3 a (sc (wt S)) ≤ wt S ∧ wt S < finrankBound_3 a ((sc (wt S) : ℕ) + 1) :=
    fun S => (hscImpl _ (hwt S) _).2 rfl
  have hlowImpl : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S => by
    have := (hFinrankBoundIdentity_2 S).2; simp only [finrankBound_3] at this; omega
  refine ⟨Σ l : Fin (j + 1), idealMvPowerSeries_7 l, inferInstance, fun S i => ⟨sc (wt S), hcardInProof_12 (sc (wt S)) S i⟩,
    fun q => cl q.1 q.2, ?card, ?hGt_57, ?inlStrictBound_2⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc ∑ l, card (idealMvPowerSeries_7 l) ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := by
          gcongr with l
          calc card (idealMvPowerSeries_7 l) ≤ _ := hcard l
            _ ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := by gcongr; omega
            _ = _ := by ring
      _ = c * (j + 1) * a * ∑ l : Fin (j + 1), 2 ^ (l : ℕ) := by rw [Finset.mul_sum]
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by gcongr; omega
      _ = 2 * c * ((j + 1) * (2 ^ j * a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 ^ j * a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case inlStrictBound_2 =>
    intro S d
    show card D * #{i | S i = 1 ∧ cl (sc (wt S)) (hcardInProof_12 (sc (wt S)) S i) = d} ≤ _
    have h1 : #{i | S i = 1 ∧ cl (sc (wt S)) (hcardInProof_12 (sc (wt S)) S i) = d} ≤ #{p | cl (sc (wt S)) p = d} := by
      refine Finset.card_le_card_of_injOn (fun i => hcardInProof_12 (sc (wt S)) S i) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        exact hi.2
      · intro i hi i' hi' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
        exact hinj _ S (hlowImpl S) hi.1 hi'.1 e
    have h3 := addLePow_5 (hFinrankBoundIdentity_2 S).1
    calc card D * #{i | S i = 1 ∧ cl (sc (wt S)) (hcardInProof_12 (sc (wt S)) S i) = d}
        ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ h1
      _ ≤ card (idealMvPowerSeries_7 (sc (wt S))) + card D := hclImpl _ d
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := add_le_add (hcard _) hD
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (c + 1) * ((j + 1) * (2 * wt S + a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 * wt S + a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case hGt_57 =>
    refine ⟨fun S _ i hi i' hi' e => hinj _ S (hlowImpl S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have e3Impl : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := by
        rw [hM, show (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) =
          (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hLinearIndependent_2 : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealMvPowerSeries_7 l)) × Kv,
        CompCondition fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealMvPowerSeries_7 l)) × Kv → F => x q := fun q => ⟨q, id, fun _ => rfl⟩
    have hZImpl : ∀ l : Fin (j + 1), submoduleInProof_14 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealMvPowerSeries_7 l)) × Kv → F =>
        adjoinEqTop (∀ (p : idealMvPowerSeries_7 l) (kkImpl : Kv), x (.inr (.inr ⟨l, p⟩, kkImpl)) = 0) := fun l => by
      refine submoduleInProof_27 (submoduleGt fun p => submoduleGt fun kkImpl => submoduleGt_2 (hLinearIndependent_2 (.inr (.inr ⟨l, p⟩, kkImpl)))
        (hLinearIndependent_2 (.inr (.inr ⟨l, p⟩, kkImpl))) (hLinearIndependent_2 (.inr (.inr ⟨l, p⟩, kkImpl))) (fun b _ _ => b = 0)) ?_
      calc card (idealMvPowerSeries_7 l) * (card Kv * 1) ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by
            refine Nat.mul_le_mul ((hcard l).trans ?_) (by omega)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (halImpl l)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), submoduleInProof_14 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), idealMvPowerSeries_7 l)) × Kv → F =>
        adjoinEqTop (wt (fun i => x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : idealMvPowerSeries_7 l) (kkImpl : Kv),
          x (.inr (.inr ⟨l, p⟩, kkImpl)) = ∑ i, adjoinEqTop (x (.inl i) = 1 ∧ hcardInProof_12 l (fun i => x (.inl i)) i = p) *
            x (.inr (.inl i, kkImpl))) := fun l => by
      refine submoduleInProof_27 (submoduleGt_5 (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [hpowImpl l]
      calc c * (j - (l : ℕ) + 1) * (2 ^ j * a) * (card Kv + k + (j - (l : ℕ)) + 1)
          ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by gcongr <;> omega
        _ = c * M := by rw [hM]; ring
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have hw2Impl : ∀ l : Fin (j + 1), finrankBound_3 a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l => by
      have := halImpl l; simp only [finrankBound_3]; omega
    have hw0 : ∀ l : Fin (j + 1), finrankBound_3 a l < 2 ^ (k + 2) := fun l =>
      lt_of_le_of_lt (monotoneFinrankBound a (Nat.le_succ _)) (hw2Impl l)
    have hT := fun l : Fin (j + 1) => submoduleInProof_27 (submoduleGt_62 (w := k + 2) (n := finrankBound_3 a ((l : ℕ) + 1)) Sum.inl
      (submoduleGt_62 (w := k + 2) (n := finrankBound_3 a l) Sum.inl (hZImpl l) (hF l) hw1 (hw0 l)) (hZImpl l) hw1 (hw2Impl l))
      (s' := (210 * c + 88000) * M) (by
        have e : (210 * c + 88000) * M = 210 * (c * M) + 88000 * M := by ring
        rw [e]; omega)
    refine submoduleInProof_14.mono (submoduleGtProd hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x => ?_
    have hS := hFinrankBoundIdentity_2 (fun i => x (.inl i))
    refine (Finset.prod_congr rfl (g := fun l : Fin (j + 1) => (adjoinEqTop (∀ (p : idealMvPowerSeries_7 l) (kkImpl : Kv),
        x (.inr (.inr ⟨l, p⟩, kkImpl)) = existsMatrixFull (fun i => x (.inl i))
          (fun i => (⟨sc (wt fun i => x (.inl i)), hcardInProof_12 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), idealMvPowerSeries_7 l)) (fun i => x (.inr (.inl i, kkImpl))) ⟨l, p⟩) : submoduleInProof_3)) fun l _ => ?_).trans ?_
    · by_cases hl : sc (wt fun i => x (.inl i)) = l
      · subst hl
        rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
        congr 1
        apply propext
        simp only [hlowImpl (fun i => x (.inl i)), true_and, existsMatrixFull, Sigma.mk.inj_iff, heq_eq_eq]
      · have hz : ∀ (p : idealMvPowerSeries_7 l) (kkImpl : Kv), existsMatrixFull (fun i => x (.inl i))
            (fun i => (⟨sc (wt fun i => x (.inl i)), hcardInProof_12 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
              Σ l : Fin (j + 1), idealMvPowerSeries_7 l)) (fun i => x (.inr (.inl i, kkImpl))) ⟨l, p⟩ = 0 :=
          fun p kkImpl => valueEqZero_236 fun i _ e => hl (congrArg Sigma.fst e)
        simp only [hz]
        by_cases h1 : wt (fun i => x (.inl i)) < finrankBound_3 a ((l : ℕ) + 1)
        · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h => hl ((hscImpl _ (hwt _) l).1 ⟨h, h1⟩))]
        · rw [ite_eq_right h1]
    · rw [← submoduleEqProd]
      congr 1
      apply propext
      simp only [true_and, Sigma.forall]

end CompColTheory
end
end ArithmeticProofFramework.DyadicCycleBound
