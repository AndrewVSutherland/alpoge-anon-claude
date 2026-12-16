module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def analyticAtIdentity (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem iffIffSub_3 {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ analyticAtIdentity A := Iff.rfl
theorem hALe {A B : M.Sub Unit} (h : A ≤ B) : analyticAtIdentity A ≤ analyticAtIdentity B := fun _ hx => h hx

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def aevalIdentity_6 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def natDegreeBound (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem valueEqZero_552 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem arithmeticActionEqSum_2 {e : ℕ} (f : Fin e → M.W) : arithmeticAction M.W (ev K e) f () = ∑ i, f i := by
  simp [arithmeticActionEqSum, ev]

theorem sumIdentity_305 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem arithmeticActionEqSum_4 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    arithmeticAction M.W (natDegreeBound K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp only [arithmeticActionEqSum, natDegreeBound]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem sumEqAdd_7 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : ∑ x ∈ Finset.range m, (if k + x < k then (k + x).choose j else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [Finset.sum_range_add, h2, add_zero, Finset.sum_congr rfl fun i hi =>
    (by simp [Finset.mem_range.1 hi] : (if i < k then i.choose j else 0) = i.choose j)]
  clear hk h2
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

theorem arithmeticActionEqAdd {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (arithmeticAction M.W (natDegreeBound K e) f) = co (j + 1) f := by
  simp only [co, arithmeticActionEqSum_4, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sumEqAdd_7 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem fEqZero_13 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : arithmeticAction M.W (natDegreeBound K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simpa using h₀
    · by_cases hm : m < e
      · have := congrFun h ⟨m, hm⟩
        rw [arithmeticActionEqSum_4] at this
        simpa only [Nat.add_one_le_iff, Pi.zero_apply] using this
      · exact Finset.sum_eq_zero fun k _ => by simp; omega
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at this
  · simpa using this
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
    split_ifs <;> first | omega | simp
  · simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def mvPowerSeries_2 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  piSubspace (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (piSubspace fun j : Fin e => P (l - j)).comap (aevalIdentity_6 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (mvPowerSeries_2 A A' P e l).map (ev K e)

variable {A A' P}
theorem subIff_18 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (mvPowerSeries_2 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ analyticAtIdentity (A i) ∧ f i ∈ analyticAtIdentity (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ analyticAtIdentity (P (l - j)) := by
  change f ∈ (piSubspace _).1 ∧ arithmeticAction M.W (aevalIdentity_6 K e) f ∈ (piSubspace _).1 ↔ _
  rw [iffEquivIdentity, iffEquivIdentity]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h j⟩
  by_cases hj : j < e
  · exact h ⟨j, hj⟩
  · rw [valueEqZero_552 (not_lt.1 hj)]
    exact zero_mem _

theorem valIffSum {e : ℕ} {l : ℤ} {y : M.W} : y ∈ analyticAtIdentity (Val A A' P e l) ↔ ∃ f ∈ (mvPowerSeries_2 A A' P e l).1, ∑ i, f i = y := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (arithmeticActionEqSum_2 f).symm.trans (congrFun h ())⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, funext fun _ => arithmeticActionEqSum_2 f⟩

theorem valBound (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  have := (subIff_18.1 hf).2 0
  rw [sumIdentity_305, Nat.cast_zero, sub_zero] at this
  rw [iffIffSub_3, arithmeticActionEqSum_2]
  exact this

theorem botIdentity_22 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : mvPowerSeries_2 A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (subIff_18.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem arithmeticActionMemSub {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (mvPowerSeries_2 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    arithmeticAction M.W (natDegreeBound K e) f ∈ (mvPowerSeries_2 A A' P e (l - 1)).1 := by
  have hf' := subIff_18.1 hf
  refine subIff_18.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : arithmeticAction M.W (natDegreeBound K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [arithmeticActionEqSum_4, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | simp).trans h₀
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact hALe (hA hk) (hf'.1 k).1
    · exact zero_mem _
  · rw [arithmeticActionEqSum_4]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact hALe (hA' (by omega)) (hf'.1 k).2
    · exact zero_mem _
  · rw [arithmeticActionEqAdd, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hf'.2 (j + 1)

theorem addLeVal_2 (e : ℕ) (l : ℤ) :
    rank (mvPowerSeries_2 A A' P (e + 1) l) ≤ rank (Val A A' P (e + 1) l) + rank (mvPowerSeries_2 A A' P e (l - 1)) := by
  set S := mvPowerSeries_2 A A' P (e + 1) l
  set Z := S ⊓ SubmoduleSystem.Sub.comap (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (arithmeticActionEqSum_2 f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have hZImpl : Z ⊓ SubmoduleSystem.Sub.comap (natDegreeBound K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (fEqZero_13 (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [rank_eq_rank_map_add_rank_inf_ker (ev K (e + 1)) S, rank_eq_rank_map_add_rank_inf_ker (natDegreeBound K e) Z, hZImpl, FiniteMassSubmoduleSystem.rank_bot, add_zero]
  refine add_le_add le_rfl (powLePowLeftSuccLeSuccLe ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact arithmeticActionMemSub hA hA' hf.1 (h0 f hf)

theorem addLeRange {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    rank (mvPowerSeries_2 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, rank (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [Finset.sum_range_zero, add_zero, botIdentity_22 h, FiniteMassSubmoduleSystem.rank_bot]
  | succ t ih =>
    have key : rank (mvPowerSeries_2 A A' P (e + (t + 1)) l) ≤ rank (Val A A' P (e + (t + 1)) l) + rank (mvPowerSeries_2 A A' P (e + t) (l - 1)) :=
      addLeVal_2 hA hA' (e + t) l
    rw [Finset.sum_range_succ']
    have hs : ∀ s ∈ Finset.range t, rank (Val A A' P (e + (t + 1 - (s + 1))) (l - ((s + 1 : ℕ) : ℤ))) =
        rank (Val A A' P (e + (t - s)) (l - 1 - s)) := fun s _ => by
      rw [show t + 1 - (s + 1) = t - s by omega, show l - ((s + 1 : ℕ) : ℤ) = l - 1 - s by push_cast; ring]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero, Nat.cast_zero, sub_zero]
    linarith [ih (l - 1)]

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
