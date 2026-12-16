import P.SiegelModularVarieties.AnalyticDiscs.SubgroupPtsCondition
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm

set_option autoImplicit false
namespace PureShimuraBounds.B
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
variable {B B' j k R : ℕ} {p q : ℚ}

theorem matrixIffNatAbs : matrixInProof_38 B q ↔ ∃ (a : ℤ) (d : ℕ), a.natAbs ≤ B ∧ 0 < d ∧ d ≤ B ∧ q = a / d := by
  refine ⟨fun h => ⟨_, _, h.1, q.den_pos, h.2, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, d, h1, d0, h2, rfl⟩
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  refine ⟨?_, (Nat.le_of_dvd d0 (Int.natCast_dvd_natCast.1 (Rat.den_dvd a d))).trans h2⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact (Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a (by exact_mod_cast d0.ne')))).trans h1
theorem logHeightBound_2 (h : matrixInProof_38 B q) (l : B ≤ B') : matrixInProof_38 B' q := ⟨h.1.trans l, h.2.trans l⟩
theorem mulHeightLeFinrank {a : ℤ} (h : |a| ≤ B) (l : 0 < B) : matrixInProof_38 B a := ⟨by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, l⟩
theorem arithmeticActionLeC (h : matrixInProof_38 B q) : |q| ≤ B := by
  rw [← q.num_div_den, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans (Nat.cast_le.2 h.1)
theorem matrixInProof_264 (h : matrixInProof_38 B p) (h' : matrixInProof_38 B' q) : matrixInProof_38 (B * B') (p * q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := matrixIffNatAbs.1 h
  obtain ⟨b, e, b1Impl, e0, e1, rfl⟩ := matrixIffNatAbs.1 h'
  exact matrixIffNatAbs.2 ⟨a * b, d * e, (Int.natAbs_mul a b).trans_le (Nat.mul_le_mul a1 b1Impl), by positivity, Nat.mul_le_mul d1 e1, by
    push_cast; rw [div_mul_div_comm]⟩
theorem matrixInProof_817 (h : matrixInProof_38 B p) (h' : matrixInProof_38 B' q) : matrixInProof_38 (B * B' + B * B') (p + q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := matrixIffNatAbs.1 h
  obtain ⟨b, e, b1Impl, e0, e1, rfl⟩ := matrixIffNatAbs.1 h'
  refine matrixIffNatAbs.2 ⟨a * e + d * b, d * e, (Int.natAbs_add_le _ _).trans ?_, by positivity,
    (Nat.mul_le_mul d1 e1).trans (Nat.le_add_right _ _), by push_cast; field_simp⟩
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a1 e1) (Nat.mul_le_mul d1 b1Impl)
theorem elimEqAdd_3 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, matrixInProof_38 B (f i)) : matrixInProof_38 ((B + B) ^ s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', add_mul]
    exact matrixInProof_817 (h a) ih
def subgroupInProof_24 (j R : ℕ) (q : ℚ) : Prop := ∃ B, matrixInProof_38 B q ∧ Le j R B
def ProjectiveVarietiesCondition_4 {a b : Type} (j R : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, subgroupInProof_24 j R (A x y)
namespace subgroupInProof_24
theorem subInProof_2 (h : matrixInProof_38 B q) (l : B ≤ R) : subgroupInProof_24 j R q := ⟨B, h, .subInProof_2 l⟩
theorem mono (h : subgroupInProof_24 j R q) (l : j ≤ k := by omega) : subgroupInProof_24 k R q := h.imp fun _ a => ⟨a.1, a.2.mono l⟩
theorem matrixAckMembership (b : ContainsSpecialLinearImpl R) (h : subgroupInProof_24 j R q) : matrixInProof_38 (SiegelOptimalBounds.iteratedTower j R) q := h.elim fun _ a => logHeightBound_2 a.1 (a.2 b)
theorem polynomialIdentity_2 (b : ContainsSpecialLinearImpl R) (h : subgroupInProof_24 j (E k R) q) (l : j ≤ 99 := by omega) : matrixInProof_38 (E (k + 1) R) q :=
  h.elim fun _ a => logHeightBound_2 a.1 (SiegelOptimalBounds.polynomialIdentity_2 b (a.2.mono l))
theorem mul (h : subgroupInProof_24 j R p) (h' : subgroupInProof_24 j R q) : subgroupInProof_24 (j + 1) R (p * q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, matrixInProof_264 a a', b.mul b'⟩
theorem add (h : subgroupInProof_24 j R p) (h' : subgroupInProof_24 j R q) : subgroupInProof_24 (j + 2) R (p + q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, matrixInProof_817 a a', (b.mul b').add (b.mul b')⟩
theorem existsCharZeroIsAlgClosed (h : subgroupInProof_24 j R q) : subgroupInProof_24 j R (-q) := h.imp fun _ a => ⟨⟨by simpa using a.1.1, a.1.2⟩, a.2⟩
theorem intermediateFieldGt (h : subgroupInProof_24 j R p) (h' : subgroupInProof_24 j R q) : subgroupInProof_24 (j + 2) R (p - q) := sub_eq_add_neg p q ▸ h.add h'.existsCharZeroIsAlgClosed
theorem computableGt_2 (c : Prop) [Decidable c] (h : subgroupInProof_24 j R p) : subgroupInProof_24 j R (if c then p else 0) := by
  split_ifs
  exacts [h, ⟨1, ⟨by simp, by simp⟩, .ackBound⟩]
theorem ackMembership : subgroupInProof_24 j R 1 := ⟨1, ⟨by simp, by simp⟩, .ackBound⟩
theorem mprInProof {ι : Type} [Fintype ι] {f : ι → ℚ} (b : ContainsSpecialLinearImpl R) (c : Le j R (Fintype.card ι)) (h : ∀ i, subgroupInProof_24 j R (f i)) :
    subgroupInProof_24 (j + 3) R (∑ i, f i) := ⟨_, elimEqAdd_3 _ fun i => (h i).matrixAckMembership b, (Le.add (fun _ => le_rfl) fun _ => le_rfl).pow (c.mono (by omega))⟩
end subgroupInProof_24
namespace ProjectiveVarietiesCondition_4
variable {a b c : Type} {A A' : Matrix a b ℚ}
theorem mono (h : ProjectiveVarietiesCondition_4 j R A) (l : j ≤ k := by omega) : ProjectiveVarietiesCondition_4 k R A := fun x y => (h x y).mono l
theorem add (h : ProjectiveVarietiesCondition_4 j R A) (h' : ProjectiveVarietiesCondition_4 j R A') : ProjectiveVarietiesCondition_4 (j + 2) R (A + A') := fun x y => (h x y).add (h' x y)
theorem intermediateFieldGt (h : ProjectiveVarietiesCondition_4 j R A) (h' : ProjectiveVarietiesCondition_4 j R A') : ProjectiveVarietiesCondition_4 (j + 2) R (A - A') := fun x y => (h x y).intermediateFieldGt (h' x y)
theorem smul (h : subgroupInProof_24 j R q) (h' : ProjectiveVarietiesCondition_4 j R A) : ProjectiveVarietiesCondition_4 (j + 1) R (q • A) := fun x y => h.mul (h' x y)
theorem ackMembership [DecidableEq a] : ProjectiveVarietiesCondition_4 j R (1 : Matrix a a ℚ) := fun _ _ => subgroupInProof_24.computableGt_2 _ subgroupInProof_24.ackMembership
theorem mul [Fintype b] {C : Matrix b c ℚ} (g : ContainsSpecialLinearImpl R) (l : Fintype.card b ≤ R) (h : ProjectiveVarietiesCondition_4 j R A) (h' : ProjectiveVarietiesCondition_4 j R C) :
    ProjectiveVarietiesCondition_4 (j + 4) R (A * C) := fun x y => subgroupInProof_24.mprInProof g (.subInProof_2 l) fun i => (h x i).mul (h' i y)
theorem mprInProof {ι : Type} [Fintype ι] {f : ι → Matrix a b ℚ} (g : ContainsSpecialLinearImpl R) (l : Fintype.card ι ≤ R) (h : ∀ i, ProjectiveVarietiesCondition_4 j R (f i)) :
    ProjectiveVarietiesCondition_4 (j + 3) R (∑ i, f i) := fun x y => by rw [Matrix.sum_apply]; exact subgroupInProof_24.mprInProof g (.subInProof_2 l) fun i => h i x y
end ProjectiveVarietiesCondition_4

end PureShimuraBounds.B
