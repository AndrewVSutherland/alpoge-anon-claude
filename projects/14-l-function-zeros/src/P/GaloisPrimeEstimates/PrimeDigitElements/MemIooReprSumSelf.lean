module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
namespace CardIooValMkTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem expIdentityIdentity (v v' : O) : expIdentity_2 b m (v + v') = expIdentity_2 b m v + expIdentity_2 b m v' := by
  funext j
  simp [expIdentity_2]

theorem expIdentityEqZero_2 (w : O) : expIdentity_2 b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [expIdentity_2, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem zModIdentity_2 [NeZero m] (x : expIdentity D m) : expIdentity_2 b m (lieLeNorm b x) = x := by
  funext j
  simp only [expIdentity_2, lieLeNorm]
  rw [Module.Basis.repr_sum_self]
  simp

theorem vEqAdd_2 {v v' : O} (h : expIdentity_2 b m v = expIdentity_2 b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  have hd : ∀ j, (m : ℤ) ∣ b.repr v j - b.repr v' j := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' (hd j)]
  ring

theorem mulIdentity_719 (t : O) {v v' : O} (h : expIdentity_2 b m v = expIdentity_2 b m v') :
    expIdentity_2 b m (t * v) = expIdentity_2 b m (t * v') := by
  obtain ⟨w, rfl⟩ := vEqAdd_2 b h
  rw [mul_add, mul_smul_comm, expIdentityIdentity, expIdentityEqZero_2, add_zero]

def algebraMapEqPolynomial (t : O) (x : expIdentity D m) : expIdentity D m := expIdentity_2 b m (t * lieLeNorm b x)

theorem expIdentityIdentity_19 [NeZero m] {v l t v' : O} (h : v = l + t * v') :
    expIdentity_2 b m v = expIdentity_2 b m l + algebraMapEqPolynomial b t (expIdentity_2 b m v') := by
  rw [h, expIdentityIdentity]
  unfold algebraMapEqPolynomial
  rw [mulIdentity_719 b t (zModIdentity_2 b (expIdentity_2 b m v')).symm]

theorem sumBound_170 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, eventProbability (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun ω h => by simp at h)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := A i) (C := fun ω => ∃ i ∈ s, A i ω) ?_) (by linarith)
    intro ω h1 h2 h3
    obtain ⟨i', hi', h⟩ := h3
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact h1 h
    · exact h2 ⟨i', hi', h⟩

variable (n k : ℕ) (a : ℕ → O)

def zMod_170 (g : ℕ → expIdentity D m) : ℕ → expIdentity D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + algebraMapEqPolynomial b (a (n - (d + 1))) (zMod_170 g d)
      else g (n - (d + 1))

def expIdentity_272 (g : ℕ → expIdentity D m) (j : ℕ) : expIdentity D m := zMod_170 b n k a g (n - j)

theorem expIdentityIdentity_18 (g : ℕ → expIdentity D m) : expIdentity_272 b n k a g n = g n := by
  simp [expIdentity_272, zMod_170]

theorem expIdentityIdentity_24 (g : ℕ → expIdentity D m) {j : ℕ} (hkj : k < j) (hjn : j < n) :
    expIdentity_272 b n k a g j = g j + algebraMapEqPolynomial b (a j) (expIdentity_272 b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [expIdentity_272, e1, zMod_170, e2, ite_eq_left hkj]
  rfl

theorem expIdentityIdentity_28 (g : ℕ → expIdentity D m) {j : ℕ} (hkj : ¬ k < j) (hjn : j < n) : expIdentity_272 b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [expIdentity_272, e1, zMod_170, e2, ite_eq_right hkj]

def expIdentity_256 (g : Fin (n + 1) → expIdentity D m) (j : ℕ) : expIdentity D m := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem expIdentityIdentity_22 (g : Fin (n + 1) → expIdentity D m) {j : ℕ} (hj : j < n + 1) : expIdentity_256 n g j = g ⟨j, hj⟩ := by
  simp [expIdentity_256, hj]

def triImpl (g : Fin (n + 1) → expIdentity D m) : Fin (n + 1) → expIdentity D m := fun j => expIdentity_272 b n k a (expIdentity_256 n g) j

def zMod_154 (e : Fin (n + 1) → expIdentity D m) : Fin (n + 1) → expIdentity D m := fun j =>
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - algebraMapEqPolynomial b (a j) (expIdentity_256 n e (j + 1)) else e j

theorem zModEqG (g : Fin (n + 1) → expIdentity D m) : zMod_154 b n k a (triImpl b n k a g) = g := by
  funext ⟨j, hj⟩
  simp only [zMod_154, triImpl, Fin.val_mk]
  split_ifs with h
  · have h1 : expIdentity_256 n (triImpl b n k a g) (j + 1) = expIdentity_272 b n k a (expIdentity_256 n g) (j + 1) := by
      rw [expIdentityIdentity_22 n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, expIdentityIdentity_24 b n k a _ h.1 h.2, expIdentityIdentity_22 n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [expIdentityIdentity_28 b n k a _ (fun hk => h ⟨hk, hjn⟩) hjn, expIdentityIdentity_22 n g hj]
    · obtain rfl : j = n := by omega
      rw [expIdentityIdentity_18, expIdentityIdentity_22 _    g hj]

theorem addGt_46 : Function.Injective (triImpl b n k a (m := m)) :=
  Function.LeftInverse.injective (zModEqG b n k a)

def expIdentity_108 [NeZero m] : (Fin (n + 1) → expIdentity D m) ≃ (Fin (n + 1) → expIdentity D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (addGt_46 b n k a))

theorem expIdentityLeSum [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → MixedSampleSpace → O) {F : MixedSampleSpace → (Fin (n + 1) → expIdentity D m)}
    (hF : IsUniformLocal F) (ε : Fin (n + 1) → ℝ)
    (hSubIdentity_3 : ∀ j : Fin (n + 1), eventProbability (fun ω => F ω j ≠ expIdentity_2 b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (hlowImpl : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → eventProbability (fun ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : MixedSampleSpace → (Fin (n + 1) → expIdentity D m), IsUniformLocal E ∧
      eventProbability (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ expIdentity_2 b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω => expIdentity_108 b n k a (F ω), ExportDependsOnTheory.submoduleIndep hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = expIdentity_2 b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → expIdentity_272 b n k a (expIdentity_256 n (F ω)) j = expIdentity_2 b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      have hknImpl : k < n := by omega
      rw [show j = n by omega, expIdentityIdentity_18, htop hknImpl, expIdentityIdentity_22 n _ (Nat.lt_succ_self n)]
      exact hF' ⟨n, Nat.lt_succ_self n⟩
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have subfieldInProof_128 : expIdentity_256 n (F ω) j = expIdentity_2 b m (ℓ j ω) := by
        rw [expIdentityIdentity_22 n _ hj]
        exact hF' ⟨j, hj⟩
      by_cases hkj : k < j
      · rw [expIdentityIdentity_24 b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), subfieldInProof_128]
        exact (expIdentityIdentity_19 b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [expIdentityIdentity_28 b n k a _ hkj hjn, subfieldInProof_128, hlowImpl j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ expIdentity_108 b n k a (F ω) j ≠ expIdentity_2 b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ expIdentity_2 b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, hNeInProof⟩
    by_contra hc
    push_neg at hc
    exact hNeInProof (key ω (fun j => hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub) (le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (fun ω h1 h2 h => h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (sumBound_170 Finset.univ (fun j ω => F ω j ≠ expIdentity_2 b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ => hSubIdentity_3 j)
  · refine le_trans (sumBound_170 (Finset.Ioo k n) (fun j ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj =>
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    exact_mod_cast (by omega : n - k - 1 ≤ n)

end CardIooValMkTheory
end ZeroFreeHalfPlane.Field
