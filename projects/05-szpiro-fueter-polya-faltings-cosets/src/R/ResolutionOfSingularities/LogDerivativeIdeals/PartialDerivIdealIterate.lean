import Mathlib
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.LogDerivativeIdeals.DerivIdealIterate
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativeIdeal
import R.ResolutionOfSingularities.DerivativeIdeals.OrderAtMultiplicativity

namespace FunctorialResolution

namespace EtaleCoordinates_3

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem coord_smul_partialDeriv_mem_tangentDerivations (h : ι) :
    coordImpl k ι S h • partialDeriv k ι S h ∈
      tangentDerivations k (Ideal.span ({coordImpl k ι S h} : Set S)) :=
  smul_mem_tangentDerivations k (Ideal.span ({coordImpl k ι S h} : Set S))
    (Ideal.mem_span_singleton_self (coordImpl k ι S h)) (partialDeriv k ι S h)

theorem partialDeriv_mem_tangentDerivations_of_ne {i h : ι} (hihImpl : i ≠ h) :
    partialDeriv k ι S i ∈ tangentDerivations k (Ideal.span ({coordImpl k ι S h} : Set S)) := by
  rw [mem_tangentDerivations_span_singleton, partialDeriv_coord_of_ne k ι S i h hihImpl]
  exact Submodule.zero_mem _

theorem coord_mul_partialDeriv_mem_logDerivIdeal (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    coordImpl k ι S h * partialDeriv k ι S h g ∈
      logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J := by
  have hmem := derivation_apply_mem_logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J
    (coordImpl k ι S h • partialDeriv k ι S h)
    (coord_smul_partialDeriv_mem_tangentDerivations k ι S h) hg
  simpa [smul_eq_mul] using hmem

theorem partialDeriv_mem_logDerivIdeal_of_ne {i h : ι} (hihImpl : i ≠ h) (J : Ideal S) {g : S}
    (hg : g ∈ J) :
    partialDeriv k ι S i g ∈ logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J :=
  derivation_apply_mem_logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J
    (partialDeriv k ι S i) (partialDeriv_mem_tangentDerivations_of_ne k ι S hihImpl) hg

def partialDerivIdeal (h : ι) (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ g ∈ J, partialDeriv k ι S h g = x}

private theorem partialDerivIdeal_def (h : ι) (J : Ideal S) :
    partialDerivIdeal k ι S h J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, partialDeriv k ι S h g = x} := rfl

theorem le_partialDerivIdeal (h : ι) (J : Ideal S) : J ≤ partialDerivIdeal k ι S h J := by
  rw [partialDerivIdeal_def]
  exact le_sup_left

theorem partialDeriv_mem_partialDerivIdeal (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    partialDeriv k ι S h g ∈ partialDerivIdeal k ι S h J := by
  rw [partialDerivIdeal_def]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩)

theorem partialDerivIdeal_le_iff (h : ι) (J K : Ideal S) :
    partialDerivIdeal k ι S h J ≤ K ↔ J ≤ K ∧ ∀ g ∈ J, partialDeriv k ι S h g ∈ K := by
  rw [partialDerivIdeal_def, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 ⟨g, hg, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact h2 g hg

theorem partialDerivIdeal_le (h : ι) {J K : Ideal S} (hJK : J ≤ K)
    (hD : ∀ g ∈ J, partialDeriv k ι S h g ∈ K) : partialDerivIdeal k ι S h J ≤ K :=
  (partialDerivIdeal_le_iff k ι S h J K).mpr ⟨hJK, hD⟩

theorem partialDerivIdeal_mono (h : ι) : Monotone (partialDerivIdeal k ι S h) := by
  intro I J hIJ
  rw [partialDerivIdeal_le_iff]
  refine ⟨hIJ.trans (le_partialDerivIdeal k ι S h J), fun g hg => ?_⟩
  exact partialDeriv_mem_partialDerivIdeal k ι S h J (hIJ hg)

theorem partialDerivIdealBound (h : ι) {I J : Ideal S} (hIJ : I ≤ J) :
    partialDerivIdeal k ι S h I ≤ partialDerivIdeal k ι S h J :=
  partialDerivIdeal_mono k ι S h hIJ

theorem partialDerivIdealLeDerivIdeal (h : ι) (J : Ideal S) :
    partialDerivIdeal k ι S h J ≤ derivIdeal k J := by
  rw [partialDerivIdeal_le_iff]
  refine ⟨le_derivIdeal k J, fun g hg => ?_⟩
  exact derivation_apply_mem_derivIdeal k J (partialDeriv k ι S h) hg

theorem partialDerivMemT (h : ι) {G : Set S} {T : Ideal S}
    (hGT : Ideal.span G ≤ T) (hG : ∀ g ∈ G, partialDeriv k ι S h g ∈ T)
    {g : S} (hg : g ∈ Ideal.span G) : partialDeriv k ι S h g ∈ T :=
  derivation_apply_mem_of_mem_span (partialDeriv k ι S h) hGT hG hg

def partialDerivIdealIterate (h : ι) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | l + 1, J => partialDerivIdeal k ι S h (partialDerivIdealIterate h l J)

theorem partialDerivIdealIterate_zero (h : ι) (J : Ideal S) :
    partialDerivIdealIterate k ι S h 0 J = J := rfl

theorem partialDerivIdealIterate_succ (h : ι) (l : ℕ) (J : Ideal S) :
    partialDerivIdealIterate k ι S h (l + 1) J =
      partialDerivIdeal k ι S h (partialDerivIdealIterate k ι S h l J) := rfl

theorem partialDerivIdealIterate_one (h : ι) (J : Ideal S) :
    partialDerivIdealIterate k ι S h 1 J = partialDerivIdeal k ι S h J := rfl

theorem jLePartialDerivIdealIterate (h : ι) (l : ℕ) (J : Ideal S) :
    J ≤ partialDerivIdealIterate k ι S h l J := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
      rw [partialDerivIdealIterate_succ]
      exact ih.trans (le_partialDerivIdeal k ι S h _)

theorem monotonePartialDerivIdealIterate (h : ι) (l : ℕ) :
    Monotone (partialDerivIdealIterate k ι S h l) := by
  induction l with
  | zero =>
      intro I J hIJ
      exact hIJ
  | succ l ih =>
      intro I J hIJ
      rw [partialDerivIdealIterate_succ, partialDerivIdealIterate_succ]
      exact partialDerivIdeal_mono k ι S h (ih hIJ)

theorem partialDerivIdealIterateBound_2 (h : ι) (l : ℕ) (J : Ideal S) :
    partialDerivIdealIterate k ι S h l J ≤ partialDerivIdealIterate k ι S h (l + 1) J := by
  rw [partialDerivIdealIterate_succ]
  exact le_partialDerivIdeal k ι S h _

theorem partialDerivIdealIterateIdentity (h : ι) (l m : ℕ) (J : Ideal S) :
    partialDerivIdealIterate k ι S h (l + m) J =
      partialDerivIdealIterate k ι S h l (partialDerivIdealIterate k ι S h m J) := by
  induction l with
  | zero => rw [Nat.zero_add, partialDerivIdealIterate_zero]
  | succ l ih =>
      rw [Nat.succ_add, partialDerivIdealIterate_succ, partialDerivIdealIterate_succ, ih]

theorem partialDerivIdealIterateBound (h : ι) {l l' : ℕ} (hl : l ≤ l') (J : Ideal S) :
    partialDerivIdealIterate k ι S h l J ≤ partialDerivIdealIterate k ι S h l' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm l d, partialDerivIdealIterateIdentity]
  exact jLePartialDerivIdealIterate k ι S h d _

theorem partialDerivIdealIterateLeDeriv (h : ι) (l : ℕ) (J : Ideal S) :
    partialDerivIdealIterate k ι S h l J ≤ derivIdealIterate k l J := by
  induction l with
  | zero => rw [partialDerivIdealIterate_zero, derivIdealIterate_zero]
  | succ l ih =>
      rw [partialDerivIdealIterate_succ, derivIdealIterate_succ]
      exact (partialDerivIdealLeDerivIdeal k ι S h _).trans (derivIdeal_mono k ih)

private def evalDerivationAddHom (g : S) : Derivation k S S →+ S where
  toFun D := D g
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem derivation_sum_apply_2 (s : Finset ι) (f : ι → Derivation k S S) (g : S) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (evalDerivationAddHom k S g) f s

theorem derivation_apply_eq_sum_partialDeriv [Fintype ι] (D : Derivation k S S) (g : S) :
    D g = ∑ i, D (coordImpl k ι S i) * partialDeriv k ι S i g := by
  have h1 : D g = (∑ i, D (coordImpl k ι S i) • partialDeriv k ι S i : Derivation k S S) g :=
    congrArg (fun E : Derivation k S S => E g) (eq_sum_smul_partialDeriv k ι S D)
  have h2 : (∑ i, D (coordImpl k ι S i) • partialDeriv k ι S i : Derivation k S S) g
      = ∑ i, D (coordImpl k ι S i) * partialDeriv k ι S i g :=
    derivation_sum_apply_2 k ι S Finset.univ (fun i => D (coordImpl k ι S i) • partialDeriv k ι S i) g
  exact h1.trans h2

private theorem derivIdeal_le_logDerivIdeal_sup_partialDerivIdeal [Fintype ι] (h : ι) (I : Ideal S) :
    derivIdeal k I ≤
      logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) I ⊔ partialDerivIdeal k ι S h I := by
  rw [derivIdeal_le_iff]
  refine ⟨(le_logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) I).trans le_sup_left, ?_⟩
  intro D g hg
  rw [derivation_apply_eq_sum_partialDeriv k ι S D g]
  refine Ideal.sum_mem _ ?_
  intro i _
  by_cases hi : i = h
  · rw [hi]
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (partialDeriv_mem_partialDerivIdeal k ι S h I hg))
  · exact Submodule.mem_sup_left
      (Ideal.mul_mem_left _ _ (partialDeriv_mem_logDerivIdeal_of_ne k ι S hi I hg))

private def idealInfComapPartialDeriv (h : ι) (K : Ideal S) : Ideal S where
  carrier := {g : S | g ∈ K ∧ partialDeriv k ι S h g ∈ K}
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha1Impl, ha2Impl⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨Submodule.add_mem K ha1Impl hb1, ?_⟩
    rw [map_add]
    exact Submodule.add_mem K ha2Impl hb2
  zero_mem' := by
    refine ⟨Submodule.zero_mem K, ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem K
  smul_mem' := by
    intro c x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨Ideal.mul_mem_left K c hx1, ?_⟩
    have hl : partialDeriv k ι S h (c * x)
        = c * partialDeriv k ι S h x + x * partialDeriv k ι S h c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show partialDeriv k ι S h (c * x) ∈ K
    rw [hl]
    exact Submodule.add_mem K (Ideal.mul_mem_left K c hx2) (Ideal.mul_mem_right _ K hx1)

private theorem mem_idealInfComapPartialDeriv_iff (h : ι) (K : Ideal S) (g : S) :
    g ∈ idealInfComapPartialDeriv k ι S h K ↔ g ∈ K ∧ partialDeriv k ι S h g ∈ K := Iff.rfl

private theorem partialDerivIdeal_logDerivIdeal_le [Fintype ι] [DecidableEq ι] (h : ι) (I : Ideal S) :
    partialDerivIdeal k ι S h
        (logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) I) ≤
      logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) (partialDerivIdeal k ι S h I) := by
  have key : logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) I ≤
      idealInfComapPartialDeriv k ι S h
        (logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S))
          (partialDerivIdeal k ι S h I)) := by
    rw [logDerivIdeal_le_iff]
    constructor
    · intro g hg
      rw [mem_idealInfComapPartialDeriv_iff]
      refine ⟨?_, ?_⟩
      · exact le_logDerivIdeal k _ _ (le_partialDerivIdeal k ι S h I hg)
      · exact le_logDerivIdeal k _ _ (partialDeriv_mem_partialDerivIdeal k ι S h I hg)
    · intro D hD y hy
      rw [mem_idealInfComapPartialDeriv_iff]
      have hDmem : D (coordImpl k ι S h) ∈ Ideal.span ({coordImpl k ι S h} : Set S) :=
        (mem_tangentDerivations_span_singleton k (coordImpl k ι S h) D).mp hD
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hDmem
      refine ⟨?_, ?_⟩
      · exact logDerivIdeal_mono k _ (le_partialDerivIdeal k ι S h I)
          (derivation_apply_mem_logDerivIdeal k _ I D hD hy)
      · rw [derivation_apply_eq_sum_partialDeriv k ι S D y]
        rw [map_sum]
        refine Ideal.sum_mem _ ?_
        intro i _
        rw [Derivation.leibniz]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul, ← hc, mul_assoc]
            refine Ideal.mul_mem_left _ _ ?_
            exact coord_mul_partialDeriv_mem_logDerivIdeal k ι S h
              (partialDerivIdeal k ι S h I)
              (partialDeriv_mem_partialDerivIdeal k ι S h I hy)
          · rw [smul_eq_mul, partialDeriv_comm k ι S h i y]
            refine Ideal.mul_mem_left _ _ ?_
            exact partialDeriv_mem_logDerivIdeal_of_ne k ι S hi
              (partialDerivIdeal k ι S h I)
              (partialDeriv_mem_partialDerivIdeal k ι S h I hy)
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact le_logDerivIdeal k _ _ (partialDeriv_mem_partialDerivIdeal k ι S h I hy)
          · rw [smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact logDerivIdeal_mono k _ (le_partialDerivIdeal k ι S h I)
              (partialDeriv_mem_logDerivIdeal_of_ne k ι S hi I hy)
  refine partialDerivIdeal_le k ι S h ?_ ?_
  · intro g hg
    exact ((mem_idealInfComapPartialDeriv_iff k ι S h _ g).mp (key hg)).1
  · intro g hg
    exact ((mem_idealInfComapPartialDeriv_iff k ι S h _ g).mp (key hg)).2

private theorem partialDerivIdeal_logDerivIdealIterate_le [Fintype ι] [DecidableEq ι] (h : ι) (m : ℕ)
    (I : Ideal S) :
    partialDerivIdeal k ι S h
        (logDerivIdealIterate k (Ideal.span ({coordImpl k ι S h} : Set S)) m I) ≤
      logDerivIdealIterate k (Ideal.span ({coordImpl k ι S h} : Set S)) m
        (partialDerivIdeal k ι S h I) := by
  induction m with
  | zero => exact le_of_eq (by simp only [logDerivIdealIterate_zero])
  | succ m ih =>
      rw [logDerivIdealIterate_succ, logDerivIdealIterate_succ]
      exact (partialDerivIdeal_logDerivIdeal_le k ι S h _).trans (logDerivIdeal_mono k _ ih)

theorem derivIdealIterate_le_iSup_logDerivIdealIterate_partialDerivIdealIterate [Fintype ι] [DecidableEq ι]
    (h : ι) (n : ℕ) (J : Ideal S) :
    derivIdealIterate k n J ≤
      ⨆ l, ⨆ _ : l ≤ n,
        logDerivIdealIterate k (Ideal.span ({coordImpl k ι S h} : Set S)) (n - l)
          (partialDerivIdealIterate k ι S h l J) := by
  induction n with
  | zero =>
      rw [derivIdealIterate_zero]
      exact le_iSup₂ (f := fun m (_ : m ≤ 0) =>
        logDerivIdealIterate k (Ideal.span ({coordImpl k ι S h} : Set S)) (0 - m)
          (partialDerivIdealIterate k ι S h m J)) 0 le_rfl
  | succ n ih =>
      rw [derivIdealIterate_succ]
      refine le_trans (derivIdeal_mono k ih) ?_
      refine le_trans (derivIdeal_iSup_le k _) ?_
      refine iSup_le fun l => ?_
      refine le_trans (derivIdeal_iSup_le k _) ?_
      refine iSup_le fun hl => ?_
      refine le_trans (derivIdeal_le_logDerivIdeal_sup_partialDerivIdeal k ι S h _) ?_
      refine sup_le ?_ ?_
      · rw [← logDerivIdealIterate_succ, show n - l + 1 = n + 1 - l from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          logDerivIdealIterate k (Ideal.span ({coordImpl k ι S h} : Set S)) (n + 1 - m)
            (partialDerivIdealIterate k ι S h m J)) l (by omega)
      · refine le_trans (partialDerivIdeal_logDerivIdealIterate_le k ι S h (n - l) _) ?_
        rw [← partialDerivIdealIterate_succ, show n - l = n + 1 - (l + 1) from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          logDerivIdealIterate k (Ideal.span ({coordImpl k ι S h} : Set S)) (n + 1 - m)
            (partialDerivIdealIterate k ι S h m J)) (l + 1) (by omega)

theorem tangentDerivationsEqSubmodule_2 [Fintype ι] (h : ι) :
    tangentDerivations k (Ideal.span ({coordImpl k ι S h} : Set S)) =
      Submodule.span S
        (insert (coordImpl k ι S h • partialDeriv k ι S h)
          ((fun i => partialDeriv k ι S i) '' {i : ι | i ≠ h})) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [mem_tangentDerivations_span_singleton] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [eq_sum_smul_partialDeriv k ι S D]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  · rw [Submodule.span_le]
    rintro D (rfl | ⟨i, hi, rfl⟩)
    · exact coord_smul_partialDeriv_mem_tangentDerivations k ι S h
    · exact partialDeriv_mem_tangentDerivations_of_ne k ι S hi

theorem partialDerivMemK [Fintype ι] (h : ι) (J K : Ideal S) :
    logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J ≤ K ↔
      J ≤ K ∧ (∀ g ∈ J, coordImpl k ι S h * partialDeriv k ι S h g ∈ K) ∧
        ∀ i : ι, i ≠ h → ∀ g ∈ J, partialDeriv k ι S i g ∈ K := by
  constructor
  · intro hle
    refine ⟨(le_logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J).trans hle, ?_, ?_⟩
    · intro g hg
      exact hle (coord_mul_partialDeriv_mem_logDerivIdeal k ι S h J hg)
    · intro i hi g hg
      exact hle (partialDeriv_mem_logDerivIdeal_of_ne k ι S hi J hg)
  · rintro ⟨h1, h2, h3⟩
    rw [logDerivIdeal_le_iff]
    refine ⟨h1, ?_⟩
    intro D hD g hg
    rw [mem_tangentDerivations_span_singleton] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [derivation_apply_eq_sum_partialDeriv k ι S D g]
    refine Ideal.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 g hg)
    · exact Ideal.mul_mem_left _ _ (h3 i hi g hg)

theorem logDerivIdealEqIdeal [Fintype ι] (h : ι) (J : Ideal S) :
    logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, coordImpl k ι S h * partialDeriv k ι S h g = x} ⊔
        ⨆ i : {i : ι // i ≠ h}, Ideal.span {x : S | ∃ g ∈ J, partialDeriv k ι S i.1 g = x} := by
  refine le_antisymm ?_ ?_
  · rw [partialDerivMemK]
    refine ⟨?_, ?_, ?_⟩
    · exact le_sup_of_le_left le_sup_left
    · intro g hg
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))
    · intro i hi g hg
      refine Submodule.mem_sup_right ?_
      exact le_iSup (fun j : {j : ι // j ≠ h} =>
          Ideal.span {x : S | ∃ g ∈ J, partialDeriv k ι S j.1 g = x}) ⟨i, hi⟩
        (Ideal.subset_span ⟨g, hg, rfl⟩)
  · refine sup_le (sup_le (le_logDerivIdeal k _ J) ?_) ?_
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact coord_mul_partialDeriv_mem_logDerivIdeal k ι S h J hg
    · refine iSup_le ?_
      rintro ⟨i, hi⟩
      rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact partialDeriv_mem_logDerivIdeal_of_ne k ι S hi J hg

theorem logDerivIdealEqIdeal_2 [Fintype ι] (h : ι) (J : Ideal S) :
    logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J =
      Ideal.span ((J : Set S) ∪
        {x : S | ∃ g ∈ J, coordImpl k ι S h * partialDeriv k ι S h g = x} ∪
        {x : S | ∃ i : ι, i ≠ h ∧ ∃ g ∈ J, partialDeriv k ι S i g = x}) := by
  refine le_antisymm ?_ ?_
  · rw [partialDerivMemK]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inl hg))
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · intro i hi g hg
      exact Ideal.subset_span (Or.inr ⟨i, hi, g, hg, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ((hx | ⟨g, hg, rfl⟩) | ⟨i, hi, g, hg, rfl⟩)
    · exact le_logDerivIdeal k (Ideal.span ({coordImpl k ι S h} : Set S)) J hx
    · exact coord_mul_partialDeriv_mem_logDerivIdeal k ι S h J hg
    · exact partialDeriv_mem_logDerivIdeal_of_ne k ι S hi J hg

end EtaleCoordinates_3

end FunctorialResolution
