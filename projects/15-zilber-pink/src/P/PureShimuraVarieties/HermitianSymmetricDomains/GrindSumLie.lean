import Mathlib

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

abbrev ad (x : G) : End ℝ G := LieAlgebra.ad ℝ G x
def ev (h : G) (c : ℝ) : Submodule ℝ G := (ad h).eigenspace c
theorem jMemSubmoduleMatrix {h x : G} {c : ℝ} : x ∈ ev h c ↔ ⁅h, x⁆ = c • x := End.mem_eigenspace_iff
def SubmoduleCenCondition (h : G) : Prop := ⨆ c, ev h c = ⊤
def SubalgebraInsertCondition (h : G) (S : Submodule ℝ G) : Prop := ∀ x ∈ S, ⁅h, x⁆ ∈ S
def cenImpl (S : Submodule ℝ G) : Submodule ℝ G := ⨅ s ∈ S, LinearMap.ker (ad s)
def submoduleInProof_324 (S : Submodule ℝ G) : Submodule ℝ G := ⨆ s ∈ S, LinearMap.range (ad s)
theorem cenIff {S : Submodule ℝ G} {x : G} : x ∈ cenImpl S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := by simp [cenImpl]

theorem addIdentity_108 {h x y : G} {a b : ℝ} (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) : ⁅h, ⁅x, y⁆⁆ = (a + b) • ⁅x, y⁆ := by
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]
theorem addIdentityZeroSmul {h h' : G} (e : ⁅h', h⁆ = 0) (c : ℝ) : SubalgebraInsertCondition h (ev h' c) := fun x hx =>
  jMemSubmoduleMatrix.2 (by simpa using addIdentity_108 (e.trans (zero_smul ℝ h).symm) (jMemSubmoduleMatrix.1 hx))
theorem SubalgebraInsertCondition.degreeOfLeN {h : G} {S T : Submodule ℝ G} (a : SubalgebraInsertCondition h S) (b : SubalgebraInsertCondition h T) : SubalgebraInsertCondition h (S ⊓ T) :=
  fun x hx => ⟨a x hx.1, b x hx.2⟩
theorem iSupLeMemISupOfMem {h : G} {κ : Type} {S : κ → Submodule ℝ G} (a : ∀ i, SubalgebraInsertCondition h (S i)) : SubalgebraInsertCondition h (⨆ i, S i) := fun _ hx =>
  (iSup_le fun c x hx => mem_iSup_of_mem c (a c x hx) : _ ≤ (⨆ i, S i).comap (ad h)) hx
theorem aEqB_45 {h x : G} {a b : ℝ} (x0 : x ≠ 0) (ha : ⁅h, x⁆ = a • x) (hb : ⁅h, x⁆ = b • x) : a = b :=
  smul_left_injective ℝ x0 (ha.symm.trans hb)

theorem cNePolynomial {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (h : ∑ i, |m i| ≤ 2) (z : ∀ i, ∃ k : ℤ, m i = k) :
    (∀ j, m j = 0) ∨ ∃ (a b : ι) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + if j = b then τ else 0) ∧
      (∀ s : Finset ι, ∑ i ∈ s, m i = (if a ∈ s then σ else 0) + if b ∈ s then τ else 0) ∧
      ∀ l : ι → ℝ, ∑ i, l i * m i = l a * σ + l b * τ := by
  have st : ∀ m : ι → ℝ, (∀ i, ∃ k : ℤ, m i = k) → (∀ j, m j = 0) ∨ ∃ (a : ι) (σ : ℝ) (m' : ι → ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + m' j) ∧ ∑ i, |m i| = 1 + ∑ i, |m' i| ∧ ∀ i, ∃ k : ℤ, m' i = k := fun m z => by
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨a, ha⟩ := not_forall.1 n
    obtain ⟨k, hk⟩ := z a
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |k| = 1 + |k - σ| := by
      have : k ≠ 0 := fun e => ha (by simp [hk, e])
      rcases this.lt_or_gt with e | e
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg e, abs_of_nonpos (by omega)]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_of_pos e, abs_of_nonneg (by omega)]; ring⟩
    refine ⟨a, σ, Function.update m a (k - σ : ℤ), by exact_mod_cast s1, fun j => ?_, ?_, fun i => ?_⟩
    · by_cases e : j = a <;> simp [e, hk]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← add_assoc,
        Function.update_self, hk]
      congr 1
      · exact_mod_cast s2
      · exact Finset.sum_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)]
    · rw [Function.update_apply]
      split_ifs
      exacts [⟨_, rfl⟩, z i]
  refine (st m z).imp_right fun ⟨a, σ, m', s1, s2, s3Impl, s4Impl⟩ => ?_
  obtain ⟨b, τ, t1, t2⟩ : ∃ (b : ι) (τ : ℝ), (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧ ∀ j, m' j = if j = b then τ else 0 := by
    rcases st m' s4Impl with e | ⟨b, τ, m'', t1, t2, t3Impl, -⟩
    · exact ⟨a, 0, Or.inl rfl, by simpa using e⟩
    · refine ⟨b, τ, Or.inr t1, fun j => ?_⟩
      have := Finset.single_le_sum (f := fun i => |m'' i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      rw [t2, abs_nonpos_iff.1 (by linarith : |m'' j| ≤ 0), add_zero]
  simp only [t2] at s2
  exact ⟨a, b, σ, τ, s1, t1, s2, fun s => by simp [s2, Finset.sum_add_distrib],
    fun l => by simp [s2, mul_add, Finset.sum_add_distrib]⟩

variable [FiniteDimensional ℝ G]
theorem valuationLtOne_2 {h : G} {S P : Submodule ℝ G} (d : SubmoduleCenCondition h) (s : SubalgebraInsertCondition h S) (H : ∀ (c : ℝ), ∀ x ∈ S, ⁅h, x⁆ = c • x → x ∈ P) :
    S ≤ P := (Submodule.eq_iSup_inf_genEigenspace (f := ad h) 1 s d).le.trans
  (iSup_le fun c x hx => H c x hx.1 (jMemSubmoduleMatrix.1 hx.2))

def prodMemF {ι : Type} (e f : ι → G) (i : ι) : G := (-4 : ℝ) • ⁅e i, f i⁆
structure frameInProof {ι : Type} [Fintype ι] (e f : ι → G) : Prop where
  eeImpl : ∀ i j, ⁅e i, e j⁆ = 0
  rangeIdentity_3 : ∀ i j, ⁅f i, f j⁆ = 0
  efImpl : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
  he : ∀ i, ⁅prodMemF e f i, e i⁆ = (2 : ℝ) • e i
  hf : ∀ i, ⁅prodMemF e f i, f i⁆ = (-2 : ℝ) • f i
  singleEqDiagonal : ∀ i, SubmoduleCenCondition (prodMemF e f i)
  wt : ∀ (m : ι → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅prodMemF e f i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k

omit [FiniteDimensional ℝ G] in
theorem valueEqZero_583 {ι : Type} {e f : ι → G} {i : ι} {x : G} (a : ⁅e i, x⁆ = 0) (b : ⁅f i, x⁆ = 0) : ⁅prodMemF e f i, x⁆ = 0 := by
  simp [prodMemF, a, b]

namespace frameInProof
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e f : ι → G} (F : frameInProof e f)
def submoduleSubmodule (e f : ι → G) (s : Finset ι) : G := ∑ i ∈ s, prodMemF e f i
def mvPowerSeriesDvdDiagonal (e f : ι → G) (l : ι → ℝ) : G := ∑ i, l i • prodMemF e f i
section
omit [FiniteDimensional ℝ G] [DecidableEq ι]
omit [Fintype ι] in
theorem submoduleSubmoduleEqSum {m : ι → ℝ} {x : G} (h : ∀ i, ⁅prodMemF e f i, x⁆ = m i • x) (s : Finset ι) :
    ⁅submoduleSubmodule e f s, x⁆ = (∑ i ∈ s, m i) • x := by simp [submoduleSubmodule, sum_lie, h, Finset.sum_smul]
theorem sumIdentity_211 {m : ι → ℝ} {x : G} (h : ∀ i, ⁅prodMemF e f i, x⁆ = m i • x) (l : ι → ℝ) :
    ⁅mvPowerSeriesDvdDiagonal e f l, x⁆ = (∑ i, l i * m i) • x := by simp [mvPowerSeriesDvdDiagonal, sum_lie, h, Finset.sum_smul, mul_smul]
include F
theorem heImpl {i j : ι} (n : i ≠ j) : ⁅prodMemF e f i, e j⁆ = 0 :=
  valueEqZero_583 (F.eeImpl i j) (by rw [← lie_skew, F.efImpl j i n.symm, neg_zero])
theorem hf' {i j : ι} (n : i ≠ j) : ⁅prodMemF e f i, f j⁆ = 0 := valueEqZero_583 (F.efImpl i j n) (F.rangeIdentity_3 i j)
theorem mvPolynomialNeAeval (i j : ι) : ⁅prodMemF e f i, prodMemF e f j⁆ = 0 := by
  by_cases n : i = j
  · rw [n, lie_self]
  · conv_lhs => rw [prodMemF.eq_1 e f j, lie_smul, leibniz_lie, F.heImpl n, F.hf' n]
    simp
theorem submoduleSubmoduleEqZero (s : Finset ι) (j : ι) : ⁅submoduleSubmodule e f s, prodMemF e f j⁆ = 0 := by simp [submoduleSubmodule, sum_lie, F.mvPolynomialNeAeval]
theorem valueEqZero_487 (l : ι → ℝ) (j : ι) : ⁅mvPowerSeriesDvdDiagonal e f l, prodMemF e f j⁆ = 0 := by simp [mvPowerSeriesDvdDiagonal, sum_lie, F.mvPolynomialNeAeval]
end
include F

theorem adjoinEqTop {S P : Submodule ℝ G} (st : ∀ i, SubalgebraInsertCondition (prodMemF e f i) S)
    (H : ∀ m : ι → ℝ, ∀ x ∈ S, x ≠ 0 → (∀ i, ⁅prodMemF e f i, x⁆ = m i • x) → x ∈ P) : S ≤ P := by
  have : ∀ (s : Finset ι) (S : Submodule ℝ G), (∀ i, SubalgebraInsertCondition (prodMemF e f i) S) →
      (∀ m : ι → ℝ, ∀ x ∈ S, (∀ i ∈ s, ⁅prodMemF e f i, x⁆ = m i • x) → x ∈ P) → S ≤ P := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun S _ H x hx => H 0 x hx (by simp)
    | insert i s _ ih =>
      refine fun S st H => valuationLtOne_2 (F.singleEqDiagonal i) (st i) fun c x a b => ih (S ⊓ ev (prodMemF e f i) c)
        (fun j => (st j).degreeOfLeN (addIdentityZeroSmul (F.mvPolynomialNeAeval i j) c)) (fun m y hy hm => H (Function.update m i c) y hy.1 fun j hj => ?_)
        ⟨a, jMemSubmoduleMatrix.2 b⟩
      rw [Function.update_apply]
      split_ifs with k
      · exact k ▸ jMemSubmoduleMatrix.1 hy.2
      · exact hm j ((Finset.mem_insert.1 hj).resolve_left k)
  exact this Finset.univ S st fun m x a b => (eq_or_ne x 0).elim (· ▸ P.zero_mem) fun n => H m x a n fun i =>
    b i (Finset.mem_univ i)

theorem factorialBound {s : Finset ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅submoduleSubmodule e f s, x⁆ = c • x) : x = 0 :=
  F.adjoinEqTop (P := ⊥) (fun i => addIdentityZeroSmul (F.submoduleSubmoduleEqZero s i) c) (fun m x a n b => absurd ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (F.wt m x n b).1))
    (aEqB_45 n (jMemSubmoduleMatrix.1 a) (submoduleSubmoduleEqSum b s) ▸ not_le.2 hc)) (jMemSubmoduleMatrix.2 h)

theorem containsSpecialLinear_4 {i : ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅prodMemF e f i, x⁆ = c • x) : x = 0 :=
  F.factorialBound (s := {i}) hc (by rwa [submoduleSubmodule, Finset.sum_singleton])

theorem existsMvPolynomialAeval {s : Finset ι} {c : ℝ} (hc : c = 2 ∨ c = -2) {x : G} (h : ⁅submoduleSubmodule e f s, x⁆ = c • x) {j : ι} (n : j ∉ s) :
    ⁅prodMemF e f j, x⁆ = 0 := F.adjoinEqTop (P := LinearMap.ker (ad (prodMemF e f j))) (fun i => addIdentityZeroSmul (F.submoduleSubmoduleEqZero s i) c)
  (fun m x a n0 b => by
    have k := aEqB_45 n0 (jMemSubmoduleMatrix.1 a) (submoduleSubmoduleEqSum b s)
    have : m j = 0 := by
      rcases cNePolynomial (F.wt m x n0 b).1 (F.wt m x n0 b).2 with z | ⟨a, b, σ, τ, s1, s2, s3Impl, s4Impl, -⟩
      · exact z j
      · rw [s4Impl] at k
        grind
    exact (b j).trans (by rw [this, zero_smul])) (jMemSubmoduleMatrix.2 h)

theorem mono {s t : Finset ι} (h : s ⊆ t) : ev (submoduleSubmodule e f s) 2 ≤ ev (submoduleSubmodule e f t) 2 := fun x hx => jMemSubmoduleMatrix.2 (by
  rw [submoduleSubmodule, ← Finset.sum_sdiff h, add_lie, sum_lie, Finset.sum_eq_zero fun j n =>
    F.existsMvPolynomialAeval (Or.inl rfl) (jMemSubmoduleMatrix.1 hx) (Finset.mem_sdiff.1 n).2, zero_add]
  exact jMemSubmoduleMatrix.1 hx)

theorem submoduleSubmodule_17 (s : Finset ι) : SubmoduleCenCondition (submoduleSubmodule e f s) := top_le_iff.1 (F.adjoinEqTop (fun _ _ _ => trivial) fun m _ _ _ b =>
  mem_iSup_of_mem (∑ i ∈ s, m i) (jMemSubmoduleMatrix.2 (submoduleSubmoduleEqSum b s)))

theorem adjoinLeSubmodule {l : ι → ℝ} (analyticAtInProof : ∀ i, 0 < l i) {s : Finset ι} (up : ∀ i ∈ s, ∀ j ∉ s, l j < l i) {W : Submodule ℝ G}
    (st : ∀ i, SubalgebraInsertCondition (prodMemF e f i) W) (hW : ∀ x ∈ W, x ≠ 0 → ∀ c : ℝ, ⁅mvPowerSeriesDvdDiagonal e f l, x⁆ = c • x → 0 ≤ c) {z : G} (hz : z ∈ W) :
    SubalgebraInsertCondition z (ev (submoduleSubmodule e f s) 2) := fun u hu => by
  rw [← lie_skew, neg_mem_iff]
  refine F.adjoinEqTop (P := (ev (submoduleSubmodule e f s) 2).comap (ad u)) st (fun m x a n b => ?_) hz
  have k := hW x a n _ (sumIdentity_211 b l)
  have k2Impl : 0 ≤ ∑ i ∈ s, m i := by
    rcases cNePolynomial (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, s4Impl, cardGt⟩
    · simp [z]
    · rw [cardGt] at k
      rw [s4Impl]
      have h1 := And.intro (analyticAtInProof a) (analyticAtInProof b)
      have h2 := fun x => up a x b
      have h3 := fun x => up b x a
      clear * - k s1 s2 h1 h2 h3
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
  have k3 := addIdentity_108 (jMemSubmoduleMatrix.1 hu) (submoduleSubmoduleEqSum b s)
  rcases k2Impl.eq_or_lt with z | z
  · exact jMemSubmoduleMatrix.2 (by rwa [← z, add_zero] at k3)
  · exact jMemSubmoduleMatrix.2 (k3.trans (by simp [F.factorialBound (lt_abs.2 (Or.inl (by linarith))) k3]))
end frameInProof

structure MvPolynomialSubringCondition (𝓡 : Submodule ℝ G → Prop) : Prop where
  inf : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨅ i, S i)
  sup : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨆ i, S i)
  cenImpl : ∀ S, 𝓡 S → 𝓡 (cenImpl S)
  submoduleInProof_324 : ∀ S, 𝓡 S → 𝓡 (submoduleInProof_324 S)

omit [FiniteDimensional ℝ G] in
theorem MvPolynomialSubringCondition.infEqIInfInf {𝓡 : Submodule ℝ G → Prop} (C : MvPolynomialSubringCondition 𝓡) {S T : Submodule ℝ G} (a : 𝓡 S) (b : 𝓡 T) : 𝓡 (S ⊓ T) :=
  inf_eq_iInf S T ▸ C.inf _ fun i => by cases i <;> assumption

theorem frameInProof.totalDegreeEqAeval {r : ℕ} {e f : Fin r → G} (F : frameInProof e f) {l : Fin r → ℝ} (analyticAtInProof : ∀ i, 0 < l i) (analyticAtGtPolynomial : StrictAnti l)
    {𝓡 : Submodule ℝ G → Prop} (C : MvPolynomialSubringCondition 𝓡) (R : ∀ c, 𝓡 (ev (frameInProof.mvPowerSeriesDvdDiagonal e f l) c)) (s : Finset (Fin r)) :
    𝓡 (ev (frameInProof.submoduleSubmodule e f s) 2) := by
  have off : ∀ {i j : Fin r} {c : ℝ} {x : G}, c = 2 ∨ c = -2 → ⁅prodMemF e f i, x⁆ = c • x →
      ⁅prodMemF e f j, x⁆ = (if j = i then c else 0) • x := fun {i j c x} hc h => by
    split_ifs with n
    · rwa [n]
    · rw [zero_smul]
      exact F.existsMvPolynomialAeval (s := {i}) hc (by rwa [frameInProof.submoduleSubmodule, Finset.sum_singleton]) (by simpa using n)
  have V : ∀ i c, c = 2 ∨ c = -2 → 𝓡 (ev (prodMemF e f i) c) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro c hc
      convert C.infEqIInfInf (R (l i * c)) (C.inf (κ := {j // j < i}) _ fun j =>
        C.infEqIInfInf (C.cenImpl _ (ih j j.2 2 (Or.inl rfl))) (C.cenImpl _ (ih j j.2 (-2) (Or.inr rfl)))) using 1
      refine le_antisymm (fun x hx => ?_) (le_trans (b := ev (frameInProof.mvPowerSeriesDvdDiagonal e f l) (l i * c) ⊓ ⨅ j : {j // j < i}, ev (prodMemF e f j) 0)
        (inf_le_inf_left _ (iInf_mono fun j x hx => jMemSubmoduleMatrix.2 ?_)) (F.adjoinEqTop (fun k => (addIdentityZeroSmul (F.valueEqZero_487 l k) _).degreeOfLeN
          fun x hx => (mem_iInf _).2 fun j => addIdentityZeroSmul (F.mvPolynomialNeAeval _ _) _ x ((mem_iInf _).1 hx j)) fun m x a n b => ?_))
      · have k : ∀ j : {j // j < i}, ∀ c', c' = 2 ∨ c' = -2 → x ∈ cenImpl (ev (prodMemF e f j) c') := fun j c' h =>
          cenIff.2 fun u hu => by
            have a1 := addIdentity_108 (jMemSubmoduleMatrix.1 hu) (off hc (jMemSubmoduleMatrix.1 hx))
            have a2 := addIdentity_108 (off h (jMemSubmoduleMatrix.1 hu)) (jMemSubmoduleMatrix.1 hx)
            rw [if_neg j.2.ne, add_zero] at a1
            rw [if_neg j.2.ne', zero_add] at a2
            by_contra n
            have := aEqB_45 n (off h a1) a2
            rw [if_neg j.2.ne'] at this
            grind
        exact ⟨jMemSubmoduleMatrix.2 (by simpa using frameInProof.sumIdentity_211 (fun j => off hc (jMemSubmoduleMatrix.1 hx)) l),
          (mem_iInf _).2 fun j => ⟨k j _ (Or.inl rfl), k j _ (Or.inr rfl)⟩⟩
      · rw [zero_smul]
        exact valueEqZero_583 (cenIff.1 hx.1 _ (jMemSubmoduleMatrix.2 (F.he _))) (cenIff.1 hx.2 _ (jMemSubmoduleMatrix.2 (F.hf _)))
      · have k := aEqB_45 n (jMemSubmoduleMatrix.1 a.1) (frameInProof.sumIdentity_211 b l)
        have mvPolynomialInProof : ∀ j, j < i → m j = 0 := fun j h => aEqB_45 n (b j) (jMemSubmoduleMatrix.1 ((mem_iInf _).1 a.2 ⟨j, h⟩))
        have : m i = c := by
          have := analyticAtInProof i
          rcases cNePolynomial (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, s3Impl, -, cardGt⟩
          · simp only [z, mul_zero, Finset.sum_const_zero] at k
            grind
          · rw [cardGt] at k
            have h1 := And.intro (analyticAtInProof a) (analyticAtInProof b)
            have h2 := And.intro (mvPolynomialInProof a) (mvPolynomialInProof b)
            have h3 := And.intro (@analyticAtGtPolynomial i a) (@analyticAtGtPolynomial i b)
            rw [s3Impl, s3Impl] at h2
            rw [s3Impl]
            clear * - k s1 s2 h1 h2 h3 hc this
            rcases hc with rfl | rfl <;> rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
        exact jMemSubmoduleMatrix.2 (this ▸ b i)
  let K : Fin r → End ℝ G := fun j => (ad (prodMemF e f j) - 1) * (ad (prodMemF e f j) - 2) * ad (frameInProof.mvPowerSeriesDvdDiagonal e f l)
  have elimAddCases : ∀ {m : Fin r → ℝ} {x : G}, (∀ i, ⁅prodMemF e f i, x⁆ = m i • x) → ∀ j,
      K j x = ((m j - 1) * (m j - 2) * ∑ i, l i * m i) • x := fun {m x} b j => by
    simp only [K, End.mul_apply, LieAlgebra.ad_apply, frameInProof.sumIdentity_211 b, map_smul, LinearMap.sub_apply, b, End.one_apply,
      End.ofNat_apply, lie_sub, lie_smul, lie_nsmul]
    module
  have subringInProof_43 : ∀ i j, SubalgebraInsertCondition (prodMemF e f i) (LinearMap.ker (K j)) := fun i j x hx => by
    have : ⊤ ≤ LinearMap.ker (K j * ad (prodMemF e f i) - ad (prodMemF e f i) * K j) := F.adjoinEqTop (fun _ _ _ => trivial)
      fun m x _ _ b => by simp [b, elimAddCases b, smul_comm (m i)]
    simpa [show K j x = 0 from hx] using this (mem_top (x := x))
  have subfieldInProof : ∀ j, submoduleInProof_324 (ev (prodMemF e f j) 2) ≤ LinearMap.ker (K j) := fun j => iSup₂_le fun u hu => by
    rw [LinearMap.range_eq_map, map_le_iff_le_comap]
    refine F.adjoinEqTop (fun _ _ _ => trivial) fun m x _ n b => ?_
    have b' := fun i => addIdentity_108 (off (Or.inl rfl) (jMemSubmoduleMatrix.1 hu)) (b i)
    show K j ⁅u, x⁆ = 0
    rw [elimAddCases b', smul_eq_zero, or_iff_not_imp_right]
    intro n'
    have k : ¬ 2 < |(if j = j then (2 : ℝ) else 0) + m j| := fun h => n' (F.containsSpecialLinear_4 h (b' j))
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, lt_abs] at k ⊢
    rcases cNePolynomial (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, s3Impl, -, cardGt⟩
    · simp [z]
    · rw [cardGt]
      have := s3Impl j
      grind
  convert C.sup (κ := s × s) (fun p => if p.1 = p.2 then ev (prodMemF e f p.1) 2 else submoduleInProof_324 (ev (prodMemF e f p.1) 2) ⊓
    submoduleInProof_324 (ev (prodMemF e f p.2) 2) ⊓ ⨆ c : {c : ℝ // 0 < c}, ev (frameInProof.mvPowerSeriesDvdDiagonal e f l) c) fun p => ?_ using 1
  · refine le_antisymm (F.adjoinEqTop (fun i => addIdentityZeroSmul (F.submoduleSubmoduleEqZero s i) _) fun m x a n b => ?_) (iSup_le fun ⟨j, k⟩ => ?_)
    · have k := aEqB_45 n (jMemSubmoduleMatrix.1 a) (frameInProof.submoduleSubmoduleEqSum b s)
      have colIdentity : ∀ j, m j = 1 → x ∈ submoduleInProof_324 (ev (prodMemF e f j) 2) := fun j h => mem_iSup_of_mem (e j)
        (mem_iSup_of_mem (jMemSubmoduleMatrix.2 (F.he j)) ⟨(-4 : ℝ) • ⁅f j, x⁆, by
          have := b j
          rw [h, one_smul, prodMemF, smul_lie, lie_lie, F.containsSpecialLinear_4 (by rw [h]; norm_num) (addIdentity_108 (F.he j) (b j)), lie_zero,
            sub_zero] at this
          simpa using this⟩)
      rcases cNePolynomial (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, s3Impl, s4Impl, cardGt⟩
      · simp [z] at k
      · rw [s4Impl] at k
        obtain ⟨h1, h2, rfl, rfl⟩ : a ∈ s ∧ a' ∈ s ∧ σ = 1 ∧ τ = 1 := by grind
        refine mem_iSup_of_mem (⟨a, h1⟩, ⟨a', h2⟩) ?_
        have := s3Impl a
        have := s3Impl a'
        simp only [Subtype.mk.injEq]
        split_ifs with q
        · exact jMemSubmoduleMatrix.2 ((b a).trans (by congr 1; grind))
        · exact ⟨⟨colIdentity a (by grind), colIdentity a' (by grind)⟩, mem_iSup_of_mem ⟨∑ i, l i * m i, by
            rw [cardGt]; linarith [analyticAtInProof a, analyticAtInProof a']⟩ (jMemSubmoduleMatrix.2 (frameInProof.sumIdentity_211 b l))⟩
    · dsimp only
      split_ifs with q
      · exact le_trans (by rw [frameInProof.submoduleSubmodule, Finset.sum_singleton]) (F.mono (Finset.singleton_subset_iff.2 j.2))
      refine (inf_le_inf_right _ (inf_le_inf (subfieldInProof j) (subfieldInProof k))).trans (F.adjoinEqTop (fun i => ((subringInProof_43 i j).degreeOfLeN (subringInProof_43 i k)).degreeOfLeN
        (iSupLeMemISupOfMem fun c => addIdentityZeroSmul (F.valueEqZero_487 l i) _))
        fun m x a n b => jMemSubmoduleMatrix.2 ((frameInProof.submoduleSubmoduleEqSum b s).trans ?_))
      have c0 : ∑ i, l i * m i ≠ 0 := fun z => n (disjoint_def.1 ((ad (frameInProof.mvPowerSeriesDvdDiagonal e f l)).eigenspaces_iSupIndep 0) x
        (jMemSubmoduleMatrix.2 (z ▸ frameInProof.sumIdentity_211 b l)) (SetLike.le_def.1 (iSup_le fun c : {c : ℝ // 0 < c} => le_iSup₂_of_le
          (f := fun j (_ : j ≠ 0) => ev (frameInProof.mvPowerSeriesDvdDiagonal e f l) j) c.1 c.2.ne' le_rfl) a.2))
      have k1Impl := (mul_eq_zero.1 ((smul_eq_zero.1 ((elimAddCases b j).symm.trans a.1.1)).resolve_right n)).resolve_right c0
      have k2Impl := (mul_eq_zero.1 ((smul_eq_zero.1 ((elimAddCases b k).symm.trans a.1.2)).resolve_right n)).resolve_right c0
      congr 1
      rcases cNePolynomial (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, s3Impl, s4Impl, -⟩
      · simp [z] at k1Impl
      · rw [s4Impl]
        have := s3Impl j
        have := s3Impl k
        have := j.2
        have := k.2
        have : j.1 ≠ k.1 := fun h => q (Subtype.ext h)
        grind
  · have v := fun i => V i 2 (Or.inl rfl)
    split_ifs
    exacts [v _, C.infEqIInfInf (C.infEqIInfInf (C.submoduleInProof_324 _ (v _)) (C.submoduleInProof_324 _ (v _))) (C.sup _ fun c => R _)]

end PureShimura.N.A
