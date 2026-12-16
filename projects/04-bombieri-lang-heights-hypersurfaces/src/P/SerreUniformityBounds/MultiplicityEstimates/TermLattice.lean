module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFun
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence.PeriodPairPrimeCondition_3
open PeriodPair Filter Topology

variable {Λ : PeriodPair} {p : ℕ}

theorem latticeIffZMod (hp : p ≠ 0) (x y : ℤ) :
    ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p ∈ Λ.lattice ↔ (x : ZMod p) = 0 ∧ (y : ZMod p) = 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have key : ∀ z : ℤ, ((z : ℚ) / p).den = 1 ↔ (z : ZMod p) = 0 := by
    intro z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Rat.den_eq_one_iff]
    constructor
    · intro h
      refine ⟨((z : ℚ) / p).num, ?_⟩
      have h2 : (z : ℚ) = p * ((z : ℚ) / p).num := by rw [h]; field_simp
      exact_mod_cast h2
    · rintro ⟨k, rfl⟩
      have : ((((p : ℤ) * k : ℤ) : ℚ) / p) = (k : ℚ) := by push_cast; field_simp
      rw [this, Rat.num_intCast]
  have e : ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p = (((x : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ + (((y : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
    push_cast; ring
  rw [e, mul_ω₁_add_mul_ω₂_mem_lattice, key, key]

theorem elimCexpEqAdd (a : Fin 2 → ZMod p) :
    elimCexp Λ a = ((((a 0).val : ℤ) : ℂ) * Λ.ω₁ + (((a 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
  simp [elimCexp]

theorem elimCexpMemLattice_4 (hp : p ≠ 0) (a : Fin 2 → ZMod p) :
    (p : ℂ) * elimCexp Λ a ∈ Λ.lattice := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [elimCexp, mul_div_cancel₀ _ hp']
  have h := add_mem (Submodule.smul_mem Λ.lattice ((a 0).val : ℤ) Λ.ω₁_mem_lattice)
    (Submodule.smul_mem Λ.lattice ((a 1).val : ℤ) Λ.ω₂_mem_lattice)
  simpa [zsmul_eq_mul] using h

theorem aEqB_148 [NeZero p] {a b : Fin 2 → ZMod p}
    (h : elimCexp Λ a - elimCexp Λ b ∈ Λ.lattice) : a = b := by
  have e : elimCexp Λ a - elimCexp Λ b = ((((a 0).val - (b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val - (b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    rw [elimCexpEqAdd, elimCexpEqAdd]; push_cast; ring
  rw [e, latticeIffZMod (NeZero.ne p)] at h
  obtain ⟨h0, h1⟩ := h
  push_cast [ZMod.natCast_val, ZMod.cast_id', id] at h0 h1
  funext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

theorem elimCexpMemLattice [NeZero p] (a b : Fin 2 → ZMod p) :
    elimCexp Λ a + elimCexp Λ b - elimCexp Λ (a + b) ∈ Λ.lattice := by
  have e : elimCexp Λ a + elimCexp Λ b - elimCexp Λ (a + b) =
      ((((a 0).val + (b 0).val - (a 0 + b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val + (b 1).val - (a 1 + b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    simp only [elimCexpEqAdd, Pi.add_apply]; push_cast; ring
  rw [e, latticeIffZMod (NeZero.ne p)]
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  constructor <;> ring

theorem elimCexpNotMemLattice_4 (hodd : p % 2 = 1) (g : Fin 2 → ZMod p) (i : Fin 2) :
    ![Λ.ω₁ / 2, Λ.ω₂ / 2] i + elimCexp Λ g ∉ Λ.lattice := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have odd : ∀ n : ℕ, ((1 / 2 + (n : ℚ) / p : ℚ)).den ≠ 1 := by
    intro n h
    rw [Rat.den_eq_one_iff] at h
    have h2 : ((((1 / 2 + (n : ℚ) / p : ℚ)).num : ℚ)) * (2 * p) = p + 2 * n := by
      rw [h]; field_simp
    have h3 : 2 * ((((1 / 2 + (n : ℚ) / p : ℚ)).num) * p) = (p : ℤ) + 2 * n := by
      have : ((((1 / 2 + (n : ℚ) / p : ℚ)).num * (2 * p) : ℤ) : ℚ) = ((p + 2 * n : ℤ) : ℚ) := by
        push_cast; exact h2
      have := Int.cast_injective this
      linarith
    generalize (((1 / 2 + (n : ℚ) / p : ℚ)).num) * p = m at h3
    omega
  fin_cases i
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 0 + elimCexp Λ g = ((1 / 2 + ((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [elimCexp]; ring
    simp only [Fin.zero_eta] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.1
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 1 + elimCexp Λ g = ((((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((1 / 2 + ((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [elimCexp]; ring
    simp only [Fin.mk_one] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.2

theorem uEqV_13 {u v : ℂ → ℂ} (hu : Continuous u) (hvImpl : Continuous v) (t : ℂ)
    (h : ∀ w, w + t ∉ Λ.lattice → u w = v w) : u = v := by
  have : Countable Λ.lattice := Countable.of_equiv _ Λ.latticeEquivProd.toEquiv.symm
  have hc : ((· + t) ⁻¹' (Λ.lattice : Set ℂ)).Countable :=
    (Set.countable_coe_iff.mp this).preimage (add_left_injective t)
  exact Continuous.ext_on (hc.dense_compl ℝ) hu hvImpl fun w hw => h w hw

def weierstrassPInProof_11 (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t w : ℂ) : ℂ :=
  Λ.weierstrassP (w + t) * θ (p * w) ^ 2

def term (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t : ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (weierstrassPInProof_11 Λ θ p t) Set.univ

variable {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem analyticAtGtMul_4 (hθ : AddSubmonoidModelCondition Λ η θ) (x : ℂ) : AnalyticAt ℂ (fun w => θ (p * w)) x :=
  (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul analyticAt_id)

theorem meromorphicOnWeierstrassP (hθ : AddSubmonoidModelCondition Λ η θ) (t : ℂ) : MeromorphicOn (weierstrassPInProof_11 Λ θ p t) Set.univ := by
  intro x _
  have h1 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  exact h1.mul ((analyticAtGtMul_4 hθ x).pow 2).meromorphicAt

theorem analyticAtWeierstrassP {t x : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (h : x + t ∉ Λ.lattice) :
    AnalyticAt ℂ (weierstrassPInProof_11 Λ θ p t) x := by
  have h1 : AnalyticAt ℂ (fun w => Λ.weierstrassP (w + t)) x :=
    (Λ.analyticOnNhd_weierstrassP (x + t) h).comp (f := fun w => w + t) (analyticAt_id.add analyticAt_const)
  exact h1.mul ((analyticAtGtMul_4 hθ x).pow 2)

theorem meromorphicOrderAtEqZero {t x : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : meromorphicOrderAt (weierstrassPInProof_11 Λ θ p t) x = 0 := by
  have hpx : (p : ℂ) * x ∈ Λ.lattice := by
    have := sub_mem (Submodule.smul_mem Λ.lattice (p : ℤ) h) ht
    simpa [zsmul_eq_mul, mul_add] using this
  have h1 : meromorphicOrderAt (fun w => Λ.weierstrassP (w + t)) x = -2 :=
    (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := Λ.weierstrassP) (c := t)).trans
      (Λ.order_weierstrassP _ h)
  have hA := analyticAtGtMul_4 (p := p) hθ x
  have hd : deriv (fun w => θ (p * w)) x ≠ 0 := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (by exact_mod_cast hp) (hθ.simple _ hpx)
  have h2 : analyticOrderAt (fun w => θ (p * w)) x = 1 :=
    hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hθ.zero_iff _).2 hpx) hd
  have hMeasurableConstIdentity : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  rw [show weierstrassPInProof_11 Λ θ p t =
    (fun w => Λ.weierstrassP (w + t)) * (fun w => θ (p * w)) ^ 2 from rfl,
    meromorphicOrderAt_mul hMeasurableConstIdentity (hA.meromorphicAt.pow 2), meromorphicOrderAt_pow hA.meromorphicAt,
    hA.meromorphicOrderAt_eq, h2, h1]
  rfl

theorem meromorphicOrderAtNonneg_2 {t : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : 0 ≤ meromorphicOrderAt (weierstrassPInProof_11 Λ θ p t) x := by
  by_cases h : x + t ∈ Λ.lattice
  · rw [meromorphicOrderAtEqZero hθ hp ht h]
  · rw [(analyticAtWeierstrassP hθ h).meromorphicOrderAt_eq]
    cases analyticOrderAt (weierstrassPInProof_11 Λ θ p t) x <;> simp

theorem analyticAtTerm {t : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : AnalyticAt ℂ (term Λ θ p t) x := by
  have N := meromorphicNFOn_toMeromorphicNFOn (weierstrassPInProof_11 Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (meromorphicOnWeierstrassP hθ t) (Set.mem_univ x)]
  exact meromorphicOrderAtNonneg_2 hθ hp ht x

theorem differentiableTerm {t : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    Differentiable ℂ (term Λ θ p t) := fun x => (analyticAtTerm hθ hp ht x).differentiableAt

theorem inlEqMonomial {t x : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (h : x + t ∉ Λ.lattice) :
    term Λ θ p t x = Λ.weierstrassP (x + t) * θ (p * x) ^ 2 := by
  change toMeromorphicNFOn (weierstrassPInProof_11 Λ θ p t) Set.univ x = _
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOnWeierstrassP hθ t) (Set.mem_univ x),
    toMeromorphicNFAt_eq_self.2 (analyticAtWeierstrassP hθ h).meromorphicNFAt]
  rfl

theorem termNeZero_2 {t x : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : term Λ θ p t x ≠ 0 := by
  have N := meromorphicNFOn_toMeromorphicNFOn (weierstrassPInProof_11 Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_eq_zero_iff.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (meromorphicOnWeierstrassP hθ t) (Set.mem_univ x)]
  exact meromorphicOrderAtEqZero hθ hp ht h

theorem termEqZero_2 {t x : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hx : (p : ℂ) * x ∈ Λ.lattice)
    (h : x + t ∉ Λ.lattice) : term Λ θ p t x = 0 := by
  rw [inlEqMonomial hθ h, (hθ.zero_iff _).2 hx]
  ring

theorem symEqTerm {t t' δ : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (ht' : (p : ℂ) * t' ∈ Λ.lattice) (hδ : (p : ℂ) * δ ∈ Λ.lattice) (httImpl : t + δ - t' ∈ Λ.lattice)
    (w : ℂ) : term Λ θ p t (w + δ) =
      Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w := by
  have hc := (differentiableTerm hθ hp ht).continuous
  have hc' := (differentiableTerm hθ hp ht').continuous
  refine congrFun (uEqV_13 (Λ := Λ) (u := fun w => term Λ θ p t (w + δ))
    (v := fun w => Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w)
    (hc.comp (continuous_id.add continuous_const)) (by fun_prop) t' fun w hw => ?_) w
  have hw' : w + δ + t ∉ Λ.lattice := by
    intro hm
    apply hw
    have := sub_mem hm httImpl
    rwa [show w + δ + t - (t + δ - t') = w + t' by ring] at this
  rw [inlEqMonomial hθ hw', inlEqMonomial hθ hw]
  obtain ⟨s, hs⟩ := hθ.period _ hδ
  have hP : Λ.weierstrassP (w + δ + t) = Λ.weierstrassP (w + t') := by
    rw [show w + δ + t = w + t' + ((⟨t + δ - t', httImpl⟩ : Λ.lattice) : ℂ) by simp; ring,
      Λ.weierstrassP_add_coe]
  have hs2Impl : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  rw [hP, show (p : ℂ) * (w + δ) = p * w + p * δ by ring, hs, mul_pow, mul_pow, hs2Impl,
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem termInProof_6 {t : ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    WittVectorMvPolynomialCondition Λ η (p ^ 2) (term Λ θ p t) := by
  refine ⟨differentiableTerm hθ hp ht, fun ω hω z => ?_⟩
  have hLatticeEqBy_5 : (p : ℂ) * ω ∈ Λ.lattice := by
    simpa [zsmul_eq_mul] using Submodule.smul_mem Λ.lattice (p : ℤ) hω
  rw [symEqTerm hθ hp ht ht hLatticeEqBy_5 (by simpa using hω) z]
  have hη : η (p * ω) = p * η ω := by
    rw [show (p : ℂ) * ω = (p : ℝ) • ω by simp [Complex.real_smul], map_smul, Complex.real_smul]
    simp
  rw [hη]
  push_cast
  ring_nf

def submoduleInProof_209 (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) [NeZero p] (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * (term Λ θ p (elimCexp Λ (m 0)) (z 0) * term Λ θ p (elimCexp Λ (m 1)) (z 1))

variable [NeZero p]

theorem submoduleMemPow_4 (hθ : AddSubmonoidModelCondition Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    submoduleInProof_209 Λ θ p c ∈ specialisesLeLogHeight Λ η (p ^ 2) := by
  have e : submoduleInProof_209 Λ θ p c = ∑ m, c m • fun z : Fin 2 → ℂ =>
      term Λ θ p (elimCexp Λ (m 0)) (z 0) * term Λ θ p (elimCexp Λ (m 1)) (z 1) := by
    funext z; simp [submoduleInProof_209, Finset.sum_apply]
  have hp := NeZero.ne p
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, termInProof_6 hθ hp (elimCexpMemLattice_4 hp _),
      termInProof_6 hθ hp (elimCexpMemLattice_4 hp _), rfl⟩)

theorem termEqZero (hθ : AddSubmonoidModelCondition Λ η θ) {g g' : Fin 2 → ZMod p} (h : g ≠ g') :
    term Λ θ p (elimCexp Λ g) (-elimCexp Λ g') = 0 := by
  refine termEqZero_2 hθ ?_ fun hm => h (aEqB_148 (Λ := Λ) ?_)
  · simpa [mul_neg] using neg_mem (elimCexpMemLattice_4 (Λ := Λ) (NeZero.ne p) g')
  · rwa [neg_add_eq_sub] at hm

theorem termNeZero (hθ : AddSubmonoidModelCondition Λ η θ) (g : Fin 2 → ZMod p) :
    term Λ θ p (elimCexp Λ g) (-elimCexp Λ g) ≠ 0 :=
  termNeZero_2 hθ (NeZero.ne p) (elimCexpMemLattice_4 (NeZero.ne p) g)
    (by rw [neg_add_cancel]; exact zero_mem _)

theorem submoduleNeZero_8 (hθ : AddSubmonoidModelCondition Λ η θ) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : c ≠ 0) :
    submoduleInProof_209 Λ θ p c ≠ 0 := by
  obtain ⟨m', hm'⟩ := Function.ne_iff.1 hc
  intro hf
  have hvalImpl : submoduleInProof_209 Λ θ p c ![-elimCexp Λ (m' 0), -elimCexp Λ (m' 1)] =
      c m' * (term Λ θ p (elimCexp Λ (m' 0)) (-elimCexp Λ (m' 0)) *
        term Λ θ p (elimCexp Λ (m' 1)) (-elimCexp Λ (m' 1))) := by
    rw [submoduleInProof_209, Finset.sum_eq_single m']
    · rfl
    · intro m _ hm
      have : m 0 ≠ m' 0 ∨ m 1 ≠ m' 1 := by
        by_contra hcon
        push Not at hcon
        apply hm
        funext i
        fin_cases i
        exacts [hcon.1, hcon.2]
      rcases this with h | h
      · simp [termEqZero hθ h]
      · simp [termEqZero hθ h]
    · simp
  rw [hf] at hvalImpl
  exact mul_ne_zero hm' (mul_ne_zero (termNeZero hθ _) (termNeZero hθ _)) hvalImpl.symm

theorem addSubgroupSubmodule_3 (hθ : AddSubmonoidModelCondition Λ η θ) {A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))}
    {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hA : ∀ a ∈ A, ∀ m, c (m + a) = c m) :
    CorollariesCondition_299 (addSubgroupInProof_3 Λ A) (submoduleInProof_209 Λ θ p c) := by
  rintro γ ⟨a, ha, hγ⟩
  have hp := NeZero.ne p
  have hLatticeIdentity_3 : ∀ i, (p : ℂ) * γ i ∈ Λ.lattice := fun i => by
    have := add_mem (Submodule.smul_mem Λ.lattice (p : ℤ) (hγ i)) (elimCexpMemLattice_4 hp (a i))
    simpa [zsmul_eq_mul, mul_sub] using this
  have hshift : ∀ i g w, term Λ θ p (elimCexp Λ g) (w + γ i) =
      Complex.exp (η (p * γ i) * (2 * (p * w) + p * γ i)) * term Λ θ p (elimCexp Λ (g + a i)) w := by
    intro i g w
    refine symEqTerm hθ hp (elimCexpMemLattice_4 hp _) (elimCexpMemLattice_4 hp _) (hLatticeIdentity_3 i) ?_ w
    have := add_mem (hγ i) (elimCexpMemLattice (Λ := Λ) g (a i))
    convert this using 1
    ring
  refine ⟨fun z => Complex.exp (η (p * γ 0) * (2 * (p * z 0) + p * γ 0)) *
    Complex.exp (η (p * γ 1) * (2 * (p * z 1) + p * γ 1)), ?_, fun z => ⟨mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _), ?_⟩⟩
  · show AnalyticOnNhd ℂ _ Set.univ
    intro x _
    have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun z : Fin 2 → ℂ => z i) x := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt x
    have he : ∀ i : Fin 2, AnalyticAt ℂ
        (fun z : Fin 2 → ℂ => Complex.exp (η (p * γ i) * (2 * (p * z i) + p * γ i))) x := fun i =>
      (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.mul (hc i))).add analyticAt_const)).cexp
    exact (he 0).mul (he 1)
  · set φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun m =>
      term Λ θ p (elimCexp Λ (m 0)) (z 0) * term Λ θ p (elimCexp Λ (m 1)) (z 1) with hφ
    have hsum : ∑ m, c m * φ (m + a) = ∑ m, c m * φ m := by
      calc _ = ∑ m, c (m + a) * φ (m + a) := Finset.sum_congr rfl fun m _ => by rw [hA a ha m]
        _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun m => c m * φ m)
    have e : submoduleInProof_209 Λ θ p c z = ∑ m, c m * φ m := rfl
    rw [e, ← hsum, Finset.mul_sum, submoduleInProof_209]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.add_apply, Pi.add_apply, hshift 0 (m 0), hshift 1 (m 1), hφ]
    show _ = _ * (c m * (term Λ θ p (elimCexp Λ (m 0 + a 0)) (z 0) *
      term Λ θ p (elimCexp Λ (m 1 + a 1)) (z 1)))
    ring

theorem submoduleEqPow_5 (hθ : AddSubmonoidModelCondition Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) {z : Fin 2 → ℂ}
    (hz : ∀ i (g : Fin 2 → ZMod p), z i + elimCexp Λ g ∉ Λ.lattice) :
    submoduleInProof_209 Λ θ p c z = hermiteInProof_3 Λ c z * (θ (p * z 0) ^ 2 * θ (p * z 1) ^ 2) := by
  rw [submoduleInProof_209, hermiteInProof_3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inlEqMonomial hθ (hz 0 _), inlEqMonomial hθ (hz 1 _), Fin.prod_univ_two]
  ring

theorem iteratedDerivEqZero (hθ : AddSubmonoidModelCondition Λ η θ) (hodd : p % 2 = 1) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {T : ℕ} (matrixInProof_954 : ∀ v, ∀ k < T, iteratedDerivInProof Λ c v k = 0) (v : Fin 2 → ℂ) (k : ℕ) (hk : k < T) :
    iteratedDeriv k (fun t : ℂ => submoduleInProof_209 Λ θ p c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0 := by
  set h₀ : Fin 2 → ℂ := ![Λ.ω₁ / 2, Λ.ω₂ / 2] with hh₀
  have hAnalyticAtIdentity_24 : ∀ i, AnalyticAt ℂ (fun t : ℂ => (h₀ + t • v) i) 0 := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hnot : ∀ i (g : Fin 2 → ZMod p), (h₀ + (0 : ℂ) • v) i + elimCexp Λ g ∉ Λ.lattice := by
    intro i g
    simpa [hh₀] using elimCexpNotMemLattice_4 (Λ := Λ) hodd g i
  have valuationAlgebraMap_5 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i (g : Fin 2 → ZMod p),
      (h₀ + t • v) i + elimCexp Λ g ∉ Λ.lattice := by
    simp only [eventually_all]
    intro i g
    have hc : Continuous fun t : ℂ => (h₀ + t • v) i + elimCexp Λ g := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Λ.isClosed_lattice.isOpen_compl.mem_nhds (hnot i g))
  set S : ℂ → ℂ := fun t => hermiteInProof_3 Λ c (h₀ + t • v) with consInProof_35
  set Θ : ℂ → ℂ := fun t => θ (p * (h₀ + t • v) 0) ^ 2 * θ (p * (h₀ + t • v) 1) ^ 2 with wittVectorDerivation
  have heq : (fun t : ℂ => submoduleInProof_209 Λ θ p c (h₀ + t • v)) =ᶠ[𝓝 0] S * Θ := by
    filter_upwards [valuationAlgebraMap_5] with t ht
    exact submoduleEqPow_5 hθ c ht
  have hP : ∀ i (g : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun t : ℂ => Λ.weierstrassP ((h₀ + t • v) i + elimCexp Λ g)) 0 := fun i g =>
    (Λ.analyticOnNhd_weierstrassP _ (hnot i g)).comp (f := fun t : ℂ => (h₀ + t • v) i + elimCexp Λ g)
      ((hAnalyticAtIdentity_24 i).add analyticAt_const)
  have hS : AnalyticAt ℂ S 0 :=
    Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hP i (m i))
  have hT : ∀ i, AnalyticAt ℂ (fun t : ℂ => θ (p * (h₀ + t • v) i)) 0 := fun i =>
    (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul (hAnalyticAtIdentity_24 i))
  have hΘ : AnalyticAt ℂ Θ 0 := ((hT 0).pow 2).mul ((hT 1).pow 2)
  have hordImpl : (T : ℕ∞) ≤ analyticOrderAt S 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hS).2 fun i hi => matrixInProof_954 v i hi
  have hValuationIdentityIdentity : (T : ℕ∞) ≤ analyticOrderAt (S * Θ) 0 := by
    rw [analyticOrderAt_mul hS hΘ]
    exact hordImpl.trans le_self_add
  rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hS.mul hΘ)).1 hValuationIdentityIdentity k hk

end Corollaries.EllipticTranscendence.PeriodPairPrimeCondition_3

namespace Corollaries.EllipticTranscendence
open PeriodPairPrimeCondition_3

theorem oddIffOut : PeriodPairPrimeCondition_3 := by
  intro Λ η θ hθ p _ A c T hp hc hA matrixInProof_954
  have hodd : p % 2 = 1 := Nat.odd_iff.1 ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  exact ⟨submoduleInProof_209 Λ θ p c, submoduleMemPow_4 hθ c, submoduleNeZero_8 hθ hc, addSubgroupSubmodule_3 hθ hA,
    fun v k hk => iteratedDerivEqZero hθ hodd matrixInProof_954 v k hk⟩

end Corollaries.EllipticTranscendence
