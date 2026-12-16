module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.RpowSumBoolTheory
variable {S C R ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
theorem expBound_14 {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} (hu : TendstoIdealMembershipCondition 𝒰 u) (c : ι → C) :
    ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i) : 0 ≤ (u (c i) σ).idealMembership := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).idealMembership, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (Set.finite_range _).bddAbove l).trans
    (single_le_sum (f := fun i => (u (c i) σ).idealMembership) (fun j _ => h0 σ j) (mem_univ i))

omit [∀ σ, Fintype (𝒜 σ)] in
theorem tendstoBound_14 {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} (hu : TendstoIdealMembershipCondition 𝒰 u)
    (ht : TendstoIdealMembershipCondition 𝒰 t) (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, hρ, h0, h⟩ := expBound_14 hu c
  obtain ⟨ρ', hLamBound_4, h0Impl, h'⟩ := expBound_14 ht r
  exact ⟨fun σ => ρ σ + ρ' σ, by simpa using hρ.add hLamBound_4, fun σ => add_nonneg (h0 σ) (h0Impl σ),
    fun σ i l => (h σ i l).trans (le_add_of_nonneg_right (h0Impl σ)),
    fun σ k l => (h' σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩

theorem tendstoGtExp {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0))
    (c : ℝ) : Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul ((Real.continuous_exp.tendsto _).comp
    (((h.const_mul Real.pi).mul_const c).div_const s))

theorem tendstoGtAdd_2 (hs : 0 < s) {P : S → kroneckerMapTraceEnd} {x : ℝ}
    (hP : Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x)) {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0))
    (h0 : ∀ σ, 0 ≤ ρ σ) : Tendsto (fun σ => (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hg : Tendsto (fun σ => s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    rw [← div_self hs.ne']
    exact tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add (h.const_mul 4)) hs.ne'
  simpa using (hP.rpow hg (.inr one_pos)).congr fun σ =>
    (kroneckerMapTraceEnd.powIdentity_34 F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ))

def dataAt (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : kroneckerMapTraceEnd :=
  adjoinIdentity s (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def subfieldInProof_3 (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ => (dataAt s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

theorem dataAtLeB (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (evalEqZero s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(dataAt s u t b a m σ).ex F s| ≤ B := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := tendstoBound_14 hu ht (fun i => (a i).c) fun k => (b k).c
  choose B hB using hb
  have h2 : 0 < 2 * s := by positivity
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) *
    B (a i).c (b k).c ^ (s / (2 * s))) ^ 2, ?_⟩
  filter_upwards [hρ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < s / 4)),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hB
  have e := adjoinIdentityLeSum F (G := 2 * s) (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (fun k l => hd' σ k l)
    (fun i l => hd σ i l) (by linarith) h2
  rw [abs_of_nonneg (kroneckerMapTraceEnd.valueNonneg_16 ..), kroneckerMapTraceEnd.powIdentity_34 F h2 hs,
    mul_div_cancel_right₀ _ hs.ne', Real.rpow_two]
  refine pow_le_pow_left₀ (kroneckerMapTraceEnd.valueNonneg_16 ..)
    (e.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) 2
  rw [expIdentity_42, kroneckerMapTraceEnd.powIdentity_34 F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (kroneckerMapTraceEnd.valueNonneg_16 ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem zXCondition_13 (e : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ}
    (hx : x ≤ x') : ((e c σ).up x).ZXCondition ((e c' σ).up x') := by
  subst h
  exact mvPolynomialMatrix.Loc.evalDistinct ((mvPolynomialMatrix.Loc.reflImpl _).up hx) fun l => .inr ⟨l, rfl⟩

private theorem addIdentity_22 {A : Type} (e : mvPolynomialMatrix A) (x y : ℝ) : (e.up x).up y = e.up (x + y) := by
  simp only [mvPolynomialMatrix.up, add_assoc]

variable [𝒰.NeBot]

theorem subfieldInProof_3.scalarColumnImage (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) {a' : ι' → Tag C} {q : Matrix ι ι' ℚ}
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : subfieldInProof_3 F 𝒰 s u t b a m x)
    (h' : subfieldInProof_3 F 𝒰 s u t b a' (m * q) y) : y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := expBound_14 hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendstoGtExp h hρ _) fun σ => adjoinIdentityBound_2 F _ _ _ m q
    (fun i i' hi => zXCondition_13 u σ (hq i i' hi).1 (mul_le_mul_of_nonneg_left (hq i i' hi).2 hs.le))
    (h0 σ) (fun i l => hd σ i l) hs

theorem subfieldInProof_3.row (hs : 0 < s) (ht : TendstoIdealMembershipCondition 𝒰 t) {b' : κ' → Tag R} {p : Matrix κ' κ ℚ}
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h : subfieldInProof_3 F 𝒰 s u t b a m x)
    (h' : subfieldInProof_3 F 𝒰 s u t b' a (p * m) y) : y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := expBound_14 ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendstoGtExp h hρ _) fun σ => adjoinIdentityBound_6 F _ _ _ m p
    (fun k' k hk => zXCondition_13 t σ (hp k' k hk).1.symm
      (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k hk).2 hs.le))) (h0 σ) (fun k l => hd σ k l) hs

theorem subfieldInProof_3.add (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t) (h : subfieldInProof_3 F 𝒰 s u t b a m x)
    (h' : subfieldInProof_3 F 𝒰 s u t b a m' y) (h'' : subfieldInProof_3 F 𝒰 s u t b a (m + m') z) : z ≤ x + y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := tendstoBound_14 hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendstoGtAdd_2 F hs h'' hρ h0)
    ((tendstoGtAdd_2 F hs h hρ h0).add (tendstoGtAdd_2 F hs h' hρ h0)) fun σ => ?_
  have := adjoinIdentityBound_3 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le (fun j : Bool => cond j m m') (h0 σ)
    (fun k l => hd' σ k l) (fun i l => hd σ i l) le_rfl (by linarith [h0 σ])
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at this
  exact this

theorem subfieldInProof_3.differentialEqAevalAeval (hs : 0 < s) (ρ : κ → Bool) (γ : ι → Bool) (hm : ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h : subfieldInProof_3 F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h' : subfieldInProof_3 F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y)
    (h'' : subfieldInProof_3 F 𝒰 s u t b a m z) : x + y ≤ z :=
  le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => by
    have := adjoinIdentityBound_8 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m ρ γ hm hs
    rw [Fintype.sum_bool] at this
    exact this

theorem subfieldInProof_3.addLeSubmodule (hs : 0 < s) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ)
    (hm : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (h : subfieldInProof_3 F 𝒰 s u t b a (fun k i => if ρ k + γ i = e then m k i else 0) x)
    (h' : subfieldInProof_3 F 𝒰 s u t b a m y) : x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => adjoinIdentityBound_7 F _ _ m ρ γ e hm hs

theorem subfieldInProof_3.shift (hs : 0 < s) (c d : ℝ) (h : subfieldInProof_3 F 𝒰 s u t b a m x)
    (h' : subfieldInProof_3 F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = Real.exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  simp only [dataAt, Function.comp_apply, Tag.up, mul_add, neg_add, ← addIdentity_22]
  rw [adjoinIdentityEqExp]
  congr 2
  rw [eq_div_iff hs.ne']
  ring

open Classical in
private def selImpl (f : ι → ι') : Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0

omit [Fintype ι] [Fintype ι'] in
private theorem notNotIteEqRightEq {f : ι → ι'} {i i'} (h : selImpl f i i' ≠ 0) : f i = i' := by
  by_contra hf
  simp [selImpl, hf] at h

omit [Fintype ι] [Fintype ι'] in
private theorem selIdentity_7 [DecidableEq ι'] (f : ι → ι') (i i') :
    selImpl f i i' = if f i = i' then 1 else 0 := by
  unfold selImpl; congr

theorem existsTagMatrix (hs : 0 < s) (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      subfieldInProof_3 F 𝒰 s u t b a m (N b a m)) : ∃ r : CardMonoCondition C R, TagMatrixCondition_3 F 𝒰 s u t r ∧ r.LocSubmoduleCondition_2 := by
  classical
  have lim {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag R} {a : ι → Tag C}
      {m m' : Matrix κ ι ℚ} (h : m' = m) : subfieldInProof_3 F 𝒰 s u t b a m (N b a m') := h ▸ hN b a m'
  have corner {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (f : κ → κ')
      (e : ι → ι') (b : κ' → Tag R) (a : ι' → Tag C) (m : Matrix κ ι ℚ) (M : Matrix κ' ι' ℚ)
      (h1 : (selImpl f).transpose * m * selImpl e = M) (h2 : selImpl f * M * (selImpl e).transpose = m) :
      N b a M = N (b ∘ f) (a ∘ e) m := by
    refine le_antisymm ?_ ?_
    · rw [← h1]
      exact_mod_cast (((hN b _ _).scalarColumnImage hs hu (a' := a) (q := selImpl e) fun i j h =>
        notNotIteEqRightEq h ▸ le_rfl) (hN _ _ _)).trans ((hN (b ∘ f) (a ∘ e) m).row hs ht
        (p := (selImpl f).transpose) (fun j k h => notNotIteEqRightEq (f := f) h ▸ le_rfl) (hN b _ _))
    · rw [← h2]
      exact_mod_cast (((hN _ a _).scalarColumnImage hs hu (a' := a ∘ e) (q := (selImpl e).transpose) fun i j h =>
        notNotIteEqRightEq (f := e) h ▸ le_rfl) (hN _ _ _)).trans ((hN b a M).row hs ht (p := selImpl f)
        (fun k j h => notNotIteEqRightEq h ▸ le_rfl) (hN (b ∘ f) _ _))
  have cardLeMinpoly {C : Type} : Tag.up (C := C) 0 = id := funext fun x => by simp [Tag.up]
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q hq => ?_, fun b b' a m p hp => ?_,
    fun b b' a a' m m' w => ?_⟩, hN, ⟨fun b a m c => ?_, fun b a m c => ?_⟩⟩
  · exact_mod_cast tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun σ => (adjoinIdentityEqZero F _ _).symm)
  · exact_mod_cast (hN b a m).scalarColumnImage hs hu hq (hN b a' _)
  · exact_mod_cast (hN b a m).row hs ht hp (hN b' a _)
  · have hX : N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 0) = N b a m :=
      corner Sum.inl Sum.inl _ _ m _ (by ext (k | k) (i | i) <;> simp [selIdentity_7, Matrix.mul_apply])
        (by ext; simp [selIdentity_7, Matrix.mul_apply])
    have hY : N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks 0 0 0 m') = N b' a' m' :=
      corner Sum.inr Sum.inr _ _ m' _
        (by ext (k | k) (i | i) <;> simp [selIdentity_7, Matrix.mul_apply])
        (by ext; simp [selIdentity_7, Matrix.mul_apply])
    have hc := subfieldInProof_3.differentialEqAevalAeval hs Sum.isLeft Sum.isLeft (m := Matrix.fromBlocks m 0 0 m')
      (by rintro (k | k) (i | i) h <;> simp at h ⊢)
      (lim (m' := Matrix.fromBlocks m 0 0 0) (by ext (k | k) (i | i) <;> simp))
      (lim (m' := Matrix.fromBlocks 0 0 0 m') (by ext (k | k) (i | i) <;> simp))
      (hN (Sum.elim b b') (Sum.elim a a') _)
    rw [← hX, ← hY]
    refine ⟨le_antisymm ?_ (by exact_mod_cast hc), le_trans (by exact_mod_cast hc) ?_⟩
    · exact_mod_cast (hN _ _ (Matrix.fromBlocks m 0 0 0)).add hs hu ht
        (hN _ _ (Matrix.fromBlocks 0 0 0 m'))
        (lim (m' := Matrix.fromBlocks m 0 0 m') (by simp [Matrix.fromBlocks_add]))
    · exact_mod_cast subfieldInProof_3.addLeSubmodule hs (Sum.elim 1 0) (Sum.elim 0 1) 1 (m := Matrix.fromBlocks m w 0 m')
        (by rintro (k | k) (i | i) h <;> simp at h ⊢)
        (lim (m' := Matrix.fromBlocks m 0 0 m') (by ext (k | k) (i | i) <;> simp)) (hN _ _ _)
  · simpa using subfieldInProof_3.shift hs c 0 (hN b a m) (by rw [cardLeMinpoly]; exact hN _ _ _)
  · simpa using subfieldInProof_3.shift hs 0 c (hN b a m) (by rw [cardLeMinpoly]; exact hN _ _ _)

end ArithmeticProofFramework.FlatRealization.RpowSumBoolTheory
