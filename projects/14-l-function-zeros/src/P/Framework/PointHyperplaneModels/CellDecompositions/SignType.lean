module

public import P.Framework.PointHyperplaneModels.CellDecompositions.EtaleCoordinates

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

def normLePow (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem icc_7 {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (normLePow Q θ ∩ Set.Icc a b).Finite := by
  refine ((Finset.Icc ⌊Q * a + θ⌋ ⌈Q * b + θ⌉).finite_toSet.image
    fun v : ℤ => ((v : ℝ) - θ) / Q).subset
    fun t ⟨⟨v, hvImpl⟩, ha, hb⟩ => ⟨v, ?_, by rw [div_eq_iff hQ.ne']; linarith⟩
  simp only [Finset.coe_Icc, Set.mem_Icc, Int.floor_le_iff, Int.le_ceil_iff]
  constructor <;> nlinarith

theorem stepBoundInProof_38 (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have lim := tendsto_finsetSum G fun t _ => ((L2Filtration.tendstoGtStep y t).comp
    (tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_sub_left t).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun δ hδ =>
        show t - δ < t by linarith [Set.mem_Ioi.1 hδ]⟩)).sub_const (val (y.step t))
  simp only [sub_self, Finset.sum_const_zero] at lim
  obtain ⟨δ, ⟨h₁, h₂⟩, h₃⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))).and
    (lim.eventually (ge_mem_nhds hη))).exists
  exact ⟨δ, h₁, h₂, h₃⟩

theorem SubalgebraEndIdemSupportIdentityData_3.sumBound_112 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [F.emptyEqBot_3, CompleteRankLattice.val_bot]
  | insert a s ha ih =>
    have e : {k | ∃ t ∈ insert a s, k ∈ A t} = A a ∪ {k | ∃ t ∈ s, k ∈ A t} := by ext k; simp
    rw [Finset.sum_insert ha, e]
    exact (F.unionLeAdd _ _).trans (add_le_add le_rfl ih)

def EtaleCoordinates.finitePlaceEqFinrank {e : BinaryForms.TopIntSmulSubData M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : EtaleCoordinates e α α' ϱ Γ I)
    (Γ₀ : Set ℝ) (δ : ℝ) : Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem asIdealIdentity (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ}
    (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (e : BinaryForms.TopIntSmulSubData M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : EtaleCoordinates e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.finitePlaceEqFinrank Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hδ₁, hsum⟩ := stepBoundInProof_38 (α.truncate ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => ?_⟩
  refine le_trans (RealValuedLattice.strictMonotoneLe (SubalgebraEndIdemSupportIdentityData_3.stepIffWIdentityLe ?_)) ((C.sumBound_112 h₀.toFinset
    fun t => {l | t - δ ≤ C.a l} ∩ {l | t ≤ C.a l}ᶜ).trans
      (le_trans (Finset.sum_le_sum fun t ht => ?_) hsum))
  · rintro k ⟨t, ht, h₁, h₂⟩
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [(C.invMulCancelMulInvCancMem k).1], by linarith [(C.invMulCancelMulInvCancMem k).2]⟩,
      h₁, not_le.2 h₂⟩
  rw [C.interEqSub (A := {l | t - δ ≤ C.a l}) (B := {l | t ≤ C.a l}) fun l (hl : t ≤ C.a l) =>
    show t - δ ≤ C.a l by linarith, C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
  linarith [RealValuedLattice.strictMonotoneLe (C.le (t - δ))]

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α')
theorem powStrictBound_2 (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j :=
  pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j

theorem supportMonomialEqStep_2 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (supportMonomial_3 p h j θ ϱ).z.step u = (α.truncate ϱ).step ((u - θ) / p ^ j) := by
  have hp := powStrictBound_2 p j
  have e : ⌈(u : ℝ) - θ⌉ = u := Int.ceil_eq_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have key : ∀ m : ℤ, ((u : ℝ) - θ ≤ m ↔ (u : ℝ) ≤ m) := fun m => by
    rw [← Int.ceil_le, e, Int.cast_le]
  have c₁ := key (-(ϱ * p ^ j : ℕ))
  have c₂ := key (ϱ * p ^ j : ℕ)
  push_cast at c₁ c₂
  rw [supportMonomialEqZIdentity, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, L2Filtration.stepIdentity, L2Filtration.natAbsEqStep,
    L2Filtration.stepBoundInProof (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  simp only [zero_add, one_mul, sub_zero, div_one, Int.ceil_intCast, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_mul, Nat.cast_mul, Nat.cast_pow, div_le_iff₀ hp, neg_mul, c₁, c₂]

namespace EtaleCoordinates
variable {e : BinaryForms.TopIntSmulSubData M} {ϱ : ℕ} {Γ : Set ℝ} (C : EtaleCoordinates e α α' ϱ Γ I)
theorem inlConditionGtPow (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : normLePow (p ^ j) θ ⊆ Γ) :
    C.InlCondition (supportMonomial_3 p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := powStrictBound_2 p j
  refine C.toSubalgebraEndIdemSupportIdentityData_3.inlCondition_5 (fun n => ?_) fun b A =>
    C.intermediateFieldAlgebraicNumbers _ (supportMonomial_15 h j θ ϱ e.topInProof h₁ h₂).2 (supportMonomial_6 h j θ ϱ).2 b A
  have hs : ((n : ℝ) - θ) / p ^ j ∈ Γ := hΓ ⟨n, by field_simp; ring⟩
  rw [supportMonomialEqStep_2 h j hθ ϱ n, ← C.good _ hs]
  congr 1; ext k
  simp only [Set.mem_ofPred_eq, Int.le_floor, div_le_iff₀ hp]
  constructor <;> intro <;> linarith

theorem comapBoundZeroLeOneLe {S : M.Sub Unit} (hS : L2Filtration.PairingsCancelAt e.z e.z' S) : C.finrankIdentityLowRange C.m S :=
  fun n w hw => iffSubSubalgebraEnd.1 (iffSubEnd.2 (C.comapBound n S hS)) w hw

theorem inlConditionGt {c : BinaryForms.TopIntSmulSubData M} {cs : ℤ → BinaryForms.TopIntSmulSubData M} (hc : SupportMonomialComapBoundStepStep e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.InlCondition (cs (C.m k)) (f (C.m k))) : C.InlCondition c fun k => f (C.m k) k := fun a => by
  constructor
  · refine C.sIdentity_37 (C.comapBoundZeroLeOneLe (hc.comapBound.1 a)) (A := fun n => {k | a ≤ f n k}) fun k => ?_
    rw [C.iteratedPreimageEqStep k, (hc.eq (C.m k) a).1, ((hf k) a).1]
  · refine C.sIdentity_37 (C.comapBoundZeroLeOneLe (hc.comapBound.2 a)) (A := fun n => {k | a ≤ -f n k}) fun k => ?_
    rw [C.iteratedPreimageEqStep k, (hc.eq (C.m k) a).2, ((hf k) a).2]

end EtaleCoordinates

def signType (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem addEqFract (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  have e : (r : ℝ) * b + θ = ((r * ⌊b⌋ : ℤ) : ℝ) + (r * Int.fract b + θ) := by
    rw [← Int.self_sub_floor]; push_cast; ring
  rw [e, Int.floor_intCast_add]

theorem signTypeNonneg {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) :
    0 ≤ signType r θ b ∧ signType r θ b < r := by
  have := Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)
  unfold signType; omega

theorem addEqSignType_3 {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) :
    ⌊r * b + θ⌋ = r * ⌊b⌋ + signType r θ b := by
  rw [addEqFract, signType,
    min_eq_left (Int.le_sub_one_of_lt (Int.floor_lt.2 (by exact_mod_cast h)))]

theorem addEqSignType_2 {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + signType r 0 b :=
  addEqSignType_3 (by simpa using mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))

theorem fractEqV {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : signType r θ b < signType r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : signType r θ b = ⌊(r : ℝ) * Int.fract b + θ⌋ := by
    have := min_le_right ⌊(r : ℝ) * Int.fract b' + θ⌋ (r - 1); unfold signType at *; omega
  have h₂ : ((signType r θ b + 1 : ℤ) : ℝ) ≤ r * Int.fract b' + θ :=
    (Int.cast_le.2 (h.trans_le (min_le_left _ _))).trans (Int.floor_le _)
  refine ⟨(signType r θ b + 1 - θ) / r, ?_, ?_, signType r θ b + 1, ?_⟩
  · rw [lt_div_iff₀ hr', h₁]; linarith [Int.lt_floor_add_one ((r : ℝ) * Int.fract b + θ)]
  · rw [div_le_iff₀ hr']; push_cast at h₂; linarith
  · field_simp; push_cast; ring

theorem fractBound {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : signType r θ b' ≤ signType r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : (signType r θ b : ℝ) ≤ r * Int.fract b + θ :=
    (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
  have h₂ : (r : ℝ) * Int.fract b' + θ - 2 < signType r θ b' := by
    rcases min_cases ⌊(r : ℝ) * Int.fract b' + θ⌋ ((r : ℤ) - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [signType, e]
    · linarith [Int.sub_one_lt_floor ((r : ℝ) * Int.fract b' + θ)]
    · push_cast; linarith [mul_lt_mul_of_pos_left (Int.fract_lt_one b') hr', hθ.2]
  refine le_of_mul_le_mul_left ?_ hr'
  rw [mul_sub, mul_div_cancel₀ _ hr'.ne']
  linarith [(Int.cast_le (R := ℝ)).2 h]

namespace EtaleCoordinates
variable {e : BinaryForms.TopIntSmulSubData M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : EtaleCoordinates e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem kMembership_8 (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.finitePlaceEqFinrank Γ₀ δ := by
  have hN₀ : (0 : ℝ) < N := by linarith
  have e := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hN₀]
    nlinarith [mul_nonneg hδ (sub_nonneg.2 hN)]
  · rw [lt_div_iff₀ hN₀]; linarith

theorem signTypeIdentity_4 (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (hIcoMembership : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, normLePow (N * r) (θ (C.m k)) ⊆ Γ₀)
    (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.finitePlaceEqFinrank Γ₀ δ, ∀ l, C.m l = C.m k →
      signType r' (θ' (C.m l)) (N * C.a l) ≤ signType r' (θ' (C.m k)) (N * C.a k) →
      signType r (θ (C.m l)) (N * C.a l) ≤ signType r (θ (C.m k)) (N * C.a k) := by
  intro k hk l hl h'
  rw [hl] at h' ⊢
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨s, hs₁, hs₂, v, hvImpl⟩ := fractEqV hr hlt
  have hN₀ : N ≠ 0 := by linarith
  refine hk (C.kMembership_8 hN (le_trans (by positivity) hδ) hs₁
    (by linarith [fractBound hr' (hIcoMembership (C.m k)) h']) (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩))
  push_cast; rw [← hvImpl]; field_simp; ring

theorem addEqSignType (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hΓ : normLePow N 0 ⊆ Γ₀) (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.finitePlaceEqFinrank Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + signType r θ (N * C.a k) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hN₀ : N ≠ 0 := by linarith
  refine addEqSignType_3 (not_le.1 fun h' => hk (C.kMembership_8 hN (le_trans (by positivity) hδ)
    (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)))
  · nlinarith [hθ.2, mul_div_cancel₀ (2 : ℝ) hr₀.ne']
  · push_cast; field_simp; ring

theorem powBoundInProof_187 (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  obtain ⟨m₁, m₂⟩ := C.invMulCancelMulInvCancMem k; have hp := powStrictBound_2 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast <;> nlinarith

theorem inlConditionGtSignType (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α') (f i : ℕ)
    (hΓ : normLePow (p ^ (f + i)) 0 ⊆ Γ) : C.InlCondition (supportMonomial_3 p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + signType (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.inlConditionGtPow h h₁ h₂ (f + i) (Set.left_mem_Ico.2 (one_pos (α := ℝ))) hΓ using 2 with k
  rw [← addEqSignType_2 (pow_pos (Fact.out : p.Prime).pos i)]; push_cast; ring_nf

end EtaleCoordinates
theorem powGe_3 (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) :
    ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge (2 / δ)
  refine ⟨i₀, fun i hi => ?_⟩
  have : (i₀ : ℝ) < (p ^ i : ℕ) := by
    exact_mod_cast hi.trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [div_le_iff₀ hδ] at hi₀
  rw [div_le_iff₀ (by linarith [i₀.cast_nonneg (α := ℝ)])]; nlinarith

theorem powInclusion (p f i : ℕ) : normLePow (p ^ f) 0 ⊆ normLePow (p ^ (f + i)) 0 := by
  rintro t ⟨v, hvImpl⟩
  exact ⟨p ^ i * v, by push_cast; rw [← hvImpl, pow_add]; ring⟩

end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
