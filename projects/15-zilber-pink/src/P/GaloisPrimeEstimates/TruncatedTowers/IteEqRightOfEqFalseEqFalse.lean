module
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc
public import P.GaloisPrimeEstimates.TruncatedTowers.ZModIntermediateField

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace ZeroHomSizeLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry PrimesSubmoduleZModTopData

variable (L : PrimesSubmoduleZModTopData)
theorem unfoldMeasureRealMonoLe_5 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem neZeroInProof_9 (e : ℕ) : NeZero ((L.q₀ : ℕ) ^ e) := ⟨pow_ne_zero _ L.q₀.2.ne_zero⟩

theorem locInProof_32 {m : ℕ} [NeZero m] {Y : MixedSampleSpace → ZMod m} (h : IsUniformLocal Y) : Loc (lieLeNorm Y) :=
  h.1.comp fun z => (z.val : ℤ)

theorem submoduleInProof_275 {Γ : Type} {m : ℕ} {V : MixedSampleSpace → ℤ} {Z : MixedSampleSpace → Γ} (h : IsDeterminedBy V Z) : IsDeterminedBy (submoduleInProof_2 m V) Z :=
  fun ω ω' e => by simp only [submoduleInProof_2, h ω ω' e]

theorem submoduleInProof_248 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : MixedSampleSpace → ℤ} (hV : IsUniformLocal (submoduleInProof_2 m V)) :
    IsUniformLocal (submoduleInProof_2 m' V) := by
  subst h
  exact hV

theorem submoduleEqV_3 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : MixedSampleSpace → ℤ} (hV : lieLeNorm (submoduleInProof_2 m V) = V) :
    lieLeNorm (submoduleInProof_2 m' V) = V := by
  subst h
  exact hV

abbrev RedData : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

def valuationStrictBound_2 (ω : MixedSampleSpace) : (RedData L) := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.unpairPair j ω, L.ZcImpl j ω))

abbrev ZModCarrier_2 (k : ℕ) : Type :=
  (a : {i : Fin L.n // (i : ℕ) < k}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))

abbrev ZModCarrier_3 (k : ℕ) : Type :=
  ((a : {i : Fin L.n // k < (i : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁)

def low (k : ℕ) (ω : MixedSampleSpace) : (ZModCarrier_2 L) k := fun a => L.X a.1 ω

def high (k : ℕ) (ω : MixedSampleSpace) : (ZModCarrier_3 L) k := (fun a => L.X a.1 ω, L.Z ω, L.R ω)

def proj (k : ℕ) (hk : k < L.n) : (RedData L) →+ ZMod (L.submoduleInProof_18 k) × (ZModCarrier_2 L) k × (ZModCarrier_3 L) k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surjectiveProj (k : ℕ) (hk : k < L.n) : Function.Surjective ((proj L) k hk) := by
  rintro ⟨x, pairIdentity, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin L.n => if h : (i : ℕ) < k then pairIdentity ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have hNeInProof : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne hNeInProof, a.2]
  · funext a
    have hNeInProof : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne hNeInProof, h2, a.2]

theorem posGt_2 (k : ℕ) (hk : k < L.n) :
    IsUniformLocal (fun ω => (L.X k ω, (low L) k ω, (high L) k ω)) :=
  L.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype ((proj L) k hk) ((surjectiveProj L) k hk))

theorem indepIffBlank {a : ℕ} (ha : a < L.n) : IsUniformLocal (L.X a) := by
  let f : (RedData L) →+ ZMod (L.submoduleInProof_18 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine L.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype f fun x => ⟨(Function.update (0 : (k : Fin L.n) →
    ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem indepIffValuationIdentity : IsUniformLocal L.R := by
  let f : (RedData L) →+ ZMod ((L.q₀ : ℕ) ^ L.b₁) :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact L.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem powLeExp_14 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} {t : TowerConstantsImpl g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) {e : ℕ} (he : e ≤ (L.n + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁)) :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hq : (0 : ℝ) < (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.pos
  have differentiableOnEqExp : 0 ≤ Real.log (L.q₀ : ℕ) := Real.log_nonneg (by exact_mod_cast L.q₀.2.one_lt.le)
  have h1 : (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) = Real.exp (e * Real.log (L.q₀ : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    push_cast
    rfl
  rw [h1, Real.exp_le_exp]
  have heImpl : (e : ℝ) ≤ ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) := by exact_mod_cast he
  nlinarith [hF.size_le]

theorem univLeAdd_2 (k : ℕ) :
    Fintype.card ((ZModCarrier_2 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n) := by
  rw [Fintype.card_pi, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  calc ∏ a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // (i : ℕ) < k} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

theorem univLeK (k : ℕ) :
    Fintype.card ((ZModCarrier_3 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n + L.b₀ + L.b₁) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, pow_add, pow_add, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  rw [mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // k < (i : ℕ)} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

def comapDistinct (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : Fin (L.n + 1) :=
  ⟨Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β, by
    rcases β with a | b
    · have := a.2; simp only [Sum.elim_inl]; omega
    · have := b.2; simp only [Sum.elim_inr]; omega⟩

theorem comapDistinctNeK (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : (((comapDistinct L) k hk β : Fin (L.n + 1)) : ℕ) ≠ k := by
  rcases β with a | b
  · have := a.2; simp only [comapDistinct, Sum.elim_inl]; omega
  · simp only [comapDistinct, Sum.elim_inr]; omega

theorem injectiveComapDistinct (k : ℕ) (hk : k < L.n) : Function.Injective ((comapDistinct L) k hk) := by
  intro β β' h
  have h' := congrArg Fin.val h
  rcases β with a | b <;> rcases β' with a' | b' <;> simp only [comapDistinct, Sum.elim_inl, Sum.elim_inr] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · have := a.2; omega
  · have := a'.2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem zModLeR (k : ℕ) (hk : k < L.n) {Q : Fin k ⊕ Fin (L.n - k) → ℕ} [∀ β, NeZero (Q β)]
    (U : ∀ β, MixedSampleSpace → ZMod (Q β)) (hyb : ℕ → MixedSampleSpace → ℤ) (hU : ∀ β, lieLeNorm (U β) = hyb (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β))
    (m : ℕ) [NeZero m] (E : MixedSampleSpace → Fin (L.n + 1) → ZMod m) (hE : IsUniformLocal E) {r : ℝ}
    (hpr : eventProbability (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ submoduleInProof_2 m (hyb j) ω) ≤ r) :
    ∃ E' : Fin k ⊕ Fin (L.n - k) → MixedSampleSpace → ZMod m, IsUniformLocal (fun ω β => E' β ω) ∧
      ∀ β, eventProbability (fun ω => E' β ω ≠ submoduleInProof_2 _ (lieLeNorm (U β)) ω) ≤ r := by
  refine ⟨fun β ω => E ω ((comapDistinct L) k hk β), ?_, fun β => ?_⟩
  · let f : (Fin (L.n + 1) → ZMod m) →+ (Fin k ⊕ Fin (L.n - k) → ZMod m) :=
      { toFun := fun t => t ∘ (comapDistinct L) k hk, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact hE.comp (cardEqFintypeCardCardSubtype f ((injectiveComapDistinct L) k hk).surjective_comp_right)
  · refine le_trans (unfoldMeasureRealMonoLe_5 fun ω h => ⟨(comapDistinct L) k hk β, (comapDistinctNeK L) k hk β, ?_⟩) hpr
    rw [hU β] at h
    exact h

def elimSubmodule_3 (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.submoduleInProof_18 a) (fun b => L.M (k + 1 + b))

def submoduleZMod_28 (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → MixedSampleSpace → ZMod ((elimSubmodule_3 L) k β)
  | .inl a => L.X a
  | .inr b => submoduleInProof_2 _ (L.factorialBound (k + 1 + b))

theorem neZeroElimSubmodule_2 (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((elimSubmodule_3 L) k β) := by
  rcases β with a | b
  · exact (neZeroInProof_9 L) _
  · exact (neZeroInProof_9 L) _

theorem submoduleIdentity_17 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    lieLeNorm ((submoduleZMod_28 L) k β) = L.submoduleInProof_84 k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have e : L.submoduleInProof_84 k (k + 1 + b) = L.factorialBound (k + 1 + b) := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    simp only [submoduleZMod_28, Sum.elim_inr, e]
    exact L.factorialBoundIdentity_2 (by omega)

def elimSubmodule_2 (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.submoduleInProof_18 a) (fun b => if k + 1 + b < L.n then L.submoduleInProof_18 (k + 1 + b) else (L.q₀ : ℕ) ^ L.b₁)

def submoduleZMod_32 (c : ℤ) (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → MixedSampleSpace → ZMod ((elimSubmodule_2 L) k β)
  | .inl a => L.X a
  | .inr b => submoduleInProof_2 _ (L.submoduleInProof_97 c k (k + 1 + b))

theorem neZeroElimSubmodule (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((elimSubmodule_2 L) k β) := by
  rcases β with a | b
  · exact (neZeroInProof_9 L) _
  · simp only [elimSubmodule_2, Sum.elim_inr]
    split_ifs
    · exact (neZeroInProof_9 L) _
    · exact (neZeroInProof_9 L) _

theorem submoduleIdentity_73 : submoduleInProof_2 ((L.q₀ : ℕ) ^ L.b₁) (lieLeNorm L.R) = L.R := by
  funext ω
  simp [submoduleInProof_2, lieLeNorm]

theorem submoduleIdentity_16 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    lieLeNorm ((submoduleZMod_32 L) c k β) = L.submoduleInProof_97 c k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have := (neZeroElimSubmodule L) k (.inr b)
    simp only [submoduleZMod_32, Sum.elim_inr]
    by_cases h : k + 1 + b < L.n
    · have e : L.submoduleInProof_97 c k (k + 1 + (b : ℕ)) = L.small (L.submoduleInProof_73 c) (k + 1 + b) := by
        simp only [submoduleInProof_97]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [e]
      exact submoduleEqV_3 (by simp [elimSubmodule_2, h]) (L.submoduleEqSmall hc h)
    · have e : L.submoduleInProof_97 c k (k + 1 + (b : ℕ)) = lieLeNorm L.R := by
        simp only [submoduleInProof_97]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rw [e]
      refine submoduleEqV_3 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [elimSubmodule_2, h]) ?_
      rw [(submoduleIdentity_73 L)]


theorem submoduleEqSmall_2 (c : ℤ) {k j : ℕ} (h1 : k < j) (h2 : j < L.n) :
    L.submoduleInProof_97 c k j = L.small (L.submoduleInProof_73 c) j := by
  simp only [submoduleInProof_97]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem submoduleIdentity_35 (c : ℤ) {k : ℕ} (hk : k < L.n) : L.submoduleInProof_97 c k L.n = lieLeNorm L.R := by
  unfold submoduleInProof_97
  simp [show ¬ (L.n < k) by omega]

theorem powBoundInProof_336 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} {t : TowerConstantsImpl g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) {e e' : ℕ} (h : e + L.b ≤ e') :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e' : ℕ) : ℝ) := by
  calc (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * (L.u : ℝ) :=
        mul_le_mul_of_nonneg_left hF.hCardBound_2 (by positivity)
    _ = (((L.q₀ : ℕ) ^ (e + L.b) : ℕ) : ℝ) := by simp [u, pow_add]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right L.q₀.2.pos h

theorem powLeExp_12 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} {t : TowerConstantsImpl g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) {e : ℕ} (h1 : L.b₁ ≤ e) (h2 : e ≤ 2 * L.b * L.n + L.b + L.b₀) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ∧
      (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  refine ⟨hF.hPowBound_12.trans ?_, (powLeExp_14 L) hF (by nlinarith)⟩
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast L.q₀.2.one_lt.le) h1

theorem powBoundInProof_358 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} {t : TowerConstantsImpl g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ + 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) /
      ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 4 := by
  have hq1Impl : (1 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hqb : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
    simp only [B₀]
    push_cast
    exact pow_le_pow_right₀ hq1Impl (by have := L.hAddBound_2; omega)
  have hx : 0 ≤ ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have h := hF.expIdentityBound P hP
  have hu := hF.hCardBound_4
  rw [mul_div_assoc] at h hu
  have hn : (0 : ℝ) ≤ L.n := by positivity
  have h1 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / L.B₀ ≤
      2 * ((L.n : ℝ) + 1) * (((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hqb hB
  simp only [Nat.cast_pow] at h1 hu ⊢
  rw [mul_div_assoc 2 (((P : ℕ) : ℝ) ^ sc.n)]
  nlinarith [mul_nonneg hn hx]

end ZeroHomSizeLeTheory
end ZeroFreeHalfPlane
