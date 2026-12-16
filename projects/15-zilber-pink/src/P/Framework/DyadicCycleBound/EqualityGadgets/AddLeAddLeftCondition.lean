module
public import P.Framework.DyadicCycleBound.EqualityGadgets.UniformBounds

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory

section powLePowIffRightOneLtTwo
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : ZeroRelativeInequalityAtSubmodule}

lemma monoConditionGtSum {ν : (R → F) → N} (h : MonoCondition Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : subringInProof_5 z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : MonoCondition Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) := by
  have z2Impl := hz.out
  have hz1Impl : 1 ≤ z := by omega
  have hm : card ι * L ≤ z ^ (c' + L) := by
    rw [pow_add]; exact Nat.mul_le_mul hι (aLePow_3 L)
  have hι' : subringInProof_5 z (c' + L) ι := hι.trans (Nat.pow_le_pow_right hz1Impl (by omega))
  have := h.sum' (fun j => some (r j)) f hι' le_rfl (m := z ^ (c' + L)) (fun n b => (Finset.sum_le_card_nsmul _ _ _
    fun j _ => hf j n (b j)).trans (by simpa using hm)) (by positivity)
  refine this.mono ?_ le_rfl
  calc 2 * z ^ (c' + L) ≤ z * z ^ (c' + L) := Nat.mul_le_mul_right _ z2Impl
    _ = z ^ (c' + L + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right hz1Impl (by omega)

lemma subringCard_4 : subringInProof_5 z (card H + 4) (UniformBoundsImpl z H) := by
  have z2Impl := hz.out
  have h1 : card H ≤ z ^ card H := (Nat.lt_pow_self (by omega)).le
  show card (UniformBoundsImpl z H) ≤ _
  simp only [UniformBoundsImpl, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  calc z * card H * (2 + 1) ≤ z * z ^ card H * (z * z) := by gcongr; nlinarith
    _ ≤ z ^ (card H + 4) := by
      rw [show card H + 4 = 1 + card H + 2 + 1 by ring, pow_add, pow_add, pow_add, pow_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

lemma elimCardLeAdd (h β ld : ℕ) (s : addMonoidAlgebra) : elimCard_5 h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [elimCard_5]

private lemma subringCard_7 : subringInProof_5 z (2 * card H + card (H × G) + 10) ((H × G) × Fin z) := by
  have z2Impl := hz.out
  show card ((H × G) × Fin z) ≤ _
  rw [Fintype.card_prod (H × G), Fintype.card_fin]
  calc card (H × G) * z ≤ z ^ card (H × G) * z := by gcongr; exact (Nat.lt_pow_self (by omega)).le
    _ = z ^ (card (H × G) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma subringCard_5 : subringInProof_5 z (2 * card H + card (H × G) + 10) (UniformBoundsImpl z H ⊕ Option (Fin z × H)) := by
  have z2Impl := hz.out
  have hX : card (UniformBoundsImpl z H) ≤ z ^ (card H + 4) := subringCard_4
  have hY : card (Fin z × H) ≤ card (UniformBoundsImpl z H) := by
    simp only [UniformBoundsImpl, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; omega
  have h1 : 1 ≤ z ^ (card H + 4) := Nat.one_le_pow _ _ (by omega)
  show card (UniformBoundsImpl z H ⊕ Option (Fin z × H)) ≤ _
  rw [Fintype.card_sum, Fintype.card_option]
  calc card (UniformBoundsImpl z H) + (card (Fin z × H) + 1) ≤ z ^ 2 * z ^ (card H + 4) := by
        nlinarith [Nat.pow_le_pow_left z2Impl 2]
    _ = z ^ (card H + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

variable {r : (R → F) → ℕ} (hr : MonoCondition Γ c r) (prodEvalIdentity : UniformBoundsImpl z H → R)
include hr

lemma monoConditionGtSum_2 : MonoCondition Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, cardInl β ld (r ω) (fun i => ω (prodEvalIdentity i)) i := by
  refine monoConditionGtSum hr prodEvalIdentity (fun i n t => if i.1.1 < n ∧ t = 1 then elimCard_5 (card H) β ld (elimEncodeBound i.2) else 0) subringCard_4
    fun i n t => ?_
  split_ifs
  exacts [elimCardLeAdd .., Nat.zero_le _]

lemma monoConditionGt_2 (i : UniformBoundsImpl z H) : MonoCondition Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => existsMvPolynomialAeval (cardInl β ld (r ω) fun i => ω (prodEvalIdentity i)) i := by
  refine monoConditionGtSum hr prodEvalIdentity (fun j n t => if Fintype.equivFin _ j < Fintype.equivFin _ i then
    if j.1.1 < n ∧ t = 1 then elimCard_5 (card H) β ld (elimEncodeBound j.2) else 0 else 0) subringCard_4 fun j n t => ?_
  split_ifs
  exacts [elimCardLeAdd .., Nat.zero_le _, Nat.zero_le _]


lemma monoConditionGt_5 (i : Option (Fin z × H)) : MonoCondition Γ (2 * c + 2 * card H + 2000) fun ω => supportLeLog (r ω) (fun i => ω (prodEvalIdentity i)) i := by
  cases i with
  | none =>
    have := (hr.logLeFinrank prodEvalIdentity (fun j n t => ¬ j.1.1 < n ∧ t = 1) subringCard_4).map (· ≠ 0)
    refine (this.mono ?_).congr fun ω => ?_
    · omega
    · simp only [supportLeLog]; congr 2; ext; simp
  | some j =>
    exact ((hr.evalEqZero (MonoCondition.productSubmodules fun t : Bool ⊕ Unit => MonoCondition.subInProof_8 (Γ := Γ) (prodEvalIdentity (j, t)))).map
      fun p => j.1 < p.1 ∧ ¬ EncodeBoundActCondition p.2).mono (by simp; omega)

lemma monoConditionGt_3 (fl : G → Equiv.Perm H) (A : H → LogHeightCondition 𝓦.W H G β ld) (isUnitComap : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBoundsImpl z H ⊕ Option (Fin z × H)) : MonoCondition Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => submoduleInProof_276 fl A isUnitComap (r ω) (fun i => ω (prodEvalIdentity i)) v i := by
  cases i with
  | inl i =>
    exact ((hr.evalEqZero ((MonoCondition.subInProof_8 (Γ := Γ) (prodEvalIdentity i)).evalEqZero (monoConditionGt_2 hr prodEvalIdentity (β := β) (ld := ld) i))).map fun p =>
      submoduleInProof_188 (cardGt_3 fl) (fun v w => A i.1.2 (elimEncodeBound i.2) v fun l => w (l.map (isUnitComap v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  | inr i =>
    have := (monoConditionGt_5 hr prodEvalIdentity i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (adjoinEqTop (¬ p) : submoduleInProof_3)
    exact this.mono (by omega)
end powLePowIffRightOneLtTwo

section onePointInfinite
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {lab : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev elimLab (lab : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma inrBound_5 {ω} (h : ValuationCondition σ (elimLab lab U i) ω) (c : Bool) : subgroupEquivEval (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ := by
  refine le_trans ?_ (h (i, c))
  refine Finset.card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun u hu => ?_) fun u _ v _ e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [elimLab], hu⟩
  · simpa using e

lemma uniformBoundsLeMul {ω} (h : ValuationCondition σ (elimLab lab (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, inlInProof_11 (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  calc ∑ o, inlInProof_11 (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2)))
      ≤ ∑ o, ∑ j : Fin z × H, ∑ c : Bool, (if ω (.inr ((o, j), .inl c)) = 1 then 1 else 0) := by
        gcongr with o
        rw [inlInProof_11, sumIdentity_17, Fintype.sum_prod_type]
        gcongr with j _ c
        split_ifs <;> simp_all
    _ = ∑ c : Bool, ∑ u : X' × Fin z × H, (if ω (.inr (u, .inl c)) = 1 then 1 else 0) := by
        conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ _c : Bool, σ := by
        gcongr with c
        rw [← sumIdentity_17]
        exact inrBound_5 h c
    _ = 2 * σ := by simp

lemma uniformBoundsLeCard {β ld : ℕ} {ω} (h : ValuationCondition σ (elimLab lab (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, cardInl β ld (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  set hvImpl := fun o => inlInProof_11 (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2)))
  have key : ∀ o, (∑ j, cardInl β ld (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * hvImpl o := by
    intro o
    have h1 := cardInlLeCard (β := β) (ld := ld) (r := r o) fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))
    have h2 : hvImpl o ≤ 2 * z * card H :=
      (inlLeCard _).trans (by have := hr o; nlinarith)
    set S := ∑ j, cardInl β ld (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) j
    set a := r o * card H * (ld + 1)
    set B := 2 * β * card H
    have h3 : (B * hvImpl o) ^ 2 ≤ B ^ 2 * (2 * z * card H) * hvImpl o := by
      rw [mul_pow, sq (hvImpl o), mul_assoc]; gcongr
    change S ≤ a + B * hvImpl o at h1
    have h4 : (a + B * hvImpl o) ^ 2 ≤ 2 * a ^ 2 + 2 * (B * hvImpl o) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - B * hvImpl o)]
    nlinarith [Nat.pow_le_pow_left h1 2]
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * hvImpl o) :=
        Finset.sum_le_sum fun o _ => key o
    _ = 2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, hvImpl o := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := uniformBoundsLeMul h r
        have : 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, hvImpl o ≤
            2 * (2 * β * card H) ^ 2 * (2 * z * card H) * (2 * σ) := by gcongr
        nlinarith
end onePointInfinite

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def AddLeAddLeftCondition {W Λ : Type} {z β : ℕ} (isUnitComap : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (isUnitComap v u (true, t)) = x (v + u.2) (isUnitComap (v + u.2) u (false, t))

theorem sumBound_38 (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : SubmoduleFinAttributeCandData) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (lab : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.submoduleInProof_23 → 𝒜.W) → submoduleInProof_3) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (isUnitComap : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.SubringLamCondition → 𝒜.k < 𝒜.km →
    RelativeInequalityAtEquivCondition 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V → (∀ o, MonoCondition 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.logHeightLeFinrank_2 c' ≤ 𝒜.nb →
    (∀ κ, ValuationCondition 𝒜.σ₁ lab κ → ∑ o, (r o κ + 1) ≤ N') →
    mvPolynomialInProof_2 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V (fun κ a => adjoinEqTop (q κ a ∧ ∀ o, AddLeAddLeftCondition isUnitComap (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (lab' : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.submoduleInProof_23 → 𝒜.W) → submoduleInProof_3) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ DepSubmoduleSubgroupEquivDepData 𝒜.P (𝒜.k + 1) 𝒜.f lab' V' ∧
      (∀ ω, ValuationCondition 𝒜.σ₁ lab' ω → ValuationCondition 𝒜.σ₁ lab fun i => ω (ι i)) ∧ (∀ o, MonoCondition 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, ValuationCondition 𝒜.σ₁ lab' ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      mvPolynomialInProof_2 (𝒜.next 1) c' (N + c' * N') (ValuationCondition 𝒜.σ₁ lab') V' fun ω (a : X → Λ' → 𝒜.W) =>
        adjoinEqTop (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, submoduleCompletion (condInProof fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  classical
  refine ⟨c + (3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000) + 4 * card H + card (H × G) + 20 +
    card H * (ld + 1 + 4 * β * card H) +
    card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) +
    8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro 𝒜 X X' R Λ _ _ _ _ ε lab V q r isUnitComap N N' hok hk computableInProof_142 argInProof_14 labHN hDistLeE h1 h2 hN' hst
  have := 𝒜.hz
  have z2Impl := 𝒜.hz.out
  set L := card H * (ld + 1 + 4 * β * card H) with hL
  set n₁ := card H * (card H * card G * L + 4 * card H + 1) with hn₁
  set c₁ := 3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000 with hc₁
  set K := 8 * card H * (2 * β * card H) ^ 2 with hK
  generalize hc' : c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ + K = c' at hDistLeE h2 ⊢
  have hX : card X = card X' * card H := by rw [← Fintype.card_prod]; exact (Fintype.card_congr ε).symm
  have hzcImpl : 𝒜.z ≤ 𝒜.Γ.logHeightLeFinrank_2 c' :=
    le_trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ c'))) powBoundInProof_79
  have hD : 𝒜.𝓕.D = 𝒜.P.frameInProof.D := hok.1
  choose A hA isIntegralInProof_181 using computableInProof_142
  have hst' : mvPolynomialInProof_2 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V fun κ a => adjoinEqTop (q κ a) * ∏ u : X' × Fin 𝒜.z × H,
      adjoinEqTop ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (isUnitComap v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (isUnitComap (v + u.2.2) u.2 (false, t))) :=
    hst.congr fun κ a => by
      rw [prodIdentity, mulIdentity_11]
      exact propextExactsEq ⟨fun h => ⟨h.1, fun o j => h.2 (o, j)⟩, fun h => ⟨h.1, fun u => h.2 u.1 u.2⟩⟩
  have hg : ∀ κ (a : X → Λ → 𝒜.W) (u : X' × Fin 𝒜.z × H),
      ConstVarSaturationData 𝒜.P.frameInProof.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (isUnitComap v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (isUnitComap (v + u.2.2) u.2 (false, t)))
      (fun s => if (u.2.1 : ℕ) < r u.1 κ then
        submoduleInProof_231 (𝓦 := 𝒜.relativeInequalityAt_3) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)) s else adjoinEqTop (s = none)) := by
    intro κ a u
    by_cases hact : (u.2.1 : ℕ) < r u.1 κ
    · simp only [hact, ite_true, true_imp_iff]
      rw [← hD]
      exact hA u.2.2 fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)
    · simp only [hact, ite_false, false_imp_iff]
      exact ConstVarSaturationData.sumSmallGt _
  have h3 : card (X' × Fin 𝒜.z × H) ≤ 𝒜.nb := by
    refine le_trans ?_ h2
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc card X' * (𝒜.z * card H) = card X' * card H * 𝒜.z := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hzcImpl
  obtain ⟨V', hMvPolynomialPolynomialIdentity, hPrimesGt⟩ := mvPolynomialInProof_2.polynomialIdentity_2 (U := X' × Fin 𝒜.z × H) (B := Unit) hok hk argInProof_14 q _ _
    (fun κ a u b => encodeBound_2 ((u.2.1 : ℕ) < r u.1 κ)
      (submoduleInProof_231 (𝓦 := 𝒜.relativeInequalityAt_3) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t))) b)
    hg (fun κ a u s => by convert inlEqEncodeBound _ _ s) (fun κ a u b h0 h1 => encodeBoundEqZero _ _ h0 h1) h1
    (le_trans (Nat.mul_le_mul_left _ (powBoundLe (by omega))) h2) h3 hst'
  have : Nonempty H := ⟨0⟩
  have hCardEqBy_10 : mvPolynomialInProof_2 (𝒜.next 1) c N (ValuationCondition 𝒜.σ₁ (elimLab lab (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k))) V'
      fun ω (a : X → Λ → 𝒜.W) => adjoinEqTop (q (fun i => ω (.inl i)) a) * ∏ _u : Unit, ∏ o : X',
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, encodeBound_2 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (submoduleInProof_231 (𝓦 := (𝒜.next 1).relativeInequalityAt_3) fl (A j.2) fun v t => x v (isUnitComap v j t)) fun t => ω (.inr ((o, j), t)))
          fun v => a (ε (o, v)) :=
    hPrimesGt.congr fun ω a => by
      rw [Fintype.prod_unique, Fintype.prod_prod_type]
      rfl
  have hA' : ∀ q s v, (𝒜.next 1).relativeInequalityAt_3.RelativeInequalityAt _ (A q s v) := isIntegralInProof_181
  have hOffDiag : ∀ o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) i ≤
        c' * r o fun i => ω (.inl i) :=
    fun o ω => (cardInlLeCard_2 _).trans (Nat.mul_le_mul_right _ (by omega))
  have oneMemPow : ∀ (_ : Unit) o v (s : (H × G) × Fin 𝒜.z), MonoCondition 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
      (∃ b, condInProof fl s.1 b = v) ∧ (s.2 : ℕ) <
        ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) i := by
    intro _ o v s
    refine ((monoConditionGtSum_2 (β := β) (ld := ld) ((labHN o).comp Sum.inl)
      (fun i : UniformBoundsImpl 𝒜.z H => Sum.inr ((o, i.1), i.2))).map fun n => (∃ b, condInProof fl s.1 b = v) ∧ (s.2 : ℕ) < n).mono ?_
    omega
  have powBoundInProof : ∀ (_ : Unit) o v (i : UniformBoundsImpl 𝒜.z H ⊕ Option (Fin 𝒜.z × H)),
      MonoCondition 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
        submoduleInProof_276 (𝓦 := (𝒜.next 1).relativeInequalityAt_3) fl A isUnitComap (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) v i := by
    intro _ o v i
    refine (monoConditionGt_3 (𝓦 := (𝒜.next 1).relativeInequalityAt_3) (β := β) (ld := ld) ((labHN o).comp Sum.inl) (fun i : UniformBoundsImpl 𝒜.z H => Sum.inr ((o, i.1), i.2)) fl A isUnitComap v i).mono ?_
    omega
  have evalEvalInProof_15 : ∀ (_ : Unit) o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      RelativeInequalityAtElimCondition (𝓦 := (𝒜.next 1).relativeInequalityAt_3) (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
               ((r o fun i => ω (.inl i)) + 1)) (condInProof fl)
        (fun _ => ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, encodeBound_2 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (submoduleInProof_231 (𝓦 := (𝒜.next 1).relativeInequalityAt_3) fl (A j.2) fun v t => x v (isUnitComap v j t)) fun t => ω (.inr ((o, j), t)))
        (id : (H × G) × Fin 𝒜.z → _)
        (fun v (s : (H × G) × Fin 𝒜.z) => (∃ b, condInProof fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (submoduleInProof_276 (𝓦 := (𝒜.next 1).relativeInequalityAt_3) fl A isUnitComap (r o fun i => ω (.inl i))
          fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) :=
    fun _ o ω => cardInlGt (𝓦 := (𝒜.next 1).relativeInequalityAt_3) (r := r o fun i => ω (.inl i)) fl A hA' isUnitComap
      (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) ((hOffDiag o ω).trans (hDistLeE o _))
  have hU : subringInProof_5 𝒜.z (2 * card H + card (H × G) + 10) ((H × G) × Fin 𝒜.z) := subringCard_7
  have hC : subringInProof_5 𝒜.z (2 * card H + card (H × G) + 10) (UniformBoundsImpl 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) := subringCard_5
  have hrw := mvPolynomialInProof_2.opMvPolynomial (𝒜 := 𝒜.next 1) (Q := Unit) (valuationSubringInProof_14 := X') (FinrankCondition := H) (P := H × G) (en := condInProof fl)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBoundsImpl 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (c₁ := c₁)
    (c₂ := 2 * card H + card (H × G) + 10)
    (N' := card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * N')
    hU hC (fun _ v o => ε (o, v)) (fun _ v o o' e => by simpa using ε.injective e) id
    (m := fun _ o ω => card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
      ((r o fun i => ω (.inl i)) + 1))
    (ld := fun _ o ω _ => ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (g := fun _ o ω (x : H → Λ → 𝒜.W) => ∏ j : Fin 𝒜.z × H, encodeBound_2 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (submoduleInProof_231 (𝓦 := (𝒜.next 1).relativeInequalityAt_3) fl (A j.2) fun v t => x v (isUnitComap v j t)) fun t => ω (.inr ((o, j), t)))
    (lv := fun _ o ω v (s : (H × G) × Fin 𝒜.z) => (∃ b, condInProof fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (op' := fun _ o ω => submoduleInProof_276 (𝓦 := (𝒜.next 1).relativeInequalityAt_3) fl A isUnitComap (r o fun i => ω (.inl i))
          fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2)))
    (SubmoduleParSubalgebraMatrixBindData := fun ω (a : X → Λ → 𝒜.W) => adjoinEqTop (q (fun i => ω (.inl i)) a))
    (V := V') (c := c) (N := N) (TwoFamGenSymData := ValuationCondition 𝒜.σ₁ (elimLab lab (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k)))
    oneMemPow powBoundInProof evalEvalInProof_15 (fun ω hω => by
      rw [Fintype.sum_unique, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hN' _ (ValuationCondition.fromColsGt hω))) hCardEqBy_10
  have hexpImpl : card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) ≤ c' := by
    rw [← hc', hn₁, hL]; omega
  refine ⟨R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit), Λ ⊕ (Unit × H) × ((H × G) × Fin 𝒜.z), inferInstance,
    inferInstance, elimLab lab (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k), V', Sum.inl, Sum.inl,
    fun o ω => ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i : UniformBoundsImpl 𝒜.z H => ω (.inr ((o, i.1), i.2))) i,
    fun v s => .inr (((), v), s), ?_, hMvPolynomialPolynomialIdentity, fun ω hω => ValuationCondition.fromColsGt hω, fun o => ?_, fun o ω => hOffDiag o ω,
    fun ω hω => ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, hX]
    apply le_of_eq; ring
  · refine (monoConditionGtSum_2 (β := β) (ld := ld) ((labHN o).comp Sum.inl)
      (fun i : UniformBoundsImpl 𝒜.z H => Sum.inr ((o, i.1), i.2))).mono ?_
    omega
  · refine (uniformBoundsLeCard (β := β) (ld := ld) hω (fun o => r o fun i => ω (.inl i))
      fun o => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (hDistLeE o _)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (hrw.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hexpImpl) _)).congr fun ω a => ?_
    · rw [show card (Unit × H) = card H by simp]; omega
    · rw [mulIdentity_11]
      exact propextExactsEq ⟨fun h => ⟨h.1, fun _ o => h.2 o⟩, fun h => ⟨h.1, fun o => h.2 () o⟩⟩

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
