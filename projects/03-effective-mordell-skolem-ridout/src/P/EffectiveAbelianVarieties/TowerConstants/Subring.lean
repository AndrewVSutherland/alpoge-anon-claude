import P.EffectiveAbelianVarieties.QExpansionSystems.Transfer2
import P.EffectiveAbelianVarieties.QExpansionSystems.IsHomogeneousNeEval
import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsEtaleChart
import P.EffectiveAbelianVarieties.QExpansionSystems.MvPolynomialSingle
import P.EffectiveAbelianVarieties.QExpansionSystems.IsHomogeneousNeCoeff

namespace QExpansionSystems

open MvPolynomial ExplicitAbelianVarieties

open private powBoundInProof_475 degreeEqN_3 mvPowerSeriesIdentity_10 from P.EffectiveAbelianVarieties.QExpansionSystems.IsHomogeneousNeCoeff

section

variable {σ : Type} (O : Subring ℂ)

def subringMvPowerSeries_12 (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {a | ∀ d, MvPowerSeries.coeff d a ∈ O}
  mul_mem' := fun ha hb d => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (ha p.1) (hb p.2)
  one_mem' := fun d => by
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  add_mem' := fun ha hb d => by
    rw [map_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := fun d => by
    rw [map_zero]
    exact zero_mem _
  neg_mem' := fun ha d => by
    rw [map_neg]
    exact neg_mem (ha d)

variable [Fintype σ] (H : Set (σ → ℂ))

def subringInProof_188 : Subring ((σ → ℂ) → ℂ) where
  carrier := {F | ∃ a ∈ subringMvPowerSeries_12 O σ, SummableExpCondition H a F}
  mul_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a * b, mul_mem ha hb, h.mul k⟩
  one_mem' := ⟨MvPowerSeries.C 1, by rw [map_one]; exact one_mem _, SummableExpCondition.const 1⟩
  add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a + b, add_mem ha hb, h.add k⟩
  zero_mem' := ⟨MvPowerSeries.C 0, by rw [map_zero]; exact zero_mem _, SummableExpCondition.const 0⟩
  neg_mem' := fun ⟨a, ha, h⟩ => ⟨-a, neg_mem ha, fun ξ hξ => by simpa using (h ξ hξ).neg⟩

variable {O H}

theorem gMemSubring {F G : (σ → ℂ) → ℂ} (h : F ∈ subringInProof_188 O H) (e : ∀ ξ ∈ H, F ξ = G ξ) :
    G ∈ subringInProof_188 O H := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun ξ hξ => e ξ hξ ▸ h ξ hξ⟩

theorem subringMembership_61 {z : ℂ} (hz : z ∈ O) : (fun _ => z) ∈ subringInProof_188 O H := by
  classical
  refine ⟨MvPowerSeries.C z, fun d => ?_, SummableExpCondition.const z⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs
  exacts [hz, zero_mem _]

end

theorem sumNeCard_2 (O : Subring ℂ) {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, MultisetCardCondition b (A r u)) (hO : ∀ r u, A r u ∈ O) {q : υ → ℂ}
    (hq : ∀ r, ∑ u ∈ s, A r u * q u = 0) {o : υ} (ho : o ∈ s) (hNeInProof : q o ≠ 0) :
    ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      (∀ u, MultisetCardCondition ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u)) ∧ ∀ u, c u ∈ O := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right hNeInProof, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(MultisetCardCondition.mvPowerSeries_13 IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by positivity)), .aevalIff]
      · beta_reduce
        split_ifs
        exacts [one_mem _, zero_mem _]
    push Not at hp
    obtain ⟨r₀, u₀, minimalPeriodInProof, onePosFinrank, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem minimalPeriodInProof, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ minimalPeriodInProof).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ minimalPeriodInProof).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).existsCharZeroIsAlgClosed)
      (fun r u => add_mem (mul_mem (hO _ _) (hO _ _)) (neg_mem (mul_mem (hO _ _) (hO _ _))))
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ minimalPeriodInProof] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨onePosFinrank.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [onePosFinrank.symm, hp, hc₂], fun u => ?_, fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ minimalPeriodInProof, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine MultisetCardCondition.mono ?_ (powBoundInProof_475 b n)
      beta_reduce
      split_ifs
      · refine (MultisetCardCondition.mprInProof fun v hvImpl => (hA r₀ v (Finset.mem_of_mem_erase hvImpl)).mul (hc₃ v)).existsCharZeroIsAlgClosed.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ minimalPeriodInProof).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)
    · beta_reduce
      split_ifs
      exacts [neg_mem (sum_mem fun v _ => mul_mem (hO _ _) (hc₄ v)), mul_mem (hO _ _) (hc₄ u)]

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

theorem System.rangeMembership_14 {O : Subring ℂ} (hNeInProof : X.coneImpl.Nonempty) {s : S} {i : ι}
    (h : (fun ξ => X.value s ξ i) ∈ subringInProof_188 O X.domain) : X.rootIff s i ∈ subringMvPowerSeries_12 O σ := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨-, -, ξ, hξ, -⟩ := hNeInProof
  have e : X.rootIff s i - a = 0 := SummableExpCondition.aEqZero
    (fun η hη => by simpa only [map_sub, sub_mul, sub_self] using (X.domainGtValue s i η hη).sub (h η hη)) X.isOpen
    ⟨ξ, hξ⟩ fun η hη t => X.lamMemIcc η hη t (by simp)
  rwa [sub_eq_zero.1 e]

theorem System.isHomogeneousNeCoeff_2 {τ : Type} [Fintype τ] {O : Subring ℂ}
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ subringInProof_188 O X.domain) (hNeInProof : X.coneImpl.Nonempty) (y : τ → ι)
    (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ} (hP : P.IsHomogeneous (systemInProof B))
    (h : ∀ p ∈ X.coneImpl, eval (fun o => p (y o)) P = 0) {e : τ →₀ ℕ} (he : P.coeff e ≠ 0) :
    ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (systemInProof B) ∧ Q.coeff e ≠ 0 ∧
      MultisetCardCondition (systemInProof_3 B) (Q.coeff e) ∧ (∀ d, Q.coeff d ∈ O) ∧
        ∀ p ∈ X.coneImpl, eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := sumNeCard_2 O
    (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * systemInProof B})
    P.support (b := (B ^ 2 * systemInProof B + 2) ^ (2 * B * systemInProof B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.rootIff r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (degreeCard (fun o => X.degreeMvPowerSeries r.1 (y o)) u r.2.1).mono (by
      rw [degreeEqN_3 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.cardLePow_3; omega)))
    (fun r u => by
      have k : aeval (X.rootIff r.1 ∘ y) (monomial u (1 : ℂ)) ∈ subringMvPowerSeries_12 O σ := by
        rw [aeval_monomial, map_one, one_mul]
        exact prod_mem fun o _ => pow_mem (X.rangeMembership_14 hNeInProof (hO r.1 (y o))) _
      exact k _)
    (q := P.coeff) (fun r => by
      rw [← mvPowerSeriesIdentity_10, ← P.as_sum, ← aeval_rename,
        X.aevalIffEval hNeInProof fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (systemInProof B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (degreeEqN_3 hP hu)
  have hcoImpl (d) : (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [hcoImpl, ite_eq_left (mem_support_iff.2 he)], ?_, fun d => ?_, fun p hp => ?_⟩
  · rw [hcoImpl, ite_eq_left (mem_support_iff.2 he)]
    have hl := supportLeTotalDegree hτ hP
    refine (hc₃ e).mono ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
  · rw [hcoImpl]
    split_ifs
    exacts [hc₄ d, zero_mem _]
  · refine (eval_rename y p _).symm.trans (X.evalEqZero_9 hQ.rename_isHomogeneous (fun s d hd => ?_) p hp)
    rw [aeval_rename, mvPowerSeriesIdentity_10]
    exact hc₁ (s, ⟨d, hd⟩)

theorem System.domainGtForm {κ : Type} [Fintype κ] {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1)
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ subringInProof_188 (Algebra.adjoin ℤ {ζ}).toSubring X.domain)
    {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.ReducedHasDerivAtCondition y)
    (hl : X.DominatesImpl y (y l)) (hNeInProof : ∃ p ∈ X.coneImpl, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    PolynomialMvPolynomialCondition_14 (systemInProof_3 B ^ n) (systemInProof B * n) X.coneImpl (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := hNeInProof
  have analyticAtGtPolynomial (s : S) : AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
    analyticAt_pi_iff.2 fun i => (X.domainGtValue s i).analyticOnNhdValue X.isOpen ξ hξ
  obtain ⟨G, h₁, h₂, h₃⟩ := isHomogeneousNeEval_2 (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.elimCone y f) (by simp [add_comm]) (r := systemInProof B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.vEqZero_9 analyticAtGtPolynomial hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.pMemElimCone_2 analyticAtGtPolynomial (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', finiteIndexInProof, hAevalIffEval, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' finiteIndexInProof f‖ ≤ C * ‖(c * d) • (X.value s' finiteIndexInProof ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' finiteIndexInProof hAevalIffEval) (norm_nonneg _))
    (System.evalEqZero_32 analyticAtGtPolynomial) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := mvPolynomialSingle σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄, hCBound_3⟩ := X.isHomogeneousNeCoeff_2 hO ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (systemInProof B)) h₂
  refine PolynomialMvPolynomialCondition_14.mvPolynomialToRingHom_2 hn hζ k₁ k₂ k₃ k₄ fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (hCBound_3 p hp)
  cases o <;> rfl

end QExpansionSystems
