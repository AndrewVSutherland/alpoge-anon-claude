module

public import P.Framework.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D'']
  {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

lemma submoduleInProof_10.mono {𝒜 c nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ c' valuationSubringInProof_125 N' K' hPowIdentity_181 hDerivInProof Φ'}
    (h : submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) (hc : c ≤ c') (hR : nR ≤ valuationSubringInProof_125) (hN : N ≤ N') (hK : K ≤ K')
    (hY : oneLeMulOfOneLeOfOneLe ≤ hPowIdentity_181) (hX : toExtInProof ≤ hDerivInProof) (hΦ : Φ ≤ Φ') :
    submoduleInProof_10 𝒜 c' D valuationSubringInProof_125 N' K' hPowIdentity_181 s hDerivInProof Φ' := by
  obtain ⟨X, _, hn, π, Ψ, h1, ⟨Y, _, eq, hY', hs⟩, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1.trans hX, ⟨Y, _, eq, hY'.trans hY, hs⟩, h3.mono hc hR hN hK le_rfl,
    h4.trans hΦ⟩

lemma submoduleInProof_10.valueNonneg_108 {𝒜 c nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ} (h : submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) : 0 ≤ toExtInProof := by
  obtain ⟨X, _, _, π, Ψ, h1, -⟩ := h
  exact (Nat.cast_nonneg _).trans h1

lemma submoduleInProof_10.up {𝒜 c q nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ} (h : submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) (hK : K < 𝒜.z)
    (hq : 2 * c + 412 ≤ q) :
    submoduleInProof_10 (𝒜.up q) 0 D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ := by
  obtain ⟨X, _, hn, π, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1, h2, h3.up hK hq, h4⟩

lemma SubmoduleFinAttributeCandData.addIdentity_296 (𝒜 : SubmoduleFinAttributeCandData) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp [add_assoc]

structure LoadNodesIndexLoadData (𝒜 : SubmoduleFinAttributeCandData) (c nR K oneLeMulOfOneLeOfOneLe s B : ℕ) (toExtInProof : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  mapsToMemRep : c * oneLeMulOfOneLeOfOneLe < 2 ^ s
  nodes : toExtInProof ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.logHeightLeFinrank_2 c ≤ 𝒜.nb
  inlInProof_11 : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ toExtInProof

def OrderReductionHypothesesSubmodule (hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : SubmoduleFinAttributeCandData) nR N K oneLeMulOfOneLeOfOneLe s (B : ℕ) (toExtInProof Φ : ℝ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp → 𝒜.k + e ≤ 𝒜.km →
    LoadNodesIndexLoadData 𝒜 c' nR K oneLeMulOfOneLeOfOneLe s B toExtInProof → Φ ≤ B ^ 2 → submoduleInProof_10 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe (s + f) toExtInProof Φ →
    submoduleInProof_10 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * oneLeMulOfOneLeOfOneLe) s (w * toExtInProof)
      (l * Φ + c' * toExtInProof ^ 2)

lemma iffForallCongrExistsCongr {e l w} : SubgroupEquivSubmoduleCondition hyp D D' e l w ↔ ∀ c, ∃ c' f, OrderReductionHypothesesSubmodule hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ h1 h2 h3 => ?_⟩
  · exact fun sd hΦ => h 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun q1Impl q2Impl q3Impl hΦ q4Impl q5 q6 => h 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ h1 h2 h3 ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ hΦ

namespace LoadNodesIndexLoadData
variable {𝒜 : SubmoduleFinAttributeCandData} {t c nR K oneLeMulOfOneLeOfOneLe s s' B : ℕ} {toExtInProof : ℝ}

lemma addStrictBound_2 (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma mulLtPow (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : c * oneLeMulOfOneLeOfOneLe < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.mapsToMemRep

lemma indexBound (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) : nR ≤ 𝒜.nb :=
  (Nat.le_add_right _ _).trans h.index

lemma mulBoundInProof_59 (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.logHeightLeFinrank_2 c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (powBoundLe hc)).trans h.size

lemma mulBoundInProof_178 (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ toExtInProof :=
  le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hc) h.inlInProof_11

lemma inlLeCard (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ toExtInProof :=
  le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (𝒜.z * 𝒜.σ₁) ht) h.inlInProof_11

lemma mono (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) (hs : s ≤ s') :
    LoadNodesIndexLoadData 𝒜 c nR K oneLeMulOfOneLeOfOneLe s' B toExtInProof :=
  ⟨h.addStrictBound_2 hc, (h.mulLtPow hc).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
    le_trans (by gcongr) h.index,
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (powBoundLe hc)).trans h.size,
    h.mulBoundInProof_178 hc⟩

end LoadNodesIndexLoadData

structure OneLeMvPolynomialLoadLoadData (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  sqrtLeAdd : l + a ≤ m
  mvPolynomialInProof_4 : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  contDiffAtIdentity : a * m + b ≤ t
  inlInProof_11 : b ≤ w * t

lemma existsExistsNatGeCastNonneg {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, OneLeMvPolynomialLoadLoadData l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  obtain ⟨t, ht⟩ : ∃ t, t = a * b + b + (a + b * m) + (a * m + b) + u := ⟨_, rfl⟩
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hut : (u : ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  rw [div_le_iff₀ hw] at hu
  exact ⟨m, t, by exact_mod_cast (by linarith : (1 : ℝ) ≤ m), by linarith, by linarith, by omega,
    by omega, by omega, by nlinarith⟩

namespace OneLeMvPolynomialLoadLoadData
variable {l l' w : ℝ} {a b m t : ℕ} (h : OneLeMvPolynomialLoadLoadData l l' w a b m t)
include h

lemma cardInlLeCard (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) h.load, Nat.zero_le (b * K)]

lemma mulBoundInProof_243 (oneLeMulOfOneLeOfOneLe : ℕ) : b * (a * oneLeMulOfOneLeOfOneLe) ≤ t * oneLeMulOfOneLeOfOneLe := by
  calc b * (a * oneLeMulOfOneLeOfOneLe) = (a * b) * oneLeMulOfOneLeOfOneLe := by ring
    _ ≤ t * oneLeMulOfOneLeOfOneLe := Nat.mul_le_mul_right _ (by   have := h.load; omega)

lemma finsuppLeCard (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  calc a * B + b * (m * B) = (a + b * m) * B := by ring
    _ ≤ t * B := Nat.mul_le_mul_right _ h.count

lemma indexBound (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  calc nR + a * B * z + b * (m * B) * z = nR + (a * B + b * (m * B)) * z := by ring
    _ ≤ nR + t * B * z := Nat.add_le_add_left (Nat.mul_le_mul_right z (h.finsuppLeCard B)) nR

lemma resultantIffRoots {𝒜 : SubmoduleFinAttributeCandData} {nR K oneLeMulOfOneLeOfOneLe s B : ℕ} {toExtInProof : ℝ} (sd : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (e : ℕ)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ toExtInProof) :
    LoadNodesIndexLoadData (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * oneLeMulOfOneLeOfOneLe) s (m * B) (w * toExtInProof) := by
  refine ⟨(h.cardInlLeCard K).trans_lt sd.load, (h.mulBoundInProof_243 oneLeMulOfOneLeOfOneLe).trans_lt sd.mapsToMemRep,
    (mul_le_of_le_one_left hX hw).trans
      (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B h.one_le)),
    (h.indexBound nR B 𝒜.z).trans sd.index,
    sd.mulBoundInProof_59 (by have := h.finsuppLeCard B; omega) (by have := h.load; omega), ?_⟩
  show ((b * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ w * toExtInProof
  have h1 := mul_le_mul_of_nonneg_left sd.inlInProof_11 hw0
  have h2 := mul_le_mul_of_nonneg_right h.inlInProof_11 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
  push_cast at h1 ⊢
  linarith

lemma sqrtLePow_5 {B : ℕ} {toExtInProof Φ : ℝ} (hl : 0 ≤ l) (hClosedBallMembership : 0 ≤ toExtInProof) (hX : toExtInProof ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * toExtInProof ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  push_cast
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  linarith [mul_le_mul_of_nonneg_left hΦ hl,
    mul_le_mul_of_nonneg_right h.sqrtLeAdd (sq_nonneg (B : ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hClosedBallMembership hX 2) a.cast_nonneg,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]

lemma powBoundInProof_584 {toExtInProof Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ toExtInProof) :
    l' * (l * Φ + a * toExtInProof ^ 2) + b * (w * toExtInProof) ^ 2 ≤ l' * l * Φ + t * toExtInProof ^ 2 := by
  have e3Impl : ((a * m + b : ℕ) : ℝ) ≤ t := by exact_mod_cast h.contDiffAtIdentity
  push_cast at e3Impl
  linarith [mul_le_mul_of_nonneg_right h.mvPolynomialInProof_4 (by positivity : (0 : ℝ) ≤ a * toExtInProof ^ 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hX) (mul_le_of_le_one_left hX hw) 2)
      b.cast_nonneg, mul_le_mul_of_nonneg_right e3Impl (sq_nonneg toExtInProof)]

end OneLeMvPolynomialLoadLoadData

lemma OrderReductionHypothesesSubmodule.reflImpl (c : ℕ) : OrderReductionHypothesesSubmodule hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ _ _ _ _ _ hP
  exact hP.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (one_mul toExtInProof).ge
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))

lemma OrderReductionHypothesesSubmodule.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D' e l w c a f)
    (h' : OrderReductionHypothesesSubmodule hyp D' D'' e' l' w' a b g) (hc : OneLeMvPolynomialLoadLoadData l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : OrderReductionHypothesesSubmodule hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ hO hH hk sd hΦ hP
  have hClosedBallMembership := hP.valueNonneg_108
  have h1 := h 𝒜 nR N K oneLeMulOfOneLeOfOneLe (s + g) B toExtInProof Φ hO hH (by omega) (sd.mono (by have := hc.count; omega)
    (Nat.le_add_right s g)) hΦ (by rwa [add_assoc])
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by show 𝒜.k + e + e' ≤ 𝒜.km; omega)
    (hc.resultantIffRoots sd e hw0 hw hClosedBallMembership) (hc.sqrtLePow_5 hl hClosedBallMembership sd.nodes hΦ) h1
  rw [← SubmoduleFinAttributeCandData.addIdentity_296]
  exact h2.mono (by have := hc.load; omega) (hc.indexBound nR B 𝒜.z)
    (by have := hc.finsuppLeCard B; omega) (hc.cardInlLeCard K) (hc.mulBoundInProof_243 oneLeMulOfOneLeOfOneLe) (mul_assoc _ _ _).symm.le
    (hc.powBoundInProof_584 hw0 hw hClosedBallMembership)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
