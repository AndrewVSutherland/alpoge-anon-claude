module

public import P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import P.Framework.DyadicCycleBound.EqualityGadgets.ValElim
public import P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun
import P.Framework.DyadicCycleBound.MatchingTransfer.EncardBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev inlInProof_16 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def traceLePow_2 {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def FlipClosedCondition (D i : ℕ) (p : AddMonoidAlgebraData) (x x' w s q C : ℕ) : Prop :=
  ∀ (J submoduleSubmonoidEnd : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card submoduleSubmonoidEnd ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ IsOpenIsConnectedCondition : ((J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × addSubgroupInProof x' w) ⊕ (J × inlInProof_16 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → submoduleInProof_3,
  submoduleInProof_14 (C * N * (s + w)) IsOpenIsConnectedCondition ∧ (∀ z, CoeffSupportCondition i (i + 1) (IsOpenIsConnectedCondition z) ∧ idealEqLog D (IsOpenIsConnectedCondition z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ submoduleSubmonoidEnd) → F, rangeRenaming (fun j k => c (j, k)) →
    FilterExpCondition_2 D i p (2 * N) (N * (x * w))
      (fun z : J × addSubgroupInProof x' w → F => adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y => IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y) (fun _ y => traceLePow_2 y) ∧
    (∀ z y, IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * traceLePow_2 y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × inlInProof_16 x → F, CutOutInWeightImpl (fun r : J × addSubgroupInProof x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) *
        (IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y)

private def mapDomainInProof_4 (R : Type) : HeightTransferImpl.submoduleInProof_25 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HeightTransferImpl.submoduleInProof_25 R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma heightTransfer_5 {submoduleSubmonoidEnd : Type} [Fintype submoduleSubmonoidEnd] {x k τ C w : ℕ} (h1 : card submoduleSubmonoidEnd ≤ τ)
    (h2 : 2 * k ≤ τ) (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransferImpl.MatrixSubmoduleSrcData submoduleSubmonoidEnd (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1)
      w) := by
  have e {α β : Type} [Fintype α] [Fintype β] (h : card α ≤ card β) : α ↪ β :=
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨e (by simp <;> omega), e (by simp <;> omega), e (by simp <;> omega),
    e (by simp <;> omega), e (by simp <;> omega), (mapDomainInProof_4 _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp <;> omega))), e (by simp <;> omega), fun _ _ => rfl⟩

private lemma cardBound_144 {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (w1Impl : C + 99 * τ ≤ w) :
    card (inlInProof_16 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (HeightTransferImpl.submoduleInProof_23 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransferImpl.submoduleInProof_25 (Bool ⊕ Fin (2 * x + 1)) ×
        HeightTransferImpl.BtImpl (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransferImpl.submoduleInProof_66 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransferImpl.submoduleInProof_66 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have hValuationEqMax : 10 ^ 5 * (x + 1) ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ a1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  have h10Impl : 4 * x + 10 ≤ 10 * (x + 1) := by omega
  have B1Impl := Nat.mul_le_mul h10Impl (show τ + C + 2 + w ≤ 3 * w by omega)
  have MatrixDetCondition := Nat.mul_le_mul h10Impl (show 4 * x + 13 + τ + w ≤ 3 * w by omega)
  have hxw : x ≤ x * w := Nat.le_mul_of_pos_right x (by omega)
  have B2Impl := Nat.mul_le_mul_left a (show k + 2 * τ + 7 + 2 * card L ≤ 2 * ((x + 1) * w) by linarith)
  have hCwImpl : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  have hCs : 1000 * s ≤ C * s := Nat.mul_le_mul_right s (by omega)
  have hay : (x + 1) * w ≤ a * ((x + 1) * w) := Nat.le_mul_of_pos_left _ a1
  have hy : 1000 ≤ (x + 1) * w := by linarith [Nat.zero_le (x * w)]
  constructor <;> linarith

private lemma addBound_20 {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : AddMonoidAlgebraData) (x' w s : ℕ), x' ≤ x →
    AddSubgroupSubmoduleCondition D i p x x' w s → FlipClosedCondition D i p x x' w s q C := by
  obtain ⟨C, hC⟩ : ∃ C,
      C = 10 ^ 5 * (x + 1) * 2 ^ HeightTransferImpl.heightTransfer (2 * (q * (x + 3)) * (q * (x + 3))) := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, hA1, hA2, hA3, frameInProof_4, hMap_10⟩ J submoduleSubmonoidEnd _ _ N k τ hJImpl hN hK hk hw => ?_⟩
  have a1 : 1 ≤ 2 ^ HeightTransferImpl.heightTransfer (2 * (q * (x + 3)) * (q * (x + 3))) := Nat.one_le_two_pow
  have hcomapImpl : 100 * (x + 1) ≤ C := by rw [hC]; nlinarith
  have w1Impl : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ := heightTransfer_5 (x := x) hK hk hcomapImpl w1Impl
  obtain ⟨g, hg⟩ := cardLtMul (J := J) (q * (x + 3))
  let g' : ℕ → Equiv.Perm J := fun r =>
    if h : r < 2 * (q * (x + 3)) * (q * (x + 3)) then g ⟨r, h⟩ else 1
  have hg' : ∀ A B : Finset J, card J < q * (x + 3) * #A → card J < q * (x + 3) * #B →
      ∃ r < 2 * (q * (x + 3)) * (q * (x + 3)), ∃ a ∈ A, g' r a ∈ B := fun A B h1 h2 => by
    obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
    exact ⟨r, r.2, a, ha, by simpa [g', r.2] using hb⟩
  have hk' : card J ≤ 2 ^ k := hJImpl.trans hN
  have hn : card J < 2 ^ (k + 1) := hk'.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
  have eL : (card (addSubgroupInProof x' w) : ℝ) = x' * w := by simp [addSubgroupInProof]
  have hL : card (addSubgroupInProof x' w) ≤ x * w := by simpa [addSubgroupInProof] using Nat.mul_le_mul_right w hx
  have hH : HeightTransferImpl.SubmoduleMaskElimMaskData D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h => (hA3 b a θ y h).1,
    fun b a θ y h => (hA3 b a θ y h).2, frameInProof_4, fun a => (hMap_10 a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, hs2Impl⟩ := cardBound_144 (s := s) hL hk a1 hC w1Impl
  refine ⟨E.IsOpenIsConnectedCondition g' _ A, (HeightTransferImpl.submoduleCard_11 E g' _ hA1 hk' hn).mono
    ((Nat.mul_le_mul hJImpl hs1).trans_eq (by ring)) fun _ => rfl, fun z => ?_, fun c hc => ?_⟩
  · exact (HeightTransferImpl.addLeCard_8 E g' _ hA2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul hJImpl hs2Impl).trans_eq (by ring)))
  obtain ⟨μ, hμ⟩ := HeightTransferImpl.existsGrind hc
  refine ⟨(HeightTransferImpl.elimIdentity_34 E g' _ hk' hn hH hμ).mono (by omega) (Nat.mul_le_mul hJImpl hL),
    HeightTransferImpl.inlLeEncardBound E g' _ hk' hn hH hμ, HeightTransferImpl.elimNeInl E g' _ hk' hn hH hμ, fun α => ?_⟩
  refine (HeightTransferImpl.cutOutInWeightGtInl_2 E g' _ hk' hn hH hμ (by positivity) α).mono ?_
  have := addBound_20 (w := w) hq hx
    (hμ.comapIdentityLeInl E.e₄ E.e₅ (HeightTransferImpl.finrankIdentity_2 g' (2 * (q * (x + 3)) * (q * (x + 3))) c (k + 1)))
    ((hμ.mvPolynomialLeFinrank (g := g') hg').trans hJImpl)
  rw [eL]; linarith

end
end ArithmeticProofFramework.DyadicCycleBound
