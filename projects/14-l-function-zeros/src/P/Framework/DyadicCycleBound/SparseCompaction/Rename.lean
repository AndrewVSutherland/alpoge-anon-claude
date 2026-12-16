module
public import P.Framework.DyadicCycleBound.SortingByKeys.PostCarrier

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {J P P' C Kv tupleInProof_2 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma renameIff {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma PlaceCondition_4.rename (h : PlaceCondition_4 Ψ) : PlaceCondition_4 (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := renameIff ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := renameIff ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma renameIdentity_21 (p : P) : valuationStrictBound (rename ρ Ψ) v (g, ρ p) = valuationStrictBound Ψ v (g, p) := by
  refine sumIdentityEq_2 fun o => ?_
  rw [renameIff]
  exact ⟨fun ⟨p₂, hp, e⟩ => ρ.injective e ▸ hp, fun hp => ⟨p, hp, rfl⟩⟩
lemma renameEqZero_4 {p' : P'} (h : ¬ ∃ p, ρ p = p') : valuationStrictBound (rename ρ Ψ) v (g, p') = 0 :=
  valueEqZero_228 fun o e => h <| by obtain ⟨p, -, e⟩ := (renameIff ρ).1 e; exact ⟨p, e⟩
end

lemma ValuationConditionInlCondition.rename [Fintype P'] [Fintype C] [Fintype Kv] {ValuationCondition : (zMod T × J → C → F) → Prop}
    {Ψ : (zMod T × J → C → F) → zMod T × J → Option (zMod T × P)} (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (ρ : P ↪ P') :
    ValuationConditionInlCondition Kv (s + card P' * (card C + card Kv)) ValuationCondition fun c => rename ρ (Ψ c) := by
  have hA := matrixInProof_12.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2)) h
    fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _
  have hB : submoduleInProof_14 (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F =>
      adjoinEqTop (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := Comp.CompCondition.existsArithmeticAbelianHeights (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    submoduleInProof_27 (submoduleGt fun i => submoduleGt_2 (hl i) (hl i) (hl i) fun a _ _ => (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine submoduleArg (matrixInProof_12.mul hA (matrixInProof_12.loc hB)) le_rfl fun x => ?_
  rw [← submoduleEqProd, ← submoduleEqMul]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ => ⟨fun H => ⟨fun g p r => by rw [H, renameIdentity_21],
    fun g i hi => by rw [H, renameEqZero_4 _ _ _ hi]⟩, fun H g p' r => ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, renameIdentity_21]
  · rw [H.2 g (p', r) hp, renameEqZero_4 _ _ _ hp]

private def renameEqCoeff (ε : tupleInProof_2 ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × tupleInProof_2) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => arithmeticActionImpl (fun k => y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w => y (.inl (.inr (a, w)))) 0 (i, v)

private lemma compGt [Nonempty P] (ε : tupleInProof_2 ↪ I × Kv) (i : I) (c : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) :
    Comp.CompCondition fun y => renameEqCoeff (J := J) ε i y c := by
  rcases c with ⟨j | p, (_ | k) | v⟩
  · exact ⟨.inr (Classical.arbitrary _), fun _ => 1, fun _ => rfl⟩
  · exact Comp.CompCondition.existsArithmeticAbelianHeights _
  · exact extendGt (ι := (J × Fin b ⊕ (J ⊕ P) × tupleInProof_2) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inl j, w))) (i, v)
  · exact Comp.CompCondition.existsArithmeticAbelianHeights _
  · exact Comp.CompCondition.existsArithmeticAbelianHeights _
  · exact extendGt (ι := (J × Fin b ⊕ (J ⊕ P) × tupleInProof_2) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inr p, w))) (i, v)

lemma ValuationConditionInlCondition.valuationConditionGt_2 [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {ValuationCondition : (zMod T × J → Option (Fin b) → F) → Prop}
    {Ψ : (zMod T × J → Option (Fin b) → F) → zMod T × J → Option (zMod T × P)} (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ)
    (ε : tupleInProof_2 ↪ I × Kv) : subalgebraInProof_7 (card P * (b + 1) + card I * s) fun x : zMod T → J × Fin b ⊕ (J ⊕ P) × tupleInProof_2 → F =>
      adjoinEqTop (ValuationCondition (fun o => arithmeticActionImpl fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        valuationStrictBound (Ψ fun o => arithmeticActionImpl fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have hallImpl := cardGt_8 (I := I) fun i => matrixInProof_12.comp (f := renameEqCoeff ε i) h (compGt ε i)
  refine submoduleArg (cardGt_7 hallImpl (fun x g pt => valuationStrictBound (Ψ fun o => arithmeticActionImpl fun t => x o.1 (.inl (o.2, t)))
    (fun o => arithmeticActionImpl (fun t => x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x bbImpl => ?_) (by simp) fun _ => rfl
  simp only [renameEqCoeff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    have i₀ : I := Classical.arbitrary I
    have hb : bbImpl = _ := funext fun g => funext fun pt => by simpa [renameEqCoeff] using (H i₀).2 g pt.1 (.inl pt.2)
    refine ⟨hb, (H i₀).1, fun g p v => ?_⟩
    simpa [renameEqCoeff, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r => ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, hvImpl⟩ := hu
        simpa [renameEqCoeff, ← hvImpl, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, existsMatrixFull]

lemma pEqInl {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : PostCarrier J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  have e : (J' ⊕ J') ⊕ J' ↪ Fin R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega))
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl J) e), fun p s hp => ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma getDIdentity_7 {O P : Type} [Fintype O] {φ : O → Option P} (h : ∀ o, φ o ≠ none) (d : P) (v : O → F)
    (p : P) : valuationStrictBound φ v p = existsMatrixFull (fun _ => 1) (fun o => (φ o).getD d) v p := by
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h o)
  simp [ha]

private lemma cardLePow {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 1 ≤ q ^ 2) (hLe_49 : v / w * w ≤ v) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w))
      ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ = 2 * N * w + (v / w * w + w) * (N * (c * q ^ 2 + 4)) := by ring
    _ ≤ 2 * N * (v + w) + (v + w) * (N * (c * q ^ 2 + 4)) := by gcongr; omega
    _ = (v + w) * N * (c * q ^ 2 + 6) := by ring
    _ ≤ (v + w) * N * ((3 * c + 6) * q ^ 2) := by gcongr; nlinarith
    _ = (3 * c + 6) * q ^ 2 * N * (v + w) := by ring

theorem existsLogInjective {c₁ : ℕ} (hM : SubalgebraCondition_6 c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (zMod T × Fin B × Fin π → Fin b → F) → zMod T × Fin B × Fin π → zMod T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | normedFieldEqNorm (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, normedFieldEqNorm (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → normedFieldEqNorm (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (zMod T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → submoduleInProof_3,
        subalgebraInProof_7 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : zMod T × Fin B × Fin π | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : zMod T × Fin B × Fin π, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, hc⟩ := aevalIdentity_8 hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hBBound_6 hbT h5 h6Impl h7 h8Impl => ?_⟩
  obtain ⟨J', _, ValuationCondition, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB hBBound_6 hbT h5 h6Impl
  have hπ : 0 < π := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h5; omega
  have hR3 : 3 * card J' ≤ R := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (3 * card J') ≤ 3 * (c * (Nat.log 2 q + 1) * B * (B * π)) := by linarith
      _ = 3 * c * (Nat.log 2 q + 1) * B * (B * π) := by ring
      _ ≤ (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by gcongr; omega
      _ ≤ q * R := h7
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : 0 < (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by positivity
    rw [Nat.mul_zero] at h7
    omega
  obtain ⟨ρ, hρ⟩ := pEqInl (J := Fin B × Fin π) hR3
  let d : zMod T × (Fin B × Fin π ⊕ Fin R) := (0, .inr ⟨0, hR⟩)
  let ψ : (zMod T × Fin B × Fin π → Fin b → F) → zMod T × Fin B × Fin π → zMod T × (Fin B × Fin π ⊕ Fin R) :=
    fun k o => (rename ρ (Ψ fun o => arithmeticActionImpl (k o)) o).getD d
  have hsome : ∀ k : zMod T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | normedFieldEqNorm (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, normedFieldEqNorm (k o) < B) → ∀ o, rename ρ (Ψ fun o => arithmeticActionImpl (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, rename, ha]
  refine ⟨ψ, fun k h1 h2 => ⟨fun a a' e => ?_, fun o g p e => ?_⟩, fun Kv _ => ?_⟩
  · exact (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (by rw [e]; exact hsome k h1 h2 a')
  · obtain ⟨p₀, h₀, h₀'⟩ := (renameIff ρ).1 (e ▸ hsome k h1 h2 o)
    obtain rfl := hρ p₀ p h₀'
    exact (hk k h1 h2).2.2.2 o g p h₀
  · have hw : 0 < (T + 1) ^ 4 := by positivity
    have hle : card Kv ≤ (card Kv / (T + 1) ^ 4 + 1) * (T + 1) ^ 4 := by
      have := Nat.div_add_mod (card Kv) ((T + 1) ^ 4)
      have := Nat.mod_lt (card Kv) hw
      nlinarith
    let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
      (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding)
    have : NeZero B := ⟨hB.ne'⟩
    have : NeZero π := ⟨hπ.ne'⟩
    refine ⟨_, matrixInProof_12.mono ((hG.rename ρ).valuationConditionGt_2 ε) ?_, fun x h1 h2 => ?_⟩
    · have hbw : b + 1 ≤ (T + 1) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))
      have hLe_49 := Nat.div_mul_le_self (card Kv) ((T + 1) ^ 4)
      have hq2Impl : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      exact cardLePow h8Impl hbw hq2Impl hLe_49
    · have hk' := hk (fun o t => x o.1 (.inl (o.2, t))) h1 h2
      have algebraMapInProof_147 : ∀ (u : zMod T × Fin B × Fin π → F) gp, valuationStrictBound (rename ρ (Ψ fun o => arithmeticActionImpl fun t => x o.1 (.inl (o.2, t)))) u gp
          = existsMatrixFull (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t))) u gp := fun u gp =>
        getDIdentity_7 (fun o => by rw [hsome _ h1 h2 o]; simp) d u gp
      simp only [algebraMapInProof_147]
      exact congrArg adjoinEqTop (propext (and_iff_right hk'.1))

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
